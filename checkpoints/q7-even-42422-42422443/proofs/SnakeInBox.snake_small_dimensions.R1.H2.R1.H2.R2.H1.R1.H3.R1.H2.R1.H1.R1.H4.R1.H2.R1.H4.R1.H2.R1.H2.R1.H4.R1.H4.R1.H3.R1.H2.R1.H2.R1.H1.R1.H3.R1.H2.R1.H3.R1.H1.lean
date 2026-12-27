import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 891820485338775620) (lf 90117)) (node (lf 1319067) (lf 8855274910680699322396) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 846758100181942292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 107761535320076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3375425) (lf 5033271307) (lf 5033271307)) (node (lf 1333122668064743432) (lf 7084369473998944649260) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 14698504331) (lf 852031) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 7748524305053594992660) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 3309941) (lf 88520417976457) (lf 88520417976457)) (node (lf 133053122240658) (lf 113261912113206) (lf 133053122240658) (lf 133053122240658)) (node (lf 102158438020455122562727954) (lf 1004413780866187334) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 103366441533496) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302433935496) (lf 688163) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916399648939) (lf 9298276037806919712880) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 93467615510536) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 9002839868166017318962) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3375389) (lf 1098986069003403332) (lf 1597587)) (node (lf 4362346525) (lf 9150666010240467468316) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1062972117538930708) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 972854492306014220) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652990688889487364) (lf 3162443) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 1135001672419541036) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906611409) (lf 1004413779524010034) (lf 15906611409) (lf 15906611409)) (node (lf 1990771) (lf 1098959680724336660) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9298023806540972556346) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 972888576562495562) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955257345633878072) (lf 118759872987196) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 846751503112175624) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 129751499767816) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 8117414170323392626744) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1220741) (lf 3195179) (lf 972891875701358672) (lf 1220741)) (node (lf 125355869667460) (lf 7084369471799921393704) (lf 125355869667460) (lf 125355869667460)) (node (lf 5973270597) (lf 882798991828877354) (lf 5973270597) (lf 5973270597)) (node (lf 13429788191944845590572) (lf 118757188632596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11610988677) (lf 3359067) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884139) (lf 136351119769646) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929432590) (lf 882808887433527356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867123) (lf 9002956955159259398182) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981059645553156100) (lf 878304193461829676) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 8855419045659984740416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 115455701016658) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 118760544075846) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 113259361976336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 666609717040283660) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 8117414143935113560072) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 9002947957855609290808) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 1116985074618368040) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352457) (lf 14966882372) (lf 5973352457) (lf 5973352457)) (node (lf 9298240007368016167084) (lf 8117396136133673811988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 13825065012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 1004413780731969604) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863588) (lf 7453367404769078444074) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659209) (lf 1135014320695902262) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 1117012562409111636) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 76974940848136) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366109) (lf 118761349382226) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 909804096918732812) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676933) (lf 9002947931467330224136) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 7969885255928744820796) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 936856481612562500) (lf 155659)) (node (lf 1826977) (lf 105563585773596) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 1004411578487455764) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584161833) (lf 120955675049996) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476770955) (lf 3506497) (lf 11476770955) (lf 11476770955)) (node (lf 12416524425) (lf 837764094328520748) (lf 12416524425) (lf 12416524425)) (node (lf 14832771275) (lf 15839256684) (lf 14832771275) (lf 14832771275)) (node (lf 13577312605488510992464) (lf 909808495569223700) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 720655664502898824) (lf 3424633) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579221) (lf 117659958689846) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605092909203) (lf 972886377539240006) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 114361557975096) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429704) (lf 138551552344148) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 138001394393259) (lf 105015977697340) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 765686710423339016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 8117414167024857743410) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 7969939304621831503942) (lf 1409359877)) (node (lf 12953329821) (lf 7084324435803647606824) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1004410480183771174) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7748380189865518874644) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3342667) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578930204810) (lf 136350985551916) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832672909) (lf 97863514972210) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 107763280150566) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508503) (lf 117660227125306) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133264076869) (lf 111057654505546) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283609) (lf 134153036005436) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 1004411577682149384) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 7748434226463977652232) (lf 778327) (lf 778327)) (node (lf 974943) (lf 7674728341350577111096) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 990907373722501202) (lf 2617319431)) (node (lf 30239724216359) (lf 7084387486198430908456) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094343) (lf 1004421475568648234) (lf 7047094343) (lf 7047094343)) (node (lf 132507057873069) (lf 134150351650836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973579) (lf 3539291) (lf 1140973579) (lf 1140973579)) (node (lf 15906218125) (lf 12214255668) (lf 15906218125) (lf 15906218125)) (node (lf 131405666967751) (lf 1004417078730031164) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306044981) (lf 107763548586026) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237015) (lf 107214866432052) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 9150666030031676768320) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415315) (lf 990910671653404760) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 134153707094086) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 117657408552976) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 12818939916) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 972878681561825336) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1140924421) (lf 3178809) (lf 1140924421) (lf 1140924421)) (node (lf 819750800968704134) (lf 131952670539816) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12101532535098593280008) (lf 13959299135) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7449927759) (lf 7674692292762348781588) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892968591) (lf 3309933) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 14362001460) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 1004418178778546244) (lf 7583965201) (lf 7583965201)) (node (lf 138555110105316) (lf 101167015591986) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14563860617) (lf 981891933633462330) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 1117024657037197396) (lf 16711622839) (lf 16711622839)) (node (lf 16644776150) (lf 630578721601978376) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658419772) (lf 134154512400466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939724) (lf 9297933718055750565916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 945832893937762316) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 972852293282758664) (lf 1876165) (lf 1876165)) (node (lf 1157563659344281792) (lf 9002947960054632546364) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 945863680867319876) (lf 1138821)) (node (lf 1826971) (lf 113260167282716) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 1004417076045676564) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3195205) (lf 11476885643) (lf 11476885643)) (node (lf 32438613270539) (lf 864785692092792876) (lf 32438613270539) (lf 32438613270539)) (node (lf 15906463941) (lf 16375513183) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107217) (lf 8117513229723985657876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155233928) (lf 3219847) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 138550679928886) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771729391762) (lf 108864469794886) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 12348883000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 1135026965952036954) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 860264503768612872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 107761266884616) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 882803390479368242) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 8117540278809540624454) (lf 4630683653)) (node (lf 319523) (lf 95668786282536) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 1004423674323501094) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 97866467393556) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3162451) (lf 11610988683) (lf 11610988683)) (node (lf 59927477723179) (lf 1135002771930906670) (lf 59927477723179) (lf 59927477723179)) (node (lf 990906280788394124) (lf 1004406083345154104) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662515) (lf 120957419880486) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 878301993364799516) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 113262583201856) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 972891875097378896) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284696) (lf 115461874925636) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 33537050976269) (lf 819734302656217104) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 1004418174752014344) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 7231952413996934955016) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 882806689014251576) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 990910672257384536) (lf 9597689991)) (node (lf 88859811120685952419553314) (lf 105564391079976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047012361) (lf 12819251250) (lf 7047012361) (lf 7047012361)) (node (lf 16175177957) (lf 7674647256766074994708) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301723147) (lf 3318163) (lf 5301723147) (lf 5301723147)) (node (lf 61026049810471) (lf 102260219002932) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 990895278490615868) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389300) (lf 118758665027626) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237127) (lf 548916) (lf 1237127) (lf 1237127)) (node (lf 66524279136297) (lf 117661569302606) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 1099000919121363032) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 13556842570) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 138548129792016) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 860288693293219852) (lf 139100906021021) (lf 139100906021021)) (node (lf 1089999768121016514) (lf 882780300735184904) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067577) (lf 7305793462074738245692) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9731907717) (lf 3326265) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652230) (lf 9298275998224501112872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500754599946) (lf 14094426194) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 7674728321559367811092) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 16643981364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131955422773392) (lf 1004423676336767044) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986798679) (lf 111062620389426) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942549) (lf 1135014320964337722) (lf 14563942549) (lf 14563942549)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978123) (lf 6936642379230459625480) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 14764802140) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270351) (lf 10469408796) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 105012756545548) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 1098953083654569992) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 9002983988851651575868) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 9002983993249698086980) (lf 1204359)) (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 990873288258060308) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 909804097522712588) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 96218878664843) (lf 113261241024556) (lf 96218878664843) (lf 96218878664843)) (node (lf 15906463885) (lf 882810542271004722) (lf 15906463885) (lf 15906463885)) (node (lf 132507124990160) (lf 9002983966861419020308) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 8043645209526441345082) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369477) (lf 936859779543466058) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943288) (lf 108864268189756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 1135043458626453624) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 12818907144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567303803656110108) (lf 115457848393736) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9445872510601273245884) (lf 945853785262669874) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 9003002008747719229510) (lf 13221568645)) (node (lf 15369347241) (lf 92364614303784) (lf 15369347241) (lf 15369347241)) (node (lf 1035941177349128326) (lf 14966669354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 108861583835156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279629) (lf 3342675) (lf 10537279629) (lf 10537279629)) (node (lf 12684992683) (lf 11677630510) (lf 12684992683) (lf 12684992683)) (node (lf 1062970472298741900) (lf 101162049855544) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16846315699) (lf 8117414160427787976742) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 1135014318951071772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 1135012667535818816) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045589) (lf 972892974609006674) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180837560) (lf 129755526299716) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85835946946058649289785356) (lf 102264245534736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 105012488110088) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 7231970428395444469768) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 7969885253729721565240) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 1098999263142936668) (lf 11208351879)) (node (lf 100617059377319) (lf 113260972589096) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159877) (lf 12819333180) (lf 7047159877) (lf 7047159877)) (node (lf 16175177901) (lf 7231952420594004721684) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 3260771) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 105558753935412) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 1099000917242314812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434676557187076642734132) (lf 134151828045866) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642899) (lf 878304194132918326) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 138552290541646) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002144061472918) (lf 129749620686943) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 120960238452816) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 7084306414808068325404) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905906333) (lf 882782499154460684) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852630117) (lf 7969885227341442498568) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 8117450201319434911804) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1138699) (lf 3506491) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 864785690750517292) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698537163) (lf 14967046232) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 882786897804951572) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512712200) (lf 3506545) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133602945163411) (lf 105565330604086) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033618214931) (lf 1062972120760156228) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 120958225186866) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458889) (lf 1117005970372755534) (lf 12416458889) (lf 12416458889)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 666607518621007880) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 16375513192) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778267) (lf 100066027552796) (lf 778267) (lf 778267)) (node (lf 11806208975238779568160) (lf 12819005460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 93467883945996) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 9002902928456405270596) (lf 155653)) (node (lf 1319063) (lf 9150422815860589019164) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 882786897200971796) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161895) (lf 108861046964236) (lf 7584161895) (lf 7584161895))) (node (node (lf 5033517067) (lf 3408193) (lf 5033517067) (lf 5033517067)) (node (lf 12416524455) (lf 100067101294636) (lf 12416524455) (lf 12416524455)) (node (lf 129207314800843) (lf 1564776) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 8117459186528457113620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 133053390676114) (lf 12214501430) (lf 133053390676114) (lf 133053390676114)) (node (lf 102158438020456222074355730) (lf 1004417079401119814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490509791368) (lf 688195) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399648923) (lf 105013293342740) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 6567806576947399835656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 7231970451485188653106) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 873778601320824964) (lf 3391773) (lf 9003074065242245660740) (lf 873778601320824964)) (node (lf 4362346513) (lf 9298275991627431346204) (lf 4362346513) (lf 4362346513)) (node (lf 6778691653) (lf 1099000914557960212) (lf 6778691653) (lf 6778691653)) (node (lf 16846266603) (lf 1062926485121990668) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997286160605194) (lf 3244363) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 837765199746654346) (lf 117659287601196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832771213) (lf 972875382422962226) (lf 14832771213) (lf 14832771213)) (node (lf 7852679251) (lf 97867675353126) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 113262180548666) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 1004421477716131914) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554777) (lf 120958896275516) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698111115) (lf 9150341744470226436112) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 882780300131205128) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297944732) (lf 134149546344456) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 846777891995222072) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 1098992666073170000) (lf 13221666949)) (node (lf 15302197380) (lf 819747496795750440) (lf 15302197380) (lf 15302197380)) (node (lf 7047012421) (lf 1004410480452206634) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314358828) (lf 120956211920916) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11611119757) (lf 3391835) (lf 11611119757) (lf 11611119757)) (node (lf 130303739125901) (lf 837769590141796404) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858300615) (lf 1004410481660166204) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329415221) (lf 97867943788586) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537312403) (lf 13087637548) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1062964968028889170) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332411) (lf 120959567364166) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 9664364560) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570745373) (lf 747674510333100044) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 846751503716155400) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 8117513249515194957880) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 1134999473396285480) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047094281) (lf 14966898758) (lf 7047094281) (lf 7047094281)) (node (lf 7584211023) (lf 828743702276407316) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3506539) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260750) (lf 688180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965263) (lf 936856481008582724) (lf 7583965263) (lf 7583965263)) (node (lf 138555110105330) (lf 882798992432857130) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12416376981) (lf 927848738104918074) (lf 12416376981) (lf 12416376981)) (node (lf 136902151184567) (lf 16107044948) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 6567671468958578475016) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 120960372670546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 7084324429206577840156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429847708) (lf 1004413776973873164) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1941733) (lf 7969939270536971042824) (lf 1941733) (lf 1941733)) (node (lf 17249018097) (lf 8117459208518689669180) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286739) (lf 3440913) (lf 9002947964452679057476) (lf 286739)) (node (lf 1269911) (lf 8855301932278463594524) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 909808494965243924) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121032745) (lf 9396092940) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624254603) (lf 3522881) (lf 13624254603) (lf 13624254603)) (node (lf 101166412513416) (lf 102266124582956) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906513099) (lf 15838576735) (lf 15906513099) (lf 15906513099)) (node (lf 13577380161132323242064) (lf 936830093333495828) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 119858981978166) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361344659) (lf 1004421477447696454) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393785) (lf 115461069619256) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 972878685320413320) (lf 14362894422) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 102816351084699) (lf 107764958093380) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 97865662087176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 9002857882564526833714) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 8117513257211776352326) (lf 4630585349)) (node (lf 1319057) (lf 94569274638376) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 1004411579695415334) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 747678908983590932) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3359055) (lf 9731940491) (lf 9731940491)) (node (lf 1053944579064422538) (lf 138550008840236) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15906414733) (lf 1062947375842844722) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 119859250413626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672078421) (lf 1062960569982378058) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283577) (lf 108864805060676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537051025421) (lf 927820693310439440) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1004413776705437704) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 7969795155348894924808) (lf 778319) (lf 778319)) (node (lf 909407) (lf 7748515317645549535288) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 9003002015344788996178) (lf 4764803079)) (node (lf 56628003282983) (lf 837761895305265192) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436399625) (lf 1004423674591936554) (lf 5436399625) (lf 5436399625)) (node (lf 16980484331) (lf 6789203541226405904404) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 3178845) (lf 1140973575) (lf 1140973575)) (node (lf 130304812884109) (lf 1080963973643681844) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 945859282216828988) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 111062083518506) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 113262784528436) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 9298276011418640646208) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 1004423677678944344) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 115462277578826) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 119856431841296) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 9396019212) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 7748515291257270468616) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 9003002001051137835064) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2751602697) (lf 3211577) (lf 2751602697) (lf 2751602697)) (node (lf 1035927981531660455) (lf 136350717116456) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663051) (lf 13960208464) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7969840197942238478356) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 1080981565829988404) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 972885278027612228) (lf 16174948559) (lf 16174948559)) (node (lf 8121147507) (lf 103366038880306) (lf 8121147507) (lf 8121147507))) (node (node (lf 14564139159) (lf 13087752250) (lf 14564139159) (lf 14564139159)) (node (lf 12953526441) (lf 1135043453861691476) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 9002641686692668473352) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 120960775323736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 837755296490618908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 1004418175020449804) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 9002983960264349253640) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 8117513251714218213436) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 9002956971651933814852) (lf 1204357)) (node (lf 1237135) (lf 10469670940) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 945837291984273428) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 882782499758440460) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624369291) (lf 3227973) (lf 13624369291) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624713357) (lf 16376389748) (lf 13624713357) (lf 13624713357)) (node (lf 141303419347153) (lf 945837292588253204) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155217544) (lf 3375485) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538930286613) (lf 9150666024534118629430) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089990970752647314) (lf 108858631249990) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305946681) (lf 129754720993336) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 16107724912) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 630578720997998600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 108860778528776) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 891810589734125618) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 972886378143219782) (lf 9463472261)) (node (lf 352291) (lf 9150368779262130241576) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 1099000915765919782) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 101165002326036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 3227987) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 864786791604420654) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963874826322060) (lf 882806688410271800) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16577880275) (lf 11140923430) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 981891931620196380) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 12885590080) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 1004421478118785104) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315284664) (lf 118760409858116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 100065222246416) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 972852292678778888) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 9002893914660080746552) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 9003002018643323879512) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 8855301938875533361192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352517) (lf 14966734898) (lf 5973352517) (lf 5973352517)) (node (lf 132507057823917) (lf 7969795161945964691476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3154239495) (lf 3514795) (lf 3154239495) (lf 3154239495)) (node (lf 11142328850567594852366) (lf 12482723892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717199) (lf 105015977771068) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582258228) (lf 120957688315946) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1499287) (lf 1597492) (lf 1499287) (lf 1499287)) (node (lf 35737953542185) (lf 119860592590926) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 120953259155548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 134153975529546) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 6420223628153316507676) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557073053) (lf 1004403881369075724) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 7674728343549600366652) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11342520453) (lf 3359035) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 14966997074) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 7748515297854340235284) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389073414974177288) (lf 3441009) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 16912449588) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 107759119622212) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 114361155321906) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416360585) (lf 13087801408) (lf 12416360585) (lf 12416360585)) (node (lf 1116998273120780456) (lf 138552827412566) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 104576584825608357357961242) (lf 7231790284410349322248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 129757136912476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 1080949679992504348) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 76972794044428) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 81373255860236) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 990895279094595644) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 990899677141106756) (lf 1597575)) (node (lf 1826959) (lf 131951865233436) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 1004423673115541524) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 936825695286984716) (lf 8255266891) (lf 8255266891))) (node (node (lf 15944059559947) (lf 3162439) (lf 15944059559947) (lf 15944059559947)) (node (lf 129204361732267) (lf 11543412780) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832771269) (lf 882803389875388466) (lf 14832771269) (lf 14832771269)) (node (lf 1153054011731837136) (lf 990873288862040084) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570453523) (lf 3473789) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966136882) (lf 105565599039546) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327403610195) (lf 1004417079669555274) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 111063291478076) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 702640710196887568) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 14966390792) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 118756383326216) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 972875383026942002) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000375941) (lf 3424553) (lf 1098987168515031110) (lf 10000375941)) (node (lf 15369314437) (lf 11274715176) (lf 15369314437) (lf 15369314437)) (node (lf 1035945575395639430) (lf 1004403883382341674) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 111060607123476) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611021453) (lf 3359063) (lf 11611021453) (lf 11611021453)) (node (lf 11611234445) (lf 1135002771931168814) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 1062950674377728056) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 7748515307749944885286) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645553156114) (lf 878304193193394216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1004421478253002834) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 134153572876356) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 9297996761853464100880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 74773770788872) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 7305757404690416893960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 891813888269008952) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 1099008059235991656) (lf 13355835527)) (node (lf 96218610196615) (lf 9150512894450206359592) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973254153) (lf 14966816828) (lf 5973254153) (lf 5973254153)) (node (lf 16980484325) (lf 7305739396888977145876) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 12885426228) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 891820484734795844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028083) (lf 828755796904312874) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 107214598209590) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750364200) (lf 14362001492) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798001593970114710) (lf 134153237332072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 13959495760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 92369446043676) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044787617948) (lf 1004410478438940684) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693637) (lf 891787499989942280) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 882808888037507132) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1006739467) (lf 3522875) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 94563637559340) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 14765514844) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 8707745989688981749780) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 3539313) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 8855301946572114755638) (lf 133603213598867) (lf 133603213598867)) (node (lf 63228026183699) (lf 1098986074036666436) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130743) (lf 11946229810) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942537) (lf 1135020368882270286) (lf 14563942537) (lf 14563942537)) (node (lf 94902964506261946789871642) (lf 136355548954736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 8707529810309797806088) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 134156257230956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 9150404801462079504412) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 9932890132) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 97865930522636) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 7748524331441874059332) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3326221) (lf 909834883848290372) (lf 90119)) (node (lf 1319055) (lf 9297996768450533867548) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 1004410478975811604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121098345) (lf 111060070252556) (lf 8121098345) (lf 8121098345))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 9150404810258172526636) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478159274122) (lf 852063) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 891794097059708948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817677) (lf 3375481) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376620322962) (lf 1116992771199762486) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605361377491) (lf 945864779774967878) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 108863999754296) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878685320429716) (lf 1597524) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 138001394393267) (lf 105015306608690) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 7231889363602151653384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 7674692309255023198258) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3440925) (lf 936857581124190278) (lf 1089541)) (node (lf 1319069) (lf 774711498374479912) (lf 1319069) (lf 1319069)) (node (lf 11953940565910645915652) (lf 12819152934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1053944579064430763) (lf 119858310889516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906513037) (lf 1004421476105519154) (lf 15906513037) (lf 15906513037)) (node (lf 7852679219) (lf 101166210285606) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 12482936890) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 990902975072010314) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 12617318460) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 7084324422609508073488) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 1004410478170505224) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 7231925392399170682888) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 9002857885863061717048) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1613957) (lf 3309867) (lf 8117540285406610391122) (lf 1613957)) (node (lf 15302230148) (lf 100066832859176) (lf 15302230148) (lf 15302230148)) (node (lf 4765294601) (lf 1004411579963850794) (lf 4765294601) (lf 4765294601)) (node (lf 139104396091627) (lf 9932963860) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684992653) (lf 864791188308672564) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967755) (lf 909830485197799484) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867093) (lf 101166478721066) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 13087653934) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 136352327729216) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 1062972121699680338) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266875) (lf 13288407110) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186389) (lf 1116971880478834704) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714816837451367415836) (lf 1004393985764278284) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925351) (lf 8707709954294892953608) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 945857083797553208) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 117659019165736) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159817) (lf 13556768842) (lf 7047159817) (lf 7047159817)) (node (lf 7584210991) (lf 9002839851673342902292) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3178861) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 131948912214068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465169) (lf 1004417079266902084) (lf 5436465169) (lf 5436465169)) (node (lf 136355885498596) (lf 891806191687614506) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14563860629) (lf 107214866645050) (lf 14563860629) (lf 14563860629)) (node (lf 12416639145) (lf 16643981396) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 7231754255613330292744) (lf 8120901717) (lf 8120901717)) (node (lf 68727329235005) (lf 14093713490) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 94568469331996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898615964) (lf 936825694683004940) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16443547845) (lf 8117513223126915891208) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 891816087292264508) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 7969939303522319876164) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 9150449837458353291292) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 1004413777510744084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751488355205487820840) (lf 129751768203276) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 15839518828) (lf 14027415693) (lf 14027415693)) (node (lf 13577380161132323209296) (lf 9002947938064399990804) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936828446616682632) (lf 3539321) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970954113218) (lf 990900776048754758) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122617) (lf 118759604551736) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 115461539487826) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 101164197019656) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 7305793456577180106802) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 945864780378947654) (lf 1409392645)) (node (lf 1581217) (lf 9150359772062875484200) (lf 1581217) (lf 1581217)) (node (lf 47834057990151) (lf 1004421475300212774) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049483) (lf 3440975) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 9298276000423524368428) (lf 1417261) (lf 1417261)) (node (lf 15906611341) (lf 1099000916571226162) (lf 15906611341) (lf 15906611341)) (node (lf 16846332147) (lf 115459861659686) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 13087408144) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133264076821) (lf 1062972121162809418) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641107641) (lf 111063828348996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537319477269) (lf 79170474770448) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 1004417075240370184) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 801715507442368520) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7969876246530466807864) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617434119) (lf 3408175) (lf 1098993765584797778) (lf 2617434119)) (node (lf 30239724199943) (lf 102265856147496) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159879) (lf 93465468461098) (lf 7047159879) (lf 7047159879)) (node (lf 15906726061) (lf 6936777493816350752788) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154255887) (lf 3244381) (lf 3154255887) (lf 3154255887)) (node (lf 1062952877763674252) (lf 1135007169977434164) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405666967695) (lf 1004418178241675324) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329169461) (lf 114360618450986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044238822162438) (lf 13086916660) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558569) (lf 963883575726997582) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 118754235899992) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 118760812511306) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 131951059927056) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 14966423564) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 1062950674377801784) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9731907719) (lf 3277113) (lf 9731907719) (lf 9731907719)) (node (lf 1035923583082487942) (lf 138549740404776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 58829979639883) (lf 13959422032) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 9002857866071852417044) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 14630469684) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448465) (lf 1004421477313478724) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 107764085456946) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747849) (lf 1080971125435793466) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184553) (lf 119861129461846) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398278219) (lf 81372987424776) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 14496366680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 864776894657495068) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516143) (lf 972854491702034444) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 990866691792273416) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 9002956967253887303740) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 8117540277710028996676) (lf 1597573)) (node (lf 1564823) (lf 1134992876326518812) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 1004418175557320724) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 9002893890470824935436) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3260741) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 9150449846254446313516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611403) (lf 846774592856358962) (lf 15906611403) (lf 15906611403)) (node (lf 1153054011731837136) (lf 9002956945263654748180) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 64325524332597) (lf 9298276005921082507318) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 1062958370959122502) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 134152767569976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 16644595832) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 666607518017028104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 111059801817096) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 936846586007912498) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 9002983994349209714758) (lf 10000343173)) (node (lf 417827) (lf 837761893560385576) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 12819185706) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 103364025614356) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3277139) (lf 9731940485) (lf 9731940485)) (node (lf 59927477723149) (lf 105564793733166) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298791052) (lf 1004410481391730744) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 10469269532) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1080969471202066496) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 990906273606893648) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521802424) (lf 120959433146436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51131384569877) (lf 7084387473004291375120) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 990866691188293640) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 7969822176946659196936) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 7674737348549831868472) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 1062968266563846232) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 9150449844055423057960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094341) (lf 12819300408) (lf 7047094341) (lf 7047094341)) (node (lf 16980517101) (lf 801722104512135188) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301723143) (lf 3162467) (lf 5301723143) (lf 5301723143)) (node (lf 11142328850567594819598) (lf 1080966172666970164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532684431) (lf 103361073111100) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434528969722038816768052) (lf 11409358890) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1761431) (lf 138546787147828) (lf 1761431) (lf 1761431)) (node (lf 66524816023605) (lf 131955220676686) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191327264458147414166) (lf 1062970465587028060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 115462680232016) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 756690502795198492) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472877) (lf 846753702135431180) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852597349) (lf 7674737322161552801800) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 7748515319844572790844) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11342585993) (lf 3391803) (lf 11342585993) (lf 11342585993)) (node (lf 31338833174537) (lf 819749693805723692) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519691862294538) (lf 14497079384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 7969876226739257507860) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 3457393) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 1062957277017636932) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 115460666966066) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563844233) (lf 981897981551394894) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 7305577260705321746440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 134155183489116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 1134992876326256668) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 1062926485121916940) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 666609717644263436) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 1062952873401057340) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 9003002007648207601732) (lf 1204363)) (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 81370840555540) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 9002947933666353479692) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3375433) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431499) (lf 1080958476085788716) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906513093) (lf 1004410480989077554) (lf 15906513093) (lf 15906513093)) (node (lf 140753663541456) (lf 9003001981259928535060) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8855301948771138011194) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 945866978798223434) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643491687329514818043960) (lf 114361826410556) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 1004403881100640264) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853149) (lf 120955406614536) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 9002983983354093436978) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1155205) (lf 3506473) (lf 972888577166475338) (lf 1155205)) (node (lf 11544100996) (lf 1080956277062271016) (lf 11544100996) (lf 11544100996)) (node (lf 8486466157489704943750) (lf 860290894329774122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 114359142055956) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293049477) (lf 3408215) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218155) (lf 117659421818926) (lf 15906218155) (lf 15906218155)) (node (lf 44535523139655) (lf 1062972119954849848) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 882796793409601574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 13087604776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 990907373118521426) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 114362497499206) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 105562780467216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 1062924286098661384) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 7674692286165279014920) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 7748569360841078079544) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 11274977320) (lf 127005338443943) (lf 127005338443943)) (node (lf 7046995977) (lf 13154902084) (lf 7046995977) (lf 7046995977)) (node (lf 15906676909) (lf 7674674278363839266836) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 1080969471201902644) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 1004411581708681284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028069) (lf 7453331375972059414570) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404392) (lf 14630469716) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777753) (lf 1099008064269221996) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 129756331606096) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 8855193845887406506012) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730668) (lf 891789698409218060) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564549) (lf 9002902895471056437256) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 8707746011679214305340) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1812045835) (lf 3326269) (lf 1812045835) (lf 1812045835)) (node (lf 1333122667058085896) (lf 11543150636) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 13893197963) (lf 14764728412) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 9002893894868871446548) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059469) (lf 3178869) (lf 114908697059469) (lf 114908697059469)) (node (lf 102266796662930) (lf 9150449851752004452406) (lf 102266796662930) (lf 102266796662930)) (node (lf 102158438020456222141603906) (lf 1099000917779185732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 129754318340146) (lf 16577880279) (lf 16577880279))) (node (node (lf 14564139169) (lf 117660831105108) (lf 14564139169) (lf 14564139169)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 9002677715489687502856) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 6936804531906789441586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778255) (lf 7084387479601361141788) (lf 778255) (lf 778255)) (node (lf 96718788228421268288241696) (lf 14966489108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 101164465455116) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 9002920942854914785348) (lf 155655)) (node (lf 1564833) (lf 864776895999770652) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 891794096455729172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 114358605185036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3473729) (lf 10403029131) (lf 10403029131)) (node (lf 101716168335497) (lf 7084387488397454164012) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027415749) (lf 1826920) (lf 14027415749) (lf 14027415749)) (node (lf 111225898279995991999184976) (lf 9002902902068126203924) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114909770817673) (lf 3408249) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286643) (lf 1135007169977679926) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953375891) (lf 1004418178912763974) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 111063023042616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 972878684649324680) (lf 136352529055828) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103916399583387) (lf 105015709261880) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 7305676339897124077576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 7969840214434912895026) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3473693) (lf 9002947965552190685254) (lf 872488965)) (node (lf 10805813393) (lf 6715389554328785485864) (lf 10805813393) (lf 10805813393)) (node (lf 125357547602052) (lf 14966636582) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 7231871355800711905300) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997286160605188) (lf 3293515) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1053937981860438154) (lf 131952938975276) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906611397) (lf 1004423675128807474) (lf 15906611397) (lf 15906611397)) (node (lf 7986896947) (lf 103365233573926) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1135009369000935482) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 1004423676739420234) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775325369) (lf 129754989428796) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618171440365453450) (lf 94567664025616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 891787499385962504) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 7305712368694143107080) (lf 778331) (lf 778331)) (node (lf 974959) (lf 7305793459875714990136) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3326251) (lf 972892975212986450) (lf 1105927)) (node (lf 1368103) (lf 9150404808059149271080) (lf 1368103) (lf 1368103)) (node (lf 5973352519) (lf 945860936517435434) (lf 5973352519) (lf 5973352519)) (node (lf 16175177963) (lf 129752305074196) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 15906349229) (lf 100061195714612) (lf 15906349229) (lf 15906349229)) (node (lf 114912858300559) (lf 1004413780195098684) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 103365502009386) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771907383428) (lf 107214597963828) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558581) (lf 138551351017536) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 1099000918718709842) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 129755660517446) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1134986279256752144) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187757) (lf 765688908842614796) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990887) (lf 7305793433487435923464) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 9002956965054864048184) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1140924423) (lf 3506487) (lf 1140924423) (lf 1140924423)) (node (lf 127005875364007) (lf 119858042454056) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593296392) (lf 14966931530) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7449960527) (lf 7231970434992514236436) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 3244397) (lf 13892706439) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 138546787287092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 945863680263340100) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554908754148) (lf 909820590197129258) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12416376969) (lf 963877535123947578) (lf 12416376969) (lf 12416376969)) (node (lf 136901614297257) (lf 16912449620) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885015) (lf 7305541231908302716936) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 129756465823826) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 9150359765465805717532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 532543) (lf 1004417075508805644) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 9002956938666584981512) (lf 2007269) (lf 2007269)) (node (lf 17248952513) (lf 936852083566051388) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 8117513256112264724548) (lf 1106053)) (node (lf 1564827) (lf 9298023790048298139676) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 936830092729516052) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3178821) (lf 13624270987) (lf 13624270987)) (node (lf 32438747504683) (lf 9297996777246626889772) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832722117) (lf 16376127604) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132188991568) (lf 7969939277134040809492) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 936836693155233932) (lf 3187075) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325524299827) (lf 136351656640566) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380672499858) (lf 1004423676470984774) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077785) (lf 120958627840056) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 14631329882) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 120959097626716) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605909) (lf 103363220307976) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 7748515314347014651954) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 9002956972751445442630) (lf 4630618117)) (node (lf 12953329809) (lf 9297933724652820332584) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 990883183862710310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 93468420816916) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3490127) (lf 10537246859) (lf 10537246859)) (node (lf 33538124898317) (lf 11677368366) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472298791108) (lf 860290895269298232) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16443662547) (lf 118758396592166) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 85766403686428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9298276008120105762874) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 1004418179583852624) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956054201) (lf 114362363281476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477261) (lf 9664102416) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 945830694914506760) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 8707664918298619166728) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 8117450199120411656248) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 9003074072938827055186) (lf 4765048839)) (node (lf 56628540203047) (lf 864783493069537320) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973270537) (lf 1062942977796333610) (lf 5973270537) (lf 5973270537)) (node (lf 139104396091621) (lf 7231925398996240449556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 3277149) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 864793387331960884) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 972880879981101116) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389332) (lf 115460130095146) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237139) (lf 426019) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 13825114190) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 1062968266563772504) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 120959835799626) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 136349106503696) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021037) (lf 801717705861644300) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 8117450172732132589576) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 1098979471933636664) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11342520455) (lf 3309881) (lf 11342520455) (lf 11342520455)) (node (lf 1035927981128999046) (lf 9150666016837537234984) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328519692063694914) (lf 14966980688) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 7305793440084505690132) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 3375473) (lf 44531361882121) (lf 44531361882121)) (node (lf 92484965266054652776169490) (lf 16107044916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16174948497) (lf 990899676537126980) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 108863597101106) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458901) (lf 1116999922454822970) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 131955757547606) (lf 16711688377) (lf 16711688377)) (node (lf 67626206978131) (lf 6567707497755597504520) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245805) (lf 134154915053656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270363) (lf 85767544537116) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 990868890211549196) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 9003001974662858768392) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 972880880585080892) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 972885278631592004) (lf 1138823)) (node (lf 1826967) (lf 117658213859356) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 972858889748545556) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 891789699013197836) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082665643) (lf 9298023798844391161900) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832722061) (lf 1004406082942500914) (lf 14832722061) (lf 14832722061)) (node (lf 140753663541484) (lf 972858890352525332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 864793388674187322) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076883) (lf 1099000917913403462) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943320) (lf 107764756545596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 16913031292) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 1004384089891045384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846287716436) (lf 114358336749576) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9335178535360133824700) (lf 9002947954557074407474) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122437) (lf 3211559) (lf 990900776652734534) (lf 1122437)) (node (lf 11611218053) (lf 864783491727261736) (lf 11611218053) (lf 11611218053)) (node (lf 963883583311200390) (lf 11409285162) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930667) (lf 107762072190996) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293082253) (lf 3293523) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351112876580225036) (lf 113261375242286) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1062970471896088716) (lf 1004418177973239864) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315731) (lf 7231970444888118886438) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931262867980292) (lf 13087506460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 1116998268757901376) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 1099000918584492112) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 13154189380) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569869) (lf 837748701165731856) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 1004423672310235144) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 828737105206640648) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 7748524324844804292664) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 1098997064119681112) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 9298023796645367906344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383241) (lf 14966784056) (lf 5436383241) (lf 5436383241)) (node (lf 139104396091565) (lf 6936804515414115024916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 1135009369000722484) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1062952873400983612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676543674628493180980) (lf 129753781469226) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 138551552344116) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 136353267253326) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 1099000919389798492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 118761215164496) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 6862945485923151052828) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472861) (lf 882810539720867852) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 7748524298456525225992) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 7969876248729490063420) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 756683911430455428) (lf 3440955) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57728185999399) (lf 837764092583641132) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 14496292952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 8117450179329202356244) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 3482023) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213631667) (lf 864791189650931766) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026216531) (lf 1062957271447494724) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 118759201898546) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139157) (lf 13826023502) (lf 14564139157) (lf 14564139157)) (node (lf 33539064487979) (lf 136354072559706) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 7748299118475156291592) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 15838576744) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221199) (lf 7084369465202851627036) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 1098983321835044876) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 91268860657676) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 1098981670956892220) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3326231) (lf 1062957271447568452) (lf 1597579)) (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 1062930883168428052) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 7969939272735994298380) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887580933094851559428) (lf 3424585) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 1116987273641623596) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027366541) (lf 909824987639660594) (lf 14027366541) (lf 14027366541)) (node (lf 140753663525072) (lf 1062930883168501780) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 9150449853951027707962) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 64327672045651) (lf 1004418179181199434) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 115461338054716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 92368640737296) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 860290892048072712) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 9127657480) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 7969840217733447778360) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 1098989367538286666) (lf 13221601413)) (node (lf 15302230184) (lf 1134999473396023336) (lf 15302230184) (lf 15302230184)) (node (lf 5436399685) (lf 882810541734133802) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314407980) (lf 115458653700116) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537246853) (lf 3424599) (lf 10537246853) (lf 10537246853)) (node (lf 103915460059277) (lf 119858445107246) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1099000916973879352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 9002893904764476096550) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 1135014319756378152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 119859653066816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 1004423677276291154) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 115462009143366) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 9298023783451228373008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 1099000913752653832) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 7969840191345168711688) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 936849884542795832) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 1080956277062533160) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159889) (lf 13154115652) (lf 7047159889) (lf 7047159889)) (node (lf 16980484269) (lf 7748461254658811691028) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892722831) (lf 3211625) (lf 13892722831) (lf 13892722831)) (node (lf 855780147877691534) (lf 1135012667535654964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 909834883244310596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 7305793452179133595690) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 1080983764853276756) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401685) (lf 5460866824533992112136) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019261) (lf 134154378182736) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730837) (lf 9150341751067296202780) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 1004411577950584844) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 936823496263729160) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 9002893916859104002108) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 10920940896786378440712) (lf 1135001672419278892) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15772377291) (lf 14967079004) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 7674737328758622568468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059465) (lf 3277173) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053390700723) (lf 9298023804341949300790) (lf 133053390700723) (lf 133053390700723)) (node (lf 102158438002440724053245970) (lf 909835982755938374) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 134152364916786) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139145) (lf 119859854393428) (lf 14564139145) (lf 14564139145)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 91268592222216) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 7231952437086679138354) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 801722103908155412) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1108016365720617126) (lf 103363488743436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178765) (lf 8117459212916736180292) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p34522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c370483b921620ea432c90b10c946863398696a33f0a5c1c8519d845604428cdc19903c54666134826b232f003c2de82429c5b225c4804e279c4e38b28cac22d0815464e88b8900a3230164806826ca31f17ec399518d8c8a193c2e842dd8f9a0b7410e443d80c217f421e500d81ca03840114ebb802a170c1204e8f87e61bec0a9833e9ceb390c79181b11c1138a6714851b0a6614bc7394e299c52149c2918e749c533a3c29d900c8a23107c2884e279c4e38a429d8eba9c4f149c2918e26a317149c80751898a76149c80851878346036410e482b911a20aa8c2c1930e8e13d42b95183845606028c0c74f072545fe2b08b3a884f00e4213517d8b5e15a25a0c66f0cda174259ec3f302a60cea484c90b12112cd659a8b3d09ea2d026f7c5e91bdd412e74e901d0a4a412a546c7b10f721e3a288c6bb0a21279e5468a0d14060e7c4f35165832e02b40f14ec18fbe195c3c84ebf8b5e2bf48b287010ab138b67168ec10a4a3afa8bdce6d1fda14947ef51799e7639242928f688a2304b4288515b883a18c42e84a8da2b62a541d08a8ca2ef00f41648240a2eb172400d826e872b0fc41ca51738402082c0c048478c2e01fc2dd829311ba21fc42351718412085c0c0516fa2ba45b6112820b03cd45ae0918512a2d345848b251678f6618843ca516580aa09ba8b1c5ad0b5e14328b0c5fb0bee1f328afc29707250bc611a82f0a2bb08940c0515b87560edc58f5159883e048c28851578e9e0e528aac61704660ac486750e18fbe43828a9c41f0a2145461158188a29f054c1a05007a006401c25e900aa12f1a34425d0971095453606682d4872f0fc41cb514b87e21d3c1cb5149833207a28a3c631012a0aa28a2c7d10d8e1daa172c3f505c9450e1f78229080945062f38244a26b44d4819513f9bf237fc1588e0ca27b0b8433dc67b0cee1742819c23300fe0a5280bd033202e11447fe483f856620fa819c45d088a40ca89dc283067e09c289cc485098a12e289bc617046601fc86a8295226b42543ff51338f721ebc39b51318fa61daa897cea904f23cda896c1550aad44ae1f886ad0d620e62845c4150c3a422c8915129805e447a893c2010416060a892c3f10d5a1ac41c951238466020c14a5121858a444a88fc5db084920fe2ed8617082208cc03f802f052a20fc212489791a2225a88ec2010416062288dc5e9008a090a88cc5e70dc1445e468881aa22b00f411e5113807a0912888c78b0dc5207643f881c9bdf01141204de59bca37bc2918dcea21f17142e3875a95fb17f457e510d826a06ea885c7e10f29442633283ed019a0b4a478c915122e23c2883c3d7220b1f8420551038faa0ff2880c22f081543fe70082c51e2d435603f90d4a127176484950fd8e921f743e650fb883616c42d7843c90ab020c1494113921e2152086c113040a043287cc041048543de115818b81be042a0c3c1870406062a87ac12d0a290cae1f5832aa1e7008c83d82f9067d43c601e8240a1df248c4254823922e208a876c15503111d263a587490ba143ae06e8110a1d318a433f440d87de1032873c1f701e94396332868c89b716c407484daa1c71d1c0c9837ca1c319b43e650df8b5a0fc43ac87cca1bb1aec096830083db1aac2e886f70dc907ae0f5820103d9433e2dd90cf0c81436e188853b022e04fa86cc0910b921714155819d00451ce63a787cc8e6b1ce43d88734a1af1d8432050d5804e03bc05050d38b8616f421c50d18b76433e472890f11a9433630a863ca197185c159863ca1931d8c2d94819844a06123fac8950fea206409c50c7870e0872862c89311cf240c473410183aa040406250bf8ec61b5a41fd0bf107d430e382815f067d430622a8fc89143228485fc90f111d42f60b68161043942ee2ee80310a76109285cc6b90eb20c0a85bc70502be155a85ac0f7122a245c40450b391da2062858c8a1121e1ffa857c4eb215b19c434d50ab840a080c17287c1068142a633982e4a14f1d342c346438112031219ac3350c7f017413745b38c8616cc31f50a582de1a7e0b1821c8d331a643d9869ea1471854320411d823e047410e50a1850608f284fc855121e23f226dc67d09b542761fa82e28f3316c433e84de8f2f1e5c3d78798a13716c426d5083a10620fa84cc7ad0d1a248484bc92311dd226e48788a08fdb1fb444d5095921e20fa849c7630c8121c60aa821c8ffb1ff44384ee18c2e185477048df8bd210640128426916b1fd445a47f18fe2237a848c4190bd2109a847c5e90489423645189031165422e23990898ff22112843c641210b2284841c90f11c9229e78b849f1e3920de488883685bf0fd416f47f98ff2229a41ac90f1069420620c842690b32164421c903108541fe0918146901b23dc406507d82b20574011507b82b6055c011507982a2053c011440b87de102a83bc74d0336161a83ac0cd01ed2bf6030826e948f0f24114840a87ff0f9c1ff46e982420c02371c6e90b821b8a520ca4106aa0d1c1a98a469483290457e834914a929061a58357148141ce83983b1073a2a2a839cb1b074a2a4a58bc3a5162d41c6090906f8d620c02836c203041607a2835c22502a60622834c205041a07a26ecc44308ba11646ec50679e4e1a1479250658f6e1ed4831c05900ba0872830cb770ac22db282fc03b028d417615a82b11bf1) (ReplayFast.packedGroup 6 0x49b6102840aa4d71304346845101ed48de0c79236a4d306540cb8022a46f0ebc91b526780da008a882c22f220949960cd81e8902318240358689102203e2931c80d10594986477868aa36f182403591b6a4bf06648a5525d8f621ee43ca525b8c8223ae40288eaa4b31bf43e652578d6a1f3292ac22924a1494e84084b6a4a31f9c205524f8f2e49360209140a497116478b524980820912923c7f9105d491601780a4a4871d5c1cb524187761f541ff523f819a03d291ec7e1232948ee8ca82970f5e1ecc1cb820d23f948e68a5828d221148de3a0837ea46b189c15252338bca4202438c5af10e148be3ea922ea4631f9c34e522f87fe1db4916c8ed110548ae0a28143004548a645f8544a44f066c8f152258c6a12da8fcc7db23f1488e16f82e50cee0aa2910c20d214d487e8778806a43b084c0c0521b853618ca90cd07b0681485e06b84c0a42b1f9c8f952138eb2162a8f9c22d23e502ce32985d0815302cc0548022a3f747ec2ad52118856483e379814b0a89483632c8698a41701d4904c22b0211481e0a9833ea40b17041805203819a48061ff91d301e947fe3a9819d05f60e628fec297213947ee86e8398a3f3475c8e2868aa3ef230441051f5834a16228f9c36b081920ae415891ea3e3064c3a3837ea36706f48d980f48aeb064c2ba51ef840a084c0c151ed80aa09b2873d0e7037947ae8e983fea3d3178c11f51e7833616228f2c06b01ed478e23c8588a3c311f404b51df88f2136a8eec17f0819476e23c91d9834a1d642c4468f8176043a344c68f0f3e1a228ebc22123ab1f6c1ff51d3901e22228e8c0dd2139473e01b8242a39b06cc72250af8caa42ba8e5c8f50d19472632f80bb0971471e21584c0a38b222c47d51c380a601da8e0c81101ed46fe339909ca37b19f484e51bb8cd60b52714ce2922f146e61629114a36f03dc408868ca36b03e48d9c80d104d46c645a8894a35f1cfc2b948f191e21db28d6c2130311467e05c81e4a30f225c41751859e263b14781883f1bf9014e02880530439457e3fb882ea29f08b4206514d83fe236a89ec0f50d16204640888faa277033c07b51398ce21a7289bc0370479447e2918e36a20735846d082b31b0143ce7058f7705663b52870c8f50d15436e33982e0a1af04b435d8302a1ab003c00c8146a1571dac2ec876c85bb0fd416e48478466211a845c41d227141d689d826c92570fcc879492987e6453a493c3f5227924962ec90d692470fc48cf49218b5a461a48bc5a723092456159913692231d2c870490f8106422a485c3ed2299240e1fa915e91ff0f9c88148f78822447a42ac61d10a9234e15990d491a3081c855410180660402463c03121b50bbe11a82ee88030f9c20042d387da0b4a14ac23305290a4e119829288ef105423b488d844641d2196c3eb06590956118825484a308c412842538462094a12bc23104ad0b561f682d488e7105423942f3846a0bca1fec3e707f90fee1f383fa87f30f9c1fc44258822109227fc41709fd10be209842e89fb105c27e4503882e140a2bac5a70ae912fe2d584be903f223440f488b911a222a43dc88d10f5214e44688529023223440841ff91a607fa414c8d3105122be46988ae90ff234c463480f91a6203a0a6c87f0299003643f800c90fb21fc43e480590fe201242ec87f10b91fde46887f69007234440148b791a222da47ac8f711e9213e47b884e90c3242c43048bf921622fa44fc90b113d23b648b89149187245c4614875922e21d2424c9171091235e49188d68ff7248c3fd48c19246230245dc923117522ae49188aa90e7248c43948639246218a471c8ed11fd233e47688ce90db23b443648cd92062332451c90311452006481880090d724444354833921e20ca3f5c90f0fd522c648788b08f5b249c3d648dd92561eb246dc9290f59236649287ac91af24843d6461f91c6187a2ddc8d90b75235646b85ba906723542dd483191ba16ea417c8db0b7507fe41881fe905b20bc0ff481f906607fa3fdc82d03fd053640f814c801b1fec00647f78fee00323f9c7f300191fbe3f7800c8fd71fac00651ab890a130c25c437b87d20dea1bec3e906f90dfe1f4837e8ae7169c2b945438b52150a2a2c5a90a8913062d584c088e310542384475882a11d2237c41508dd140620b8500a3030fc48c044278832109a853c5ad214d459e3dd9166a25b16bc896515787e2455a8b5c41f22d5448e30e9122a1eb1aec87a50bb882242ea869c05721a5438e1f490e2a1530fd485450778b3e41da850c04121410b861fa82e085cf0fd417344df8b62137a2c1c5ad0b05121620e848489b316c426c44d78b62135a26ec5b109b90cf61f9833c86830fcc1a0434387e60d0a286c41f0a190e661f8839887270fc41c9439187e20e4228ac41f0a29143e20f850e8877106c21d455b8b5e156a2acc5af0ab1155e2d7855686770fcc19d433f87e60cfa523c3f1148d10e620d8438886b106c21a4437883610da289c41f0a25154e2d785528aab16bc2aa440787de101a204c3ef081110161f784048b1716b42c545878b5a161a2c2c5ad0b0916262d68588887b106c21e4e8f86d23a3a8bbc5e322ed458e20f9162a353179c87c51078452441a85bc5af216d430e1f990c2a34f044402c826c85c709a413785f705c546960e2821c9037234440d813ca347)) (q (ReplayFast.packedGroup 6 0x4f3e04080a0a79b05f40b5821ca797066c2c553c98102185423950338c2e0acc81953c7865e09ba9e2c5ef25c14f0e41b87eea7830cbc180530d8e0a4c32843c0810c2a421c23953b9853a06841c853b58fb20ff45f8871aa72b1cb48885279844249e29bec11b0d52140285fc7871abb177c3734cf580f20aaa669c117026d32be00482f2988f185c3204c3f874629e261ec72d0dc92fde39686e297e3222c486485d85e621744184bd78fb210025e8c3bb151d2f261ef875d0c812e7e1888b9e827f04fc859889508492e7e2ee8031173e22642124b9f822e2e4640e813c9563048c82f4955806204fa368d3b911d21902127d3b7191e0fc41f982ff0b82093c8908bc8849f4ed49db8bf707e60fc417f85cb07ea0bf400e82ab17222fe435081150c6a2f5c9be87bf0f6e1e441278c3f188e33d461e424f862e185c127876318b1093e612823107e60fd41f78ab115be2b344aa824f069e20cc47e86d097234ed45fc83f107e60bf417f85c1022a4d6c5fb93b717ae4df462e8b9122422e7c6384b9197a20a245c8845d17e12e7e31a87bf0f6e1e4467a8caf05122e7c22e8cd299eb14ec01883f107de0c643b190bf15ae2b7c48083a127292fde5fb8c8899330aec9b04bf7a6da2f225ebcbf70bba17645eb936d19e92fde1f883f31932176c9b78bf726da35729dfc6170c794ef621290c50c794eee2918424a773225c85d53b787e20fcc9b750bf8a4e1a8c85f4c9985d232629dac3f107e64b229d9c7110da94ec62928424924b185c49253af810215b423a53ab98ba12ac6444c25984a34469bb8c5c908b21144019368984b30949d58b99184a4e4422e84451a214eb63579152a71b0fc41f983f5054a4e3415153ab850a4d229d4c34d16094e9e2ef87870dbd4e963888af0a747172c37053a18d5e45629acc7890dcd33ee1f983ef26b132661f883f319f64dbc64c539f80fe02829cec5c504e14e6e1f883f5273318c404a82aaa72f185c4195395a22e04fa9c9c61d08e54e461f983f5271f17f40308270a71b171400b8270a71749dc0dd53898d0a18f29c3c547270b015c21d53838106187423a5381810202929bfc6af0dbd4df61f883f3025a1aec182537b90a623729bcc69d094a1a5a9b0c3f107ea4d829bbc04521214dd6022908090371a9408b881b06a24dce09e91930da94dc610a820703014dbe35882fea6db178c1649112a6d723ac052536980fe02929b3c1750e6d4d960219232a6c7077482f536181120a8a9afc34f159d4d762a3915890370bc440d885aa6b70fc41f982ff05fa17040098242a6b34d441b95357808642029aac5e5084d4d4e51c834d15b145ae357916aa6a31edc3e2934f8e6605dc398534d806e4d2e2f38242a6930fcc1fa934780aa09a247fc3b511fd4d161f4874111ad4b3e102820d259d4d0e1d1814b0de60bac1a3832b11fe218c44053418fb648061119200a67f222c46e533d8b8e10e4284855aa6771f8c34b52578d72495a99cc7410ed94a86011900d25414cde84e82e5053609742e853358cca13a4346533382aa060a998c7b1265f1f0434b532d811e0214259532b8172089c0f45329845a1012993c1a50eb2161a992c0d901b6008a991c197032a499e0389266a3a7474c2005321831e4c7e3a0837ca63b1c0c1a1531b87a6102a832c7b320ca0b92196c6f302960cb298cc22f26270db4989531790ca21da98acf45088a3cda989c7e508194c462c9859116cd4c3e3028a68a61b057c2ad530b832a078a984c12b024e0872983c73f0b1e44c2982c3f103320872981c199072d11fe0cd847f0b114c065bd89cf09ce2d5a97fc67d01d2137297ec19723c3038c8f052b782964ada97dc1d102394bde1bf92f707fd4be61bf92f790ea220a97ac08925e7189c153525f87a2497a2bac7470ae94bc64e784e516ad4bbe0cc9156a5db1ac437252eb8322164488652e9a56606948fa8396a4c3235c93050e7843e203c41490e6a5cf121425b52e581ca09941725263a4c603d28dad1b503714b6e96d819f05f94b8e2ef86e0a5c3012412a52bb8cfa4aea96dd0dd25b60bfa96fc5c122414b7631782a8a5b71ae42c352d98f7242e419f52d782ae0cea96ac0c3079a4522969c0c307b94b4619d86ff06054b3e06181e2a59b0bac87152cb85d60df2964c12105f94b1e0af8558a58b05542ac52c3851a46f2960d00d05c94afe20f841d0b094af61758eeaa57703a417252b9851e4424952837ea56f1bcc19552b589b6451c8de52b389024abe0d18588a45311e4957513d8fa6087c31c809d227922b691488aca563067c10e52af8f5e1ecc956c5892557083484d52a986be103494dc7b10f664a6a953c82b03794a9643a884ca54701242f7915ea5430a6484e529f841a162294cc25905c20b7c3e09298a48f130425f85ed248e11d294ec4890b154a6e12c82e52533084c1a052978bfa018421d523b878e48ea94ac297237b03a48de5293900a2262448c7f710891fc63f88890a5230194123828aa51f00d40298022a51b3fc4735853b1fad4a2e1068110a51317e421d51e38e9a478a943c15303094a1606c810ea50716fc2e586e4a503179c11f51f5854e0a8c31891f4a4ff08f411f80110b7e0a9a93ec03724f7178c122527987fe06f493bc829111149d606780f4a4e716fc88952718fce4652937c7bb23f9) (q (ReplayFast.packedGroup 6 0x17a41448c61175711745cd4ba99a5a15b46a24aeb8d0a2df2068c00b26da2f32005c00b01a212442458c870cce31823e5c2af036e0292068c0d117f914662c98b5c81a3321c64685d3001650445d680d127e21f2c5758c87191a002c5d680d108b214623e5c5192822116459a4519a7e2504428c8b350f962ea469d47cba8221a8c3e58ba91aa12cd69f887bd042233a435186a919fa32745a68397286d14669f885d328221464575cc430a7e33a411982b30c2e105c868848919c91466a0885191752312228cc41127e2174ca0882330c2e2ea469d87cb1aa2148c894888f106617bc2f685188f97026457540d1975a50440688c432822321c22193fd188903465d68c61190e2eb49f88bab0f96185c15985d3082200bc0688bb70d422cd46a3851d0d5220fc656837528692cd62f38b350dcd1f2ea088c870f961f1c10d82170f8616b42d885eb0bde17b427c85e7166a1b9c2e586b1090a005c87d8c2b213a41d25dbc02f0822185c159823311aa20cc8678801111e4da42ca912881a308cc0208c870b5a16c40688d570bce2cd437386a10b9623542428801003a4da40d481469757185c11985d3176e10445d580d11a7e148c351918722512ede30b82b30466174c674853f19e2105c3b086a3219d2ea6221845d27fa05d45d44bab882214d449290c522512cd692687bd0f6a1e541ec936695d72d34a0948df89ea2d3a005c00b11be00bc63044f7855a4f92023c42525260292005c0470016321c64684a718c21284333404797fa002c64387c70f6a18d434b804727e2319c63984f70d0a31bc24d8c6108b231e422e8175173513de30a80810ba61ed42d782090b5a01046498b4d2282102c62d82ad166a18f447288e91136200c23a80a507662b9427a8aea808f002c5fe84f718ce321c2e993f11756011c5d6c0432121011e35f8c870ba6011c6304bab8c2a02042d68899112620145d544f78d7e2ff400587c704360ab415a82b318b630e402081df028e091411e801d0b7e0a9c17290a1050a13da5d5c8e7014a19040d48b618eba168a5a6c1df0b5a503227bcbfd042e082427b818892fb189c154466788ba110c22a8d03283a2eb2023cc870f6a1f0c9a7804689f71ac485f404788b245f46768d51277634ea005cc87008e13ec60d8c0d001630143338c09283a11745cb466788863012005cc23190e175430f8c150d46147c333897d181217b4005497d8b5e16c421a85eb0017002c24e86151841199e6088449181250742318b968c3f16bc2d6916289f7011c63f861f09f613dc9f887b50f8616b4398866712fa15b428b8b6092fb351c2958b648ccf16b469d856d16ed13ee63f80470c3e4fc433385ad12fa35446a3851709f525f6643870f1a76147ca1d46678e1245f230fcc870c3e13dc691461f88ca11345d5941d1a01002e2b68415275e22943fc88b5105e002c280453f8b5e16c42f785ed185210f466e45198b5e16c4616843d1a1513ee2b68b5c89f316bc2d88c33087a345a27bc7b50f86506a25fc04308db178484040d18b5e16c42f785ed186210f46874047990e4fbc5fe9365097e34fc67880470a32352c0ba845d176d011e04c8c8717fa4d9406884bf19e212dc01785d701021094447889b008e11d430e84f6808f187c2ef8c870bae4fbc69f84150b5e16c427c897d169a11b4023811b09f6329c41986b10bd61b9c32585d0808f321c3f580470886343a27cc4f90fd6011c687853f0096352c0ba8bb6808f011c2d785b1086d187e11984f7a866312a25fc4bf09ee15be28e8c6089ef4fbc63944bf81a24fbca1c856d18e510b6313866081a34fbc04c8d1f1a4e33842eb802f0a3a109444788b1244a34b42ef84b101a24df465086b1287a1b9a068c4e11a4e4fbc68f851d005e175c212888f082e16bc2d8856f16b62d3c4c084f709f20344a1f8d010bda10b441987eb0cce01fc25f88af0c3d50fe2d785b1086e015c22e8baaa87b197c926522581324892a1dc56d287316b45ae54218bca109ca1054378d6250d60908302a8670af492654318512473aa17c5e7285b00dc122542b856650a69b4929311ed236638b890911b11fce3f988a32791509e45088f6a84b0b14a0151638a1e458c00985c12101508e2139365284345c4a0fc72d22f950762d785b127c5506e0bb873322f9506608c83170279505e2e38300a82b0b1c1224925856624925c8cb9111314d9e10d94110f8e42748d485e700821f2c10b87b50f8616b42d88147003a006409084850b8a172c83a86e506e24d9c1455413859a4932a08c5ad0b62503e04a8631090950363c585a2a8171ac41815409805a046420b85250fea44a206ac0170189034606880d50fd5501e1048211280b4f9c9b681e4a807179c889540187020f729ffc5af0b5a43d29fec5af0b5a16c421a84370b8a005c2425193a3261b5a9fdc65509e14fe632a8696a397472c20053f78176482a8e5d1cb110d4fd6916876aa7e7178c87c53f18b5e16b49f653ef8d5e458a9f6c1230a1d43d620f90f4a7d7178c8e753e9858e47a25efc30902792f165ef843d17894f9e16393e58bc649229f1c057086d4f863ac81a5072d4f7e30a93bd8bb64ef29eec22d06de10329edc7e30e6d1ce63ef8738a7b30d941a053d7a612454a9eac04f04a54f4e2dc8500a71322dc42d50d1a1a24e229e8c74d0b05) (ReplayFast.packedGroup 6 0x1f44362871aa98b1b6c3c749e38782278aa61c25b00c553062d184b6a97f155c2a9815d087152f620f841b0aa552ee20f86bb0ba14aa61af92a911a30964468494392861742a5cc747032615ca3ced07d0ab11c8635786e48e3b1c843ce871ca96f159459954b58336144aa59c19b03c952c6362876aa94f1944a5354af81d60872a56c59b0b1152ae36586c714c552a604682a6a94f13bc34c54a58b16082c2ad48ad81ae052c456482b8ed620ac0dd54a38d9a2bc2a50c6c70d8a28e2456c42b0de622b27dacfbf1f6a110c7d4549f87762792813d0272042112480151a7a3da469a8f3c59f23cd527600e801901d5526e0af8342a933052c2a153c386c61cca70ec0812785386e70d87111c3922b645684c0a92f409c80550178b12160c0cf91529b9b405c6e6546fa8de0872a4ac129043910be2f9842ea92706940ce8512a923057c1a053d58be64f52a3dc12928f507069848512837f06fc0f781c0a91f10e407282dea89351a40309448a8ef021ca3b548d83c212baa45cd570792190aa44c19703420f8aa43c289226d52162cd878ea90706941cc546980c209b26f4c0e128d137366f48dd91b9951be106946f05bd52066ee8df10886374aa3fc1a503360f8aa3ec05f0a9e10eaa3dc383060551e6175832aa8d71f44363871a81ab003c06a4a85a8d62a141a38a94a8ef07240625475a18a23daa39c17f02ce1562a38c4c900c210e2a37c3870122488aa36c387055151ae1a58355150151a604482dea8cf084c0845465806e01d411e5463845e1032550ca7b15421b1c54f5461803a0312a2fc59b034d517612c93d8814f06c4a0440a3814e0004051545b921223caa2cc4a30211515e06e82de951f515c1da839d151d515e54383a9152d2ab636686cb15595156100820d0211514e11381e2a8a3015c21c544f8d4a513608b82f2a89704a418054498cfa376aa23c4c91bb55116020823ca887003c11e544180120292a1fc227021150f608b8cf0a8770cbc61093c6a873241438d5433802e0a9a882c4e922094f5e9f793d690370c5c40d53378cf64cda423c2b3108d422e314908a9257173c49553b38baa4eca3e5c07f0f952ede2ed8bb6a76300c49d852e98eb24ba2901c223240545a69a49168a69f04a49a7473987e21ce2a11c02f0849428e2ed90a2a0cb039483253fd85664ff2a10c7e7081937460ad8dd0a78b09e49e253d982a64f62990c3af264111fe2ce847ea483088492051e38b36478a913c59d244d44a6208912890ab08cc42a52f585864bd229fc1310a7d41de2d69076a8370804106810ea8270f741f2819907314ff603f861705254f7602081df028d4f4e08e8146a58f1c14963531b84524c6a195c6ef06554eee14b93e0a75f066c2c353a5939613945a9539780be10da9b3c20b0406079299ec01902b24cf29a9d35309ca13a45aa53539382138c4e64ff98c5212126efc59d0a25376e2fa84389bab016c10e4dd184be0d026e4c4e51661371e6e38dc91bbe11446ed4dc99b8e37546e484491ba1371e6e38ddf1ff2376a6e3cdd51b8d3fe66ef84631ff1376e6ed90089bbf115c6ef5027a04e110c21f9042a04f40ec22a9026a04b17bc1294ddf88ba11148124ddb88c6112c8004dd59bb6377c2218dd49bb7115421f8ddaa69f084410792b1a4ae0c0a949c5b101be0872935c41b0bfa1d22912c8cd1165461e2d48b70a2c70e741d089f0a20b198c0678889110e203c45788f524d543ee9b68698a1a30f5488250bf8cea1742850c7bb2135424631c87d30d15355e04482a89a971ecc3dd878e9a8b1f743984d3f8456248493385ad256134b63f293dc8d1f13b406f822f0d1d349e114840899e31a941784c2981a230a46188cf09a470e6c0f14cf1826233c46254d1f8d621b82678ccf118c2345e2f294229a1f4d5c5fe4d0b85724272680c28500ed30a661480d099f3179c3724cf18886309a616d353158d30a66138c2d088630a2631c56d27a64eba616c13119e230b4a108cf1185a1ed42d787c30ad2318c3994cf1889a309a653c5c1048530f62f38c3c994314b42908d3a98c70dc488d4c278b5e16c4631843d184d312e10b8209030531261e88792988b04840a34c33862e4e9236ac5270da930c6142934c9843006418045eb8bda17ac6104c2b8506446a610cc630b5e16c421a4bc58b5e16c45e24c0d81120a9a59ac32f05fd199e2d685b101161212068c53f190e303406884a90946199c602453f981a03442568c8701a2303461084a30cce1f1c3da84a30d2a12a46438c2b0f8633e429f8cb519ca1a1459a873319fa1c445bd4b3589524fc4674841703ba16b49268b4d0576168c6618c43166a1d748aa4c2b8ba6175c2548cf89843034460681dd007a321c2d785b1028e05dc254801902e610dc6088dd919b9306e35485ed219d3046226844319d930360058bcc95d708cc2e9939681a3002c3de87b501a22bac3c787950bce44845e64aeb97fa03440058aeb179a30343da82c503b646e48f983e4981b323462d876718fd3026090920524912eb6180839895d72ff4068800b190e1f1c3da8697175a0ab45e68c8d18fe0b1415d85d318b630e46048c67091a2bac6374c098c2e428c04188e5212a226c891847506ee15b462993ff18e52eb63da8041190e1f0c8a08bad0e66324c62b871116fd2eb60209249047a)))) (q (q (ReplayFast.packedGroup 6 0x149472155c787b2197c3cb55c58c461982ae1c66309c61a32ae0c3d524794bde3dd87af0d2d21d606181ea909b054c1a141ef873e0a3c3ed866503de0b4c0f881f725ed07be42690ef10ea22041bf81ef23a956fe6148c8682831f8c34e413b8282000c09d55bd86de1b927c7c119022e3e3a8e6c1b3036e38d273fd1cd1c1539c673884431cfd56ce20d95b29493276452b83af14912c76a9f8b1cab77299c536859313b556e67b88f4308863cd2adbcf171e4a110c78c55518c121a22a2dd45b0e2d3efe7d484591f7d3ed67da95511f6210fc7dd55158fae545290bc66b242d4cf637e933ca3cf1d348f354918e0a5242a34c5fd28d111fe3aa847ea5df0f44977485d846a21728dbc4e9236d56d67888f0308863c12a24c5f7289156ce2fa85d0ab63551438987151ef156be01b95a2ab5b55dcad5c52f0a623922ad4c27f10762212ad3c0571bb5569621f84551fc955d602a9580a2f3165c466c8cd11253a8682685251d41447eaba911f22f1568e2f18240ab43568472485351c6d568629c85371e75567e1a78a42ab3b0d341ac8b0eab372cec2b18b44ab33037408455978bee09aa345c68b2a9156566c68f1104f23a92ac9c547025d55567c091508cff17d4264867eaa272a2caaa4dbfaa2636faac8cf810305563e34591d4ab1b2944522834f14d5562e7888f0308ba36328e2c4c92ad1359e6b384431ad140ee22e844520752da6305860916d11a2e8e2868aa727020c9c955898a6a14746f3515f809e457aac3d0792305561601593de9cbf396473285231cbd560e254878eab0317dc136557f9ef614ec723557daafa14ec2928fc6aafb3ecc2938faa9afb045c08c8da89aef55f46b98d770a4635f2abed57d0a7614946f3557d9ba6149c6e5557b8d0a3682abccf6f0a763902abbcf3b1e6614cc71b5575a2f2149c29d8f30aae71a8c36b5571aae211842298d90aae3365c22d8f2eaac7558c7ab4f419e82366c2288f6caadf366c7b682791d5d55b6ab68d971eb61174797556daada11542318d90aadb367c22b8f36aad7536c9458111252653f2ab4d3151b3e364c2218d90a62b4c54228845d1e55559e2b4956582aa156aaa9c3a12aa553ee535856314c936ce7d48db308ba3efa6ded4fb1b8636e422a8dbca9f753ec231845d1fa553ee7ed84571fcd0b6616c94faaac7366c22b8f32aac341e40c455258d76549287bc4ed21ed496e30b82b300fe496c0505555aaaa2822aafcf031e0a11146c6555d9e723d1c2228da0aab7556caae8f4508823cdaaaec44d08b23caaaadcf411e66110c7b64dd99b9a3764aaccd9f08b63cda6ecc4651bb23642aa3d5592a8e3cdc21f8f44aab33cbc79e84431eb5555e76382b31e4d4176157905d1dad555658d83ab1525554e0c79278a9a7534c0c055519f6a11542248fa68e3b1f6438e8400aa9f4c24287554d8c0a1a32aa5c7c10bea52fca3341c18f921f1c0e04e919d22148c73b55498fb61002345c7db0d15447e88f8e3eaa8f112422a8f2aaa8b3c347b687111edd385e2228e1695172a2c4ff839f13c9550e23c84d8aa8347148ea4a8b876e0e8454554dda30253748ab553faa7e0e8c1dd89feaa7f2cb41d08a1eaa7b02ec2594b2f852e06641e683969447048c35e4a0394460e8c1dd8a029447288c1d08b2ea8970e5ca258392aa77138434c55398416084c04b9078aa6f1f243e3862b05565444046821c86570cac0fa837c8e3b2fc438e5535a1ae4c32a99c04f04a954ae1ec87bb0f661684a95551d8fb25472a98c0cf019a2adaa97c3c116592bfe56f834b15fd2c6639f8b18aa5b1eec3d982c9058a1e42885c3d5221554ae32f8794aa535464011552789461e52885c65f221554960968512aa4753f42ad442f809e10baa90c43300c537266e489bcaa3f10341018340a94b1eec3e094a4aa3b1f445a34fb99f723f242218facaa3704b498655198f921f1c0929494aa2f0a241428340850f0cfc1438342aa230244a884b1d94122c6c1d78b469417037c26c4a0194022b7458e83a7141554563ec8b42aa27544c22c84651b71544e7ed845b1b8536fe7f78fd708ba36faa88c62b0555543e11380b70211543600e8302a8cf17d421a4f818406519a7bec30d1f01395e7d28e5706223df2a85cdd112551e76a5e879ca9b7080ca6d55098176043293bd2770371280650089f307422b52500c3b3073a2802a7ac7c90f761f1c3d994f4aa0f0e641ef5505a03a416422190389bdb18146f69037088a406a845d08b096d44663589118aa07021c042821ca8df1f243e382d905b651ba863c7c90f8e53b4a5490c6aa03003c00880eaa9ff04a41c182fca9fb016c21c54fb8c560a9aa7cc2eb256d51cea289472a9ef024410e54f5a2c209c2a79c5f7051553c60078244a9df0c0c1a1528b84024a2aa6cc20329b1264620f9327132153b631582a4a9d7005c0729222a9d300f432154e78f761ecc3c884ad0f2551c62fa9470a92f49240c043fd84420ecc1fe5027a04e525aa69d4d3030d5396a16828aa9c7171c2e5867ea9bf1684a6f54e1a1e2090401b810ca9bf19546a554dd83420a9aa6dc21302215366109810ea9af080420554d58caa1e3a415c5951055534e0aa8568a9a351540f254cf844e037c05c84ed021d53363108660a99718ac60654c9a68a1d041d789130ed542fe33c90bea98f) (ReplayFast.packedGroup 6 0x11e484d5671841a13442c556698aaa154c10987c109b91db623d85d08317169c0c585a916da1db46488aed0d96159c5bb564189ae13643e082130ab51416106858a831759a4b2088b90b5214140c5841f2cea59dcb388b72acef59a4b2084e12cee166c94f5677ac8259a4282818b2cea19c433c87c90b5213842a3938716de13a44e4822b2ad559d62d484e12136135c106854723c62dca0c5c5052cd2590445c84e12cea59ac20d966d2c821eec2c584e12cd21414b3a966b09aa1f24219854f255659dc274859b03162742b3bd6412cd219c428284e12556166c5be567589c24aac2d4859b16e514163b68c910b521b3457496410a0a138445c96692cd6106cb36876d2cd2324436284e12c821414b3587bb2cee162c26a87c90866153c27496750317067c0d182010836008c05a8d3f031559de338856716f559d62b389ce8a0b138464888b92c821db4b3486cd083e59cc2a38505217e135ab39c5a915d14a7e26b84d90f764a7a955c5830b0a1eec9555213834a484ab34c76d192216ac2d48b510ace59a45ab476d8b562d3c2d48b5b2cbe1db4b2088b92cdf13844c28b672cda1d3485f8505294b166c2c1476d8b4e2d742d58b4f09c222e4b20966f0eda135c20d966c8edb19c43dd87c109c222e4b20966f0f4a1e844c28b63217e13a428289c3294a160c9e5858b0d7a037c219858d142608040d181a505d254a45929321016a0ebc439818b1226109c3b68635096559c628290beacdf16a45ad566d89ae426c2a38431041a599c2c5566ba94a135ab33c7510eaa1742b32c671213559462d485ab16a15906b3384792c82594445c8c910b5659945a756698d962b82a6ac7df29a9599eb209651117232442d3966516b9344e689843f19e559966a985350a7233cc9ab8c1cacc3169c2d48b6cac83169c2d496412cb72db42d585a908f22d42b20d641091e317ab20d65b1922169cb30845716ba14ec2919641175d598e3e084cf0ab55986b288547087e344ab2fc5a716b9597622b8bbaacb732442d5859b08f22d3c5ac86cd15c159663ef869aaca3594445c9374acaf0ab48475655807a0312b29c8a108ed594622a8c5eac9f14d46a4564b8366229467fc8cf0b312fa601f908097bb18942e84bc18a8e33fa30ecbe917822f745c985c72c9511de2d585a70106187423b564d8b522ca455183ad16e54ece18b93b2ac974e1c5f65633ac7658cc65c56498b5616a45a891870ce2591e3f18694ac871f8c37c8730917317a445c50c9856a432245cc8b9192158e62d585a72c712f065f48bc117ba4d745f6541998fa32e62d396429967169c2d486a309f922e62de8cb308ae1154229843f1776353468993850a8e35042d486a30b4e148c27e88b9103a05d40bf8c1d197200c4a0c4cb38b7a33cc224846308be336c5d18ceb270a151c673817502fe159c6018cb30a4e1c445b2522582ea300a2cbc5a70b521a8c28f8597244a13f22cbc5a70ec2147c2cb56458032454ab1fc5a70b52148c351963f11ed590e3b08596ac8305d4609563fa36213f2b1ec0850116426ab1dc5ab0b4e18542375639810211c2b1bc1b30b3158d623896339136232ab18c123004558be35482f0ab8f1684ae3562d8fc2101ab15c57b0a26143c37e92c4a2a301b48a856298c2a11d2847c045211d581e2b396069a0300dc02a8d00ac4f4e6484d56258db61b7485f562387e61bec3e640b38c9202cab10c673028158163ed9604a0c70184b104ee38df21cca76fd06304e1361676f8ee308a23612b10c5fd087158763808558a5bb0e2496e49898ce642a4b0e82e0930f495c17f494d929a26244cc86cb12ad2536a5189870d8e2532a51c6c52945587e35b86b30f99587607082a8ac371ab435587ccac33179c37356178e9e0e628f2c22309ca47928ddc0d72375585637b86f50ba1584e3f1918d0dea1b6c39951d38446474ab08c3691251583e9e790b12791474e8e980f6ac1b1beca2e560b8fba1e3ab04c7a70d19581e37c8558a327142c2c548c78bba231c3529192ac0b199406691b6aab355646cd8f6d08ba3ccaaacd55908ca11646c8560382fe556ab00c625090957fe21a9467295717e43e65253a4a6011425b4a71a95629c2afec0ef1c1d57ee144911aa5cf4b9c8e755f9a24e0792236c4b508da12c2afbcf0f1e261d8478a5253896e17a492955f58b7e4922af9c5bf24a557c694b82e50cfa519aaf7d2972ad1413628e8535209957b60a2814307ea403410e8197245557ae88d84b6abd3008c806805505c929c65788a610d9a29c251ec605147926ae57784e909c626aaac7c2232b1d530e03794c2abcf107420c84b6a5cf16fc97355e584460ffaaf1c2230fb644141ff55e18cca0b54425954d8fae55329bdc5ab07da19ac9bd82d4abbf474c07a55dd82a60602738ce711d15576e2e386e4abb3177c9d18660a38f107420c85cd0b8619842574b179156471a548cf2f1eb214dc71e4a898186500a53dca91162e29ec1ce8a88962f0ec41cf8ad095232a4458b8ad8ab5b3a848105577ab5a55e4abb51eba3d603e2aebc5c729f95686ad08f351eea14ec72155d58a6e3cc2ae9c5bd0b8a1982ae8c07700a2015c26e545b89ce4d0261fd45b0d1929de5478a77187e29faae7c05700ed573679a845d1b39297e530860514bd572e7b28f370a4a3912ae4cf351ec6)) (q (ReplayFast.packedGroup 6 0x1e942d381f30f422e245ba84e9170a272c3f0868f16f22a94a678769078628625c4c7df0fce2de45c48b3e9717062c35f87a90f421c6c22f87189713243444588ff91fe2bb25c2c4cf0e12049c0c586810c0a1fa43bd8d588edb062c35f87a903e61e843428bb2899f049cb3084610f66062c2d384e1131e2ddc39487e316ea2e8427489cb01be2e2c3b6909a88c311840c586af024e1ec42d385a916da44b423085a7024e062c2e08729170a2dd426784e926aa272c840803f21ed2e1639488b38fbe1b8a267c5a716ee062c3578b750c0a2e346798d4102ea2d742928c1c88c3062c35781270f661ebc270847908c1120e91683fe88c3135cb38909a824f062c3d281f309c2049c5c48b8f0b1a11842e086ad0d5e1aac24184db2c82597c9e59213214259c42ab909b2cde19c45098b2516c60ebc27488b313861814342860916ca48bc52e93191665120e09385a708f22d72230cb8909c22eec2418461099e42fc23c966c899f049c0c58b8f177613842ef90ad16c611e40c585df0bca163435f87a503f207cc270859d0b3612cc5098b670132133c1e08ae288c32e842708b891776120c2d284608907107c20e841b2cd5118685f846118ee599c2e88483213608645c287cc9777049cb2f4b8f824e169c5c78b5c9743062c2f288b8971f2e240c584e108f24aac94f841f0d5e10c42a38ba1255a1d54b338b8f0bbe12ba5d0c18b0cea2e3c45c4b898b52049c5ad4b838d5a1abc9d74b09834a484c2888c4c899f4a9c8984127824e1c240c586e30b4e16a42678b6d031613842cd85a70b522db43a68479202e1abc9554127899e062c35f87a50b4e16940fc81f30f4216a45b6898b230e049c50b8ae9026a2c241cd882b16e61d34b1286db0dba1e2c5d090172742120c5c18b8897431d34b1286db0dba1e2c8539017041e120c5c4c1ed0f992c262d484cf024e285c5748135230e169c5b6818b0b4a2eec5c48c0127422c247478c41024208ac0b6905f13922e840778bd49613169c2d48b6d161241c464a82eb1652326e0d28c4d8eb20e52620c6fb1d1e054c3589435034a484c86f84d304392f761b7840697770f041d98b7316761b6c36e95bd080d049e26785a90316169c5b69187044a31045b9819b15d2049c5ee8c4d0dce2eec1da8b3b06de349a626c5a90d621ab4747839516122ca41d482eb19292f7626785a90316169c5b69187044a3104093839b17761b9c35685a9099e169c9138b6c9777062c2d484e10bca177c5ee964916de2eec5c3cd430a4a33da093c2250b4e16a45b6819b230e062c2d284e10d5e14448a986e71d1e049c2df85df2c922dbc5c38759072a0e6498283cd01d252a2620c19b0dba41dc2cf93a103ce44840f24bdd831616a427085e50bbe59245b78bbb19ee307c66b93a103be350c28e8d5497771a146424b878b522ca45748b0905fe0bac654868519551c762578be90969133e267821901be1c745dd818b0b4e1694270898f13962ddc37c84e916ea19c4b0d87cd0d2a177c31185d108622e1c24884d69777169c38e84cf01be272c0c584e109d22dd43388bbb0bbe1a525ddc2190b4a062c2d380df139613a45ba86712c361c2485786de971b2e34b2e8cf2976710045f88718970b1ee42a896708e3b133c10c85a503161c74b0d8213041a138423c91e309ae106c2188b850ace1be43e685570eaa15e45c784af0bbe17425c2c6e303151c7626782130f8213542ac85670f82133c10984d50ab6062c357820d23c61b7c2f28b86899f1c74270967517661c745c28547031613845dd84cf2556166c3714bbb8ace2eca5c6c45508c62e8a5c2c4e12a851c762708b850e3a426c5c684d8971f17942e84b8d883619c433a818b0b4e13845ba95b309d217942ef89cb096612bca9e80b9154a28642d196250f162bb45bb83bd0c0a335238ecb8509c22e2c5d9818b26ea1c742a38b86971719e421884dc970f344c22a844919b51c765d98b850ace15740c586bf0b4e07cc2708b7702aa598c26e843126ea2e1c1f783f317162cfc5858455069e1c725c3c18b170a169c27081552cc613742188bdd083a1a545ba84e90c0a272c6798d4108fa08ac22b852510e22eec60e811f24cd2e165d98c4103162e3435786b10b4e16940aa96632c360fcc6128b8517062c2c1918177170d2e360c586af0b4a0554b31961b171a14942908b8b091e2e3a620c4e109b6426c33885a718822dd2459c18b0d5e1ac435088b29883062c35786b10d4222cc342845508c652f4b3b8c9b18823132b3bc6af0b824d5484084a7175e010c5da8521172931362d385a919be339c5ec811b0a064234b1c4c418b4e16a462684ab19be339c620811b0a06423423b54bd99ee4d545de4c4da5ea322a459c5a70b5234a46548d410236140c45988a32c7611dcb1c8d59189a4bd45f94bb383162ecc3e094bd0d5e44b2a5ec7c1297a062c2f390be9767062c2d284e1213613745d9843126ea22e645c8ceb08be33ca9bac41d0bca1db25eec41d0bbe2f725d9d61b0d5e1aac10a8556974f179c0c548b988aa114c6a644618b8e10c463b444b833e008a223c8b9084e112c2238461174d112e684844b176531de85f84d709ba120c109961d0ba122e645c8ceb087e342245cc44708a6336a0c5c8b926ea062c2298c5e8317062c63b50a18416084c850858aaceb) (q (ReplayFast.packedGroup 6 0x106c20e80e909bd03d64c2893724c603d42e785c30982414c74186df0ad24112741c4190836107c74d8e831bca40e46e78523088a40aa81cc419083640e2822c419083e4112741c4190836541473b817502e61cd273bc419083e3a0c80785271ced3a6e2e785c30dcd3a0e20d841f1d36110c81585251d053a6e82485251d35414e260841f255a03d4b3d5045a08a40542919052acf7173c2e186df0836107c20c81550aaa59ec4a6904aacf7173c2e186df0832106c20f81751bca253481cd039088a4072931c41f0aca157c4ca92ad1315130632a87df0f2a1eec34b4193818612da07ad6770b9e170c2e684190b92106c20e841f131e169c2c789970fbe195425b84af24ba1e5404c80b901861384275874f125a250c4bb896b019e0fa40c9910712e6088c1cf80f524c6480440381490f3e22ac2ad84c10856262ab3cc67109ad59de0cd92be9b9f106420d901b1b9e11447ff479981d21e6245ec5dd117959d6a0590d70252429ab38c5bd0b8e2e3ab37c6b70a194a1e1b49286acdb16740f24a2d945228b41aa8a24acd70894982566388964272b30c22d0fce0d8420654b3844a52cab2ec4eb20c552dea5b8b44ac93377c0f25631a55a435c747562fa576376c17256118f9a15fcb0f8512ac130f348cd55bd868256962fc8705270955d627693e2aae7024c24255658bf21be49c255438ace4e12a9ec56727c5188e33895a68c43188431187cca95f540ca5755358bbe1abc37354f78b463102a67c7b1081952f633d85d10c4e4272a50c7af0d79526e3ee8736a74716fc9d15495825a42daa2dc6af0a2550563e087b30e6d4f2e36d86dd0ba1450e1e99142a75f11ec319528da51a4ebc733852f1cd94ebe29885331fbd4e8615c9140a6eb1e2cb0c53738572521a9a7c28926994c669268734a62f1714242429b8b960a6a120c28504814be63ef869ca5d70aec60652e98f621f0434e4caf86ee32bc14a52b781ba0b92956c1550df2159c2ab4ac586a22b12955c6550fbe4682953c1530c7d41761cd905d227d4966382949a908b2114819522d9ef6383c1598ed8a45308b4aee429b8536249a910c3a905d64b3498b92b6a3ef130c9cb51eb8e4615a28f1c4c320c5477637d9610a39b088c1db809d23d544261b59328a12f425c88451a58742475a841c2b10c82420c8915187831e0ebc0de4bdd8fca2f72408c4e91021457ea9a90c2a1bf16fc2e586e6a14314d4a1150778eba0f7a82dc031172140d611691dca05316bc92c4305a4ae0c121bdc18f06f5405e351811926e53ff608e814702ca46927f3cec51dd20ddc78041f18bbe505207cc0352c6103ce07981f101f11c7e3eb8885110e242447a96090e3d3f4e067945a9cbf0e848eb818f25f138b633884eb0d3937fe3f384069a870f54b164d418b7a171c3734d1387520caa679c2a3011a53da2bcc5790a19336eabe8e5e98ef31dcad28fe699ab528451f4cabaa4a4c32654c11b2c5d32563e09575068131de7ed8fd308923f42626c7b90ab531062589601097130062ed85d70bba416a42fc85f1ff92eee963946929210c761aa83b50d8e0c725d9c3f302ae52545d3c6fb067d2e8693481e2971f2d0434b4b8d805a06c40524b8b806a4f4c0e390bc9713054c1f987cd06860e3c9a748ad8cd622b25c2d1cd1be606d46ff4b83843608242d8810f26a52d564759368956f0af4ad14a89846601fc3f548c38462457a45ec523284638b4ab948b98f8e1ed434b849d0d39217e81a852320511406351850086570d2c17587410d8e0cac42f831a899f1f9c34b432b90c621cc195444ba8d203a483144478b224bac8fb89168347230c45e418b8b362d4a093c59b2565010e0d1844a807f16a42d5812716a2111c01f88b90a9e151c5d389770b4e2d4c0c58b8d28a2171c02187b7170a1ca49a986df1a7e166c9104043824e111c01f85ab171a51442e395a70b522d4445c854d0a8e2e9c2d38b530316169402186df0e9a166c3e6820f214d010e093803f0b5622e42d4856716a100fe5d384e12102109c01f810d024e111c5d39081001e10e42e38ddb007e062c2d58b4f0086284427089c126a62e1434a84a70caa19645ac8a990b2a02745f74447974e111c09385ab174e16a45a8818b099e159c37244cf8b5616a45a886af0d565592021c1270b56169c5a9859d008511fe0aa81ef844a060a021c1270b56169c5a98ba703de2fa40cd908100862a220f7c4cf0316049c2d585a716a62e9c4bb85a916a2169427084b903de2c8c3ac83f1170611fc2e8870117121b9c3bd865f0f9a19ec97441ef8b5216ac0938b510316169c5a98b83174e25dc23f85d10e0218d40cd87a50b4a2e240f4820704522cc45c58b590ef61d3432a865f0f9a2d5454c867b03de2ada5c5c18b0d7e1e940f987a10746120c3b44b8997064d62544c22503c9133e544818a88c3334466085371801049e5d384e1024e133c230818b24521df43734b858fc61f7c36f48ff8efa1b8a3b6c51d1a8108be1178404899f169c267876d11fe2cfc1aa8aec91ff169c09384cf0e1211840c587e10fce2de436f8b751712177c3028d588edb133c09385a7170a23fc5bc87e10fbe2cfc3b68b7491ff2e142678b8b121a222c2d381f3171223fc59f4b89824e169c3f38b7509d218e44e5868f15492e162678b8b120e23b4093818b0d7e) (ReplayFast.packedGroup 6 0x24cc42f4939897a106c4a685cf0b861b7c20f8938929b12f42e785c30dbe257c20c841b083e148c29d843f08ae217c74081751bad24e621f902e9267115c74381751bb912f625e89330b3a25342e785c30dbe106420f9013083a138420d9007131e13d44bb84e10836107420f9641131524ce25e926309c2173c2e186df0832106c20e841f2cee253480e9007202615b44ba84b1066e030c8e344bda4c613842e785c30dbe265420c841b083a107c4b2896312d224cc3628939132216448078fff09ea12f44c6964112f524ce20c841f203a404c2b689330b2a26424b4c5cf0b861b7c46c8995083225c44b486c50b1e40724b1c5cf0b861b7c46c89950832106c20e841f24264a7c4b889630d8a401a4b2c8d9083a107c4b285a2a4c7173c2e186df083a25347a9471b8dde0d3c38d52178b9e008418092eea3a30a9c92f48d991b226548e8895d1a26254a8e8c41b083e4c348d9c569126123664cb8e9b11b125fe2c885cf0b861b944bf41938832107432f8192a32b1f042ad48d991b219543ef841b083e24c49979566a30f1f04ab3893091b3264c4c787470b4e1d6c4ca898511b2411636589529cef13d4a4c4dcf844a078a4bfc95f0832106c20f9505208a39dc0ba8de51b9e1174222897ea2eb25dc2718992a247089c05b9598a157110c71b5037883a107c46b93450e7e259a46cd02d12de257c4ad860511b140b620d841f0dda1bbc81643358836107419a48598d522162815c22503c63f861058184933314bc79849798faa474a4b7c3e707da05244a2496d92ee10ac90b4967931e2596909896a92c31f6c346495fa4c626124adc6630cca25dc260894492b34e2caf249578e7e1f543b5494b8836107c8294949813a49e24a3c6fb0679215e1918ca910ae20dc2e4485982360ddc17988592245250e0cc8390927f3f842218fee927716a42d385029263106420d955a90cf34b44b9481f8b264e0a203c7e5080d1fee1b283008cd30f4c5ee45c98be654ca207c7b90f210cde275841b083a59e219ac4ed141505260a48973148e170c00a824301ba47cc884920b0f660afc8e8414992e6052419a893712a60cdc523923b07a6441c98d87e5081e442449f440f932a344c884893a866f09ccb424335829225cc19a833706c2257219bd143148d0cd62e1801512624aa4121432b86060bb20c8c229262505264b98335066e250c91d892d09820524067897b12c634b40c8894b1a2625e20a4c943247624b42c681490323087c2e780211a5a0c0c0c882ed12be25844a389590fa21d041d7903912b50bb6116836102a6533c19f41918042107420f818d0322063c4b489590b160d840a992d882931304176923b0036172420e841f06420fac0a4818d0322063c4b4897112c6162c696873b0f5e1eec4a4896f23e646541e087d10dde4514137891305c2235c1608663234225b2176c5ab12ed052691d821f103e243469682ed0292052c207832b206e5a12195cd2d075e26541958952881f106c20f8971129225bc4b3834b0dde51ac2ae855485db0fac3fd81ff1042219c43c82ed12e225241e0910d12c90bb6176895713320d2ca3c42ed923e0fac26082cf081e1d041d79187246e4c8417582ed12962bc43e886ef205642ac46e8669108d207e1f5821f103e05240a596850836107c8f98ebb131540de20d841f131a47cc75dc7b10ab5250e75d85cf0b8617342e489429d773aec90a892d013a06a400f8015018a170c2e686611326383431c8996866f25cc19a9037125a06a419b84c10fc246542c6839b0796087c2e785c30b9a17244a1897712d6264c04e80cf09ce063c8d945058fc2453a19bc01f0b9a0cdca108dff040a0f2c15491be866f1f842e78021003e173419b92a90602535c15491a1237e1e3493643378fc2007c2e6841d083e0cdc20583cb0ef20aa4b3e8505237d0cde33983f5040a0824b3f90a90f9a0cdc8ba5037ab8225ca816c95d261a262a523c0150b8609124c4c63926710cd619a892c92ff106420d841f206e400428e902c866b25cc19a92748eb726543eb8992866b25fc95f96770452173c00d801f0b9a172488394a50ce61f9c523840d05521d6c4c48335213a09bc106821b2cf5529695f85c30b9a441c33084c108321074a52497fa57e08a488393132bce25342e785c3220e08a498986df2cee0dac20281db0832107420f95a11ea63dd47b4856d12fd579e88385c30b9a106420e84b7242a198295fc3d32212030c98d87b304520f4c202801b0b9241a4172836104dd49d64b995e7003e005406292bf098224dc04c8419083a49d4b4489970cbe529627884aea4eb1304b43923b294a49d295fd683057e4afab44c7e70cb2468293ac21f24ea461c4b55275843e209c406927512ed5a1e20c841d09c212bc32c899309ce25daaf3d5e72d094afe20e841f257e160c10687bb21395a162e1801504855a0e20e841f257e160c10096818f5e102ab3fc01f0b9a1eec3a782a9213959f6010801b003e17342e489890552069c13791bf040a086c109840d2cf70cdc16e55e78832107425b95e7242a170c2e6967aabcf59f4af38659132559f626086810832107427884b0acf719843f091f2a9af1f841e594d722ad529649b8593131d414e0aa8554a07304d4366882aa0570ebc99c4e9b883a107c3a694a49d071674b3b44c18cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x405e18b901689ff046429284fe82b341e40ac8554a31b437490951878e9a52128bacc0f030542fe2ef93589bab16740cd90be80bf017c6ea515f86aa088c20c5151813a4802882cd1903c943f67db81e4a18f025431882a6a17f089c8cf50a1844a079a83ec22522e6078a83dc0e7004525763a0895c89b751a426d9062a0f3154c96386fd060141163428f1ca06f457c8319490a05f1f043d98732a05b4704aa650278572423a812c5f5295533d641a90250fd60b3c67a41a383460cda80ec3bf2289005600a94bca01f00549e5500d802a59c2803c01525810a6e00a829a81f3005407c4fc5802a599a5c7c015171d010e00a8042974300545d04fc3802a57a27dbc01524d13b9600a96129d370054b0a4e87802a57b2741c01524313a0600a9624816700540594e77802a558273ac0152b0d39c600a95289cb70054a9c4e1b802a42fa69fc0151a7d377600a92669baf00549914dc3802a4a8269ac015264934c600a93369a4f0054915467b802a19ea68cc015251d338e00a9190992b00548c64b41802a2d02493c015124d31de00a90fc83db00540f64749802a1d22636c01520f5303e00a907897cb005483e4023802a008a2e8c0150ba1212e42590e4970b1bac419485d822e1a9442e496592ca12ca523c7bb0d3924f63ea893c92730eec49c4937875a24da4b0c66512c1282e1119604932f033c8f2499581ca530a4b5d46f12d515e635b857893271d34a5649918bba42824c7c361245126360a891509317088caa44989833e464a4c2c03f181d25fe01f8c6c92f700fc6714977807e34d24bac03f17c925ce01f8d1892e300fc698496f802a40324b6c3452b6125ae31590c692d31bfca8542bf857e522a4b3c6af27ad24ae37f892a92cb12e42ce84848c77176c31d496381be426a48fc91f111649024afc02f26d1101e1b6840692bb063c81c495b845249924a9c34507f12536303868c92970554b034945ac2e0f6a4a0c0cf23a50cd611187db066924f61d195e48347068c48b49398b26255a49bc7d3131102a600a822b126e01b493380a9250924de00a810d233a036c054493383320f740f549318a8e4a5a40dc0310bba206a496c395072218bc60649058e461ca43e648fb8d221a4cb0d48f3ab4a24a246cc5370a4a3f0a461c673192922ae3e087b30e61219e37b85fe90bf00e403b475b8faa4fd41fd471789d6107a343c2791c4d19ae2f988c28b9f16442ca8b788b872e1473a441f8ce2050220ec221043e26f220dc41b076a0ecc50a441b95ce0eec4f744198fb6472a204c4091b7211447ed4409888a110c6e14335a20a552200ac9531262261419a80150b9e170c20c841b083a107c3438135126e4ab44c5866b02fe55f437391e7131e13d47db84091f551a1e19a8419083619ac0bf81751cb639642218e628cd7106420d95688a8708b498944c18fc64682204c4431f890cde3798e76866b0cdc00a84090832106c4c9895b066a24b427495472ad213c403284c1128a064c12391dd12ba0d1c4a94335802a0cdc4c9895b08121f6c4c2841f255a262c19a85430d1a19ac4c784f51ec919ae47d888b066e264c204841d083e484c4b591a51d0624da2a1c3371326106420d86092ad201d449e43378832106caa384e1002a1f8c523841f255a10242778659066e25dc49680cf044619ac8d085428cd7106420d931501ed173625181e28a87201c455898b12da251221fc4df09e110264338014866b106c20e84e109c6282c4bb4193911a487c48541498f761e4a07ac45d1dc9008637d8340803f0f24693401b845a0d843f083cb0811005600a83350292265400d86350caa1d6c4c9917512b6181400f868680370cd44ca801b0eb6264c8ba895b0c0a1a3400fc995205a26144af88f31212411438b401b8836107c27791872cb2052200ac41b083e008400a89310ad24c340a488d90b42064c90b8940802b005415681a90292236420c841d0b4212bc00d80f507a225aa00dc149003e173421f4015855a052446c801b0832005420d866b0a8616842528dc700ee25ac0a485c30e9e0f4492f92ef242e4bd4a2e92ed0f621e4a335c6550291150e0a4801f0b9a106420e85a1096210fe27884c123a210fa010c937236605242e785c3003e173420d841d083e4c340aa855b0f621f043dc854310be19ac25084f10982137c21f820d00420a9c1e789048043173c0108bac8cd7217c2a1894b029226542e7801f0832005420d841d083e59049a9866b018a12cc9d3878d1b8e409c0bf81751f6a39c470d8711036231da335c1490cbe106c20f81550ab61ee43d881490b9e170c33589058dca1e4242fc41b083e05542ad87c10f624fe40a4466b829223641e7896a8a87052474d898f12fe261221fc8d912d505264cb898511b2107420f81490b1e259a0a4c543130a265436287d1087e16ac46c895f083a107c4b5896f205a484c4c7873f0ed624644898909206e531c335894502920d544a9454392620e6c2a18973076a254a2a1c41f132a40b44b787d1087e16ac4c2895f08360fdc1168149128a19ac81b8905298e0d1420487b12acd12f6377834b298d10fe21f88d9132a107420f897712d625bc8168997066e484c3e88993131e256c30285a70e7e42620fac4f50a8607d48d7443f930a173c2e186df097a253449c843f0a4a257c20c841b083e) (ReplayFast.packedGroup 6 0x2afc01b9355048a07c465a82ad057232f4292942918752afe12388b9173a117465a828b223524360688311121a277e9a78c92921b034409880d718fe085c104890d0622324a486d3950305237e007826c9173034418b88b92b7e324a45cc0d1062e324c06883090626179c12383451172314c463c0d718fe179c3e1821706821f1c3de82110d62586418082ff0f16004c1cb824504860a7c807828b283a219a45cc0d718fe444437286b1192d222e01a81468e370c5c57846d7822e2f7a333c667006200ac5cb4667980a00a45d245a5982216bc2d88ced19ba11949f18ba48ae350dc0f2440b88160dca1fec5b107f91406b1480090a0115be67094111885146636b85b92125145e18888c689c704442d88518885722e410d82090b6210ac24f81110a3110ae10d82090b6204241fec4f10a310db6302860913bd0c762eb80310849042e82d90ba81af16343de82170f860db408595bf048e10ac271872d0bce4bb41a180d706e6442c11f40d7821656fc12387c3042e138c215872d0bce4bb41a1856f063a2b8c28b83450aba1afc06b836b16661f6438d890d11160ff450944e38a7e042cadf82470f86085c1a0856f190e315c13b84e308560c741b6858d0f7a16bc8b880730ad21b7457183471666442c122456f863a2c0a215c56f0a2e0c742158c788adf042c3da87c30e6e4d3c08595bf190e15bc13c8b9a8adf1ed43e1873706e2138a28cd35318dd145e18e8b6489f30d649d444e3863a2972258ccaf169d0c7608584b10bca0c742908d0e896315bc18ec10b27de0c7467485370a52305469d817517621174643431d82164fbc2f2831d26ae305218ec10b27de345c650410b86da16343de87b50b5e16b42d8878f02165804248801d0a1e12c418e8d470a3a33f218ec51f063912c606b87b50f7a16341b6878f0caa197c08585b10932122c509821b04122d3c54d84e3195e12c2271c21b04122f9c04e84b1821e270a1b6c0d706da12c45b3436d8b5a173c1b6858f143d0db62d685cf1431042e06b85ad02160db427184f90b9e19545ba44f98b5a2862271c58f0b22287c32a8a1a86db042c1b685ad0b6213e42c884e316a513e6085836d01ae138c2d88a1086db14641b693f10a2e14e427c4517984634dc29b85168a33147c28e8d370a2f127467e436d9a8e34bc29a849d19d1042e06b810b142612c45b3865516c616b45ae85710a2e16c45a784b116ce19545b186630f7a1ed42c68793073618d48fc8b3307960db41f48b2486db14642d88b4f0cc618d43da85a50f8649843eb8b650e660db49f445198b5e2d6c3da87c30dda1bcc5b293c31605145e2d884e3169d042e258810b16cd12c606b8a130b5a1462085c0d726da2f8c2c6821b0412197c32d8a13153602744e185170962042c03890808a2f035c50984a517c606cc00540d78a2e319c2c68211041214fc0f280bf01ae0ab4333861f8b7e09122a0c5c10489145e28b846b0b1a0844104853f03ca237c3de87b50b5a2d742b685410c3e351ca038ba90f1e1d845b3461f8b5e16b496f850c8a2f163410882090a7e079446f94250a2d15062c68211041214fc0f2942511bd145e29f84f90a72148429b8d470c3e33f227ccc230a3e14d460a861f180910ae2d783d78ac62d6a18ec53519d1035e215831d01ae163c46f839b0b1a1f1c3de87b5041208442d881e5013202e406189a715322aac8e083d715263f4c55386550f1e4fbc60a853719d2127c97c442b91be4fc421583d9238231ca215d3f1063a035c2c791af18e5035e18e88df0b1a085c2d7820904221f0c2d685b116a62db455280c325aa0f4c1ec81e516562bb459f8b7927e21d043ea86cd08560d141a383531616299c19f834128ba50dc1238abf1a8e13e406b854126f510ae2d68aed16f21b349f8813108562f1428b800b17d52f160988bc500162f4a5e2c5ad15da2cac1b4817725922c2c1758ca4885716bc2d690610dc632fc0bb8d50863b16b45ae88df063a2a6c1ec8b66863b237c1cd858d0b5e08241088a9b16b6030c96a83d303ca2c945718b330262330c9108b03063a091c098842b00162f12215c5af16b616c42158b4e863b085c3e1834305d2438c43b8861063a47745b24cc38b622d3c10b87c3068a0d1c1a98b0314ba0cfc1a0945d05d2091c55c90e3254a46ea46fc8df0422163410481e9018616b466691c11a36332424f848d198646cc66351c18b5e16b45518aa509ea2a6a68dcd1b199a46bc1df91c10b1e2b8a8e0c5ad15d9333646f8d1b0b1a082410881e727e207a40618ccd1a5e472c24f848d094a33a45d4876716ce14d49268d4691bf346c2c682090422079c9f881e901864cac46f8ccd2396470454d91c716cd472e2d68aa516f20efc57651c18b62163c5a8cb5909ca274246fc5af0b5a16c48e08b5311be2d428e0cd1b0422163499591c109ca270a8e3c3bf15c547068d785ad0b62163c9d251af8b5e16b45b98b7909ea2d9a68dc2110b1a08240f487bd0f6a1e542558499094a079c9f885ad235e346c6728d2f236715b428e8b5ca35f08442c6932b0f7a1ed43ca86550b624d4a613c01700ed012e024804b184d07d648e887f123222fc0fa519f8de652628ced6032b69464e32386510ba14646325865b1d3532be2738b6291fb1a942ec87630c2e1b5c47e9095022632ba83cc5e92491)) (q (ReplayFast.packedGroup 6 0x1cbc2714e7d8a9a138a739c207043204426c4c111043255aa6a8c08d01d51c4e6a88d891fee1c4c7f74d898e221c547f84d878f6e1f2434b4d859b0a3f6c2268fd09b0b110422c8fe481eb36146c480f51b0d362622184451b1138762a384369b773a6c3994ce982ca05c410e4409881233a47e84d519f4a3e8c3878f9e936b26d41d689be9a8f126c34c4d3ba8aa514a69bc087018934ce817933a9a5f178c2164d1b8b7a09ba34fc247184a1a7c19c86210ba134661238c25043a31b43e64d178fba1e42687c0191f85341e106820503cd340e3dc87af0e6533f60eb81cb043933ce28385a299db015c831962e99d33f9422e8dba9963089443848fb8c9e1f7c47d876f1961339617d85d099c3050c0f34cdd9d36169266ccc0f172133363bd883899931f843714cc790721742661c54f086d32fe0bc8167043932f62758434996f16bc1384cb58cde3b92658c5af0ba132be9ed87350bbe3a6a656c17b02d20872652cfb7043932860908022993b13bca5394e0992f1d843b38f28992744d49cf4c8d8332079240ccc0f1031321e1a58af8950b2a1453a8a7918ff0d3c5784c7398e6269a63cc0430b0d31de1038219021d27d60da876713e931ce2728a9898df1be4a5f45638ac62bc2633c413082e3cfa630c093011e1ed262dc69f0601235631684849147185c8414401ab5210022ddcfc50b1114062ec8615082a15b435188d50b76228c45a85008ac7158c5744c578086120404b4c538342008a625c10f283604bc69a4c43ab3a566a61dc1a1187306740114c29933e139452c4c23aa8e569cab64c158cca553207dc22500da375c10e80d901f6349c0f24c11840a4872606c3f302a60872602c0e301b213c25fec22b01ba08725f5c38121ad2f9e271800b288d2f8e2ca844880bb017402c821c97bf0aeca014bdb8d4613fa5e9cb3d292214425e6d4492cc651a25e2c7bd038608725dfcbbf178a3a5429a8e72978b147428f8e7c977f3a4474e4bb3a8d24e3c1b390c29763024410e4bab8df64f0a331c0cf0cc646da114c22903320f240f14ba986e2061a02fcf771e7211742218da12b4e3d1a005c00b00bd2e960059024973b002c88248fb801623ea482c00b1209261e00589869737002ca574621801618825cbc00b2c212e46005966a9717002c7fe4b8980164f325c1c00b19e50c160058304969b002c5c44b3580162e2a55fc00b1765277e005954e9223002c958490d80163a1a463c00b2a0522e6005961e9073002cb0d47f7801657fa3e6c00b1dbd1f1e00591c28f87002cb1147bd80164f4a3dac00b21791ce600587388d3f002c92b469b80164bea333c00b260917ae00593088b93002c68c40538016014a16ec00b05b916c600589108b5f002c8b045ad801645a22d2c00b18ed15be00590a48a7f002c34f411d80160472271c00b0f990876005821c88931f44a5843fd844a4d9c0c242118016017c21c40038012000c05040d780161dbc3bd864b22c21742068c5c70d660d0c14391ec80971a14865400b8a7e035c2d885af07fa4f8c005804b0f6a1f0c5fe8c870062110c8be817f0e664fbc683852502322e4406840d798f2321c22c800b81ae31fc63084a718c2199c3e387b50d36035c63f8c61001612a43338b82801731840058667042234ca005c00b07fa1ed42d787c30ad205fc3994211990e318433383fd283a1134681400b8b4a002c5ed83fd190e507466e84e308923392005c00b0b4a33b41088c86801716942b7800b005a16b22b7c08100fe15ba2d6d3ef0b4a33a408c83fd283a3374adf804f02fe32d464382770462091c20b87f71072172419185e7193a1ac446386e48b4b4d541fe44e381ae128c63f42f38d520bca215c6a5064650f484f93b287fb0ff45d58c8687fb10ac630421b857649cc606421785764452104c6a315d5012e10d88b9009614fc5fe85a5121a16bc2d68c9318f2314c29990f518e6105c351820917360a249b9911b27d2321c1fe8c8c8413086c29f8217041201940c1421b809622e410d82c7290e2e6c643845d0436012c163908f18c10ff61fe85eb15d630e21fec88f063a318210dc7c70f7a1ed434a88b9043608241fe948709c50ff63de804b058a1f1c3da86950436082408783fc8f7b277c45c87c70f6a1a5c0bf87bc93bf035c2508c7e8f7b035c63f821b041216c4a2c84f08ccf035c24d8c7e8b4b012c06b8c7f169a22e49ca8abe842311642d2404b921a2e5c02593ef27fe32b2025c90d18a62e5c45c89df0f7a08440258397172e035c63f8667211e12a425382cc8ccf321c3338bbf08ba33f2333c8b90f861ac42f38b348097316c5cb88b90a7e2e7464986b1269e179cadf8667179a22e49a7827300962e6a068c5d72761012eadf8c870bd60344a08804b18ce020420a802d04621ac463981190fde1fac41b87ff25c20c84180801322820ab45c646678462034464394112236090c333801306020c845cd8c73179a319c02593c5082e046470e4b35a8162cd417f801327b2090a5cec03d11721f1c10d82bb048a44542df828305ca4baa5cbc0d10632316a45cc8b918ad2cae00e82a8921b243418680d0921b22e410b820901a204c4188890d196233649a7941f03052afe9a78c4a921b03444868c8711720c4465f8c29117250945e9802d01ae31fc9f78cb70bce1e2c2d685a30352) (q (ReplayFast.packedGroup 6 0x1f6c9e945178a76145aa15c02f285540960209024a8bb0aeca744bfd857a34ba4cac3f517f926260a889948ea31d444c454598702170415c85bf2a1a0aa22d7c2470b5d256610f8958a0730f0481c4949876e2522422c2b31089111e1d38446a86b04acb1553d38c12570a9c4c2252bf13396ab8956289f30674672435189f22bdc1a88b36984f0044613537d8d624f4a59ccb3928b20ed41dd89f099534df49c48ca8a04b329ca1a50138a424094809545995b60f045044b39943e2d1c1d98af2940f2ce41e08a06948f291c5a354538572541aa24c6571b0d2986530959f149d33966728396a87b04a410e43d787ae2d925d6c01d03422eb2a14c7e30e6527de506835113ed507e75382771e49507678884551e05458ea0e916315b60e9c58d5163a2c60ecc569541d9412458c4ff5417948a29b451d8a6b1a262932a08c2fd267a0bfa933cb67164a0e8c599518b8fa21b1c38c504b947629b41e089da99cb0a7c6728394a01b2f942ab4fff85764494b0c4c9da0963ffc8c58bbe89df13bc64e4a49aa7e292264ed20d193a01d4277869924ce043265ac6f9293528be1da8a2e91f732d46c388fb2809361e3ef8d87201932d63ef869d196a1a62806d331201a34cc2d8900e91f7091c61287df0c9e191447d8dbaa80f2d042714107820e03fc10e5405a4fa0a2a7fdcffb09c54ffe3f1900c93d3091c6128055251601724f1c9e913c62a5a9fad51905f94fc618c8f3aa7df1f7c3ca53d7892e161a9e9c6af025d4ec69d88a92a79b19ccacb4a9586ae4f0c54a53cb80ba09b2543c3af150d4f0e1a9835915e12f461d08bd0a7671eec3ca53b1a93e2aaa4f4c3b5076627a27eac53b0a4e3f529d4c7d907f54e9e2f58512a71b06746ee538b981a51ec59e537b860225164a283e4a6b330340498ddca6470fc49915339a8d256f28d1cfb723454cde993851123a14cbe123826b0b5f30942d74fdba72e3f6a995ca83154622b454c531d8d8e1cfc3ad50ad974a45a27edd469263a10d234ac695215a3fe275bc58f154936e67ed8db904f23ada992cec908ba3602991cc3b19594c560f481eb006a3eda1d5c3ab13d9312ea6c8c4a9b2711946c953098602504a982c73302fe351297dd0c30ba20bdc1ee50c188a6430297cc7010bfd429e28590a6958b0fc410e4a4194822b1297ad00f0f214b862b39466a5b300ec3de4db39b664b6423184571f61460ea229182a5b336c422a8db6a5434d5439951a398760f8246fc23f047a16f446f50178b7a468a7fac09300861212507c029202d28166078023023a0612152c62f054919ae9508a0513fa0eb450744138102104c3354fdd8fc61cc43e28fdc9987002c661821c9fbb1f8c398964325b137167ee8dc508ba3fd296fcd6701ea0accaae52d98f721fda562d58d15e20d6456252c188ba368295fcf251b1e117478b52b19e4a363c13c8ea6a54b3b1478982b11e0144fe6fe8f13056a3c0282ed05d2aae44fa502c39f07722812950c3b707860eac590529f98ba2e6422e8c82a51f382c1578ed49c07382c70084431c054a1670582b51eed42ae1d883bd077e283a7b6cf6d08aa3cca71cce45215638e293cc2f507b949d67648e0105663ce2936c5d70ba63ce2934cec51e260acc6fe52678bc6444a932c45f1e6d498e312909aa4c31bfc19f5257845a5082915c6ff240d0246048946ca45349240c3410b8a76042a90fc59d296539d605a80ab1ce91d5e1cc87530ead4876b0583e4a433525486151e58f72479274ace9517053ea67d48711201547063ef91c109c546c627590d304893ef63ef93f89cbb39747de8fc11f5242ec5edd1b117b5485e3108660a403463c39986fb04e10e263178388a3cb18cc37f51d18eb2520a8e5c7df0d2d471e32d864b0dfd470e41c92e29c23074470851c1974a10ec37e8c94a377430c94b438987120a928d9c17d02ee079262dc47d2135291e56d86c716890cce1998c5a840f081c10c81088c3f1ebc52342a385460a94008861ea35f16f43e64e11a4920714708517d89ba4d4a8b8d24d030d2eae3f28baaa2d3002c21d5161803a03aa89ac05d04d1442e2de924898433084122800f0026505c21c4c218b7a170461084388673089c0f2433386720ccc14551058f720e141a150f58b5e1f32737c7791cdd432e9c682052195041608280fd0439432ea5485c50f9942f637f84e2a14b1ee41c2833e9c2f01641374d0f802e343a708c5bd0421359e7088d6708ba385a84fc00b086d420e3ee87c29a3708f411f800f1a3541862a39466a0b705440314e13843e267a708ce111c2611446b24159a1ba0562812c537177d3ffe5df853b20953ff6102820d2809343e0078d0e9ff740a438085d0990f321c5a24ff7912a0c727f2c5cb0551271e22e84511ff6400c28f8ffe936f163c59f49b1938e26b44e289b11a2626da7e8d00f205d3f0e8ff83990eaf1d5c2e84fa3a3fe0e643ac850c9cf708b43de4d7b9d3e39ec22e8d7a9c2b38543888e129f3f17ac8a94e6f8f0a138a6bccd790a6e14e47d94d799f5e14ec7e54d758a6a39826b9cba508711c0e3818e791af2111474247038e0611742218d748e0735cc2288e6e8dff1c0c37f85d08b13010c2c44f478c5a138a79fd02922b51cae392872b09c53b7e24e810c9d3b0fd41548be51d2b0e1c10e4e918eee1e0c2714e878e4e) (ReplayFast.packedGroup 6 0x335432c835905162eec2b387e307e239b43dd86710fee55a2736d33b06b1335666a828b1cd9400e18b8b2a9d2756b48c48e930a4639e2736c3590fc64cc4940873299ab0a2c8f44b2ba90240ec801845120410e36509809d13850c16317838d16560c121acc3590516495c9d84b0594e23354578435986b20a2ca224a6194c239b41aa834716092d2e862840886b3061c1ac9371044a45cc60888710ad12bfe57f8b4a94c339b457b834b166d1b4e369908686a30d44530435986b21954aff553fa66224a21acc28b24ae0d649d8c6592bf127ee2ca89da86b355b414592572c02562caff86510c8e1284acf958d05160d64a9f83e50b8527de4948a4086b327dc1ac834d13f50ede9d883b7168e0f0c50443b787720edc50f5601abfe1294ab655ff8516495cafcd33112522904ac54edd8c2e185476e55ed810a33a2af4c307062a3bfaaf3cc8715e22b6c1a78ac89f1715a47864e6d95e22b641a78ac69c9b39b418b830b1c9939b673683091f15570e26582109e873cd46ce84451e8556fe8b99371182232c42b481869ae300c40158d70ab7b045c08555b183622792ad4c00b043a08440718022ab4f002c10e808d0045321e643834706aa2c3aad1cc0f00c5567e37f8928a8eb51d42d95461981e45725d8c08d1761417e82f8b2780265182503c4b9140e12ca55dc0bf015e303a507c7110baa283a147cabb051e2c9aacec5350ec218eaa94d5290e65553e37b954e8e7328bc39c5521a2a6336a9cdc7731209493e41c9618945f19b43378fd093af275c5128a2f145117362e681e6a18b03d4158955c9af33ca479387611e4505760ae8d789f93382c22e8d608c7718ec47b4e599c8e38bc1598df29af3039ca904d759af239646ba8e649f5b4aeca074f7f86223dfa79fc02f277936d60178ccd8c2e4ef264acccd0ede2e9464a49d79b6a295c1d88a3e93a7274c14789d69c971d3c1ed49bba49e07aa4dac9b5077226ea4dfc30f0632392a4ddc9bf073e26ea6dac3bf077228da621d39b1e7d18ee862863a97772eec99886991b6a3eb494b8dcc9777495c8d681871b624cc49ed86991b6a55ac5dd867323fa3eb4a7d9025240e310a7d6d65d258936d699893db24ae24a45208db11f9236d422e8fac9b6f242c13a80f69b6336dc7d884651b6136de22c845b1b6d22e645c850cab370a7c2e8558789d61372aabc673200d2eee5208bbb0ac653ec1ab83531689281e23c85a29407280c503553f8082568a8b8c0192a7d293e8319556948745c439a4a399486293c1a38a38a86710ecaf89432aafb29942af8a5caae353ec5208f0ca35b08148d6556ba88a061a54ad3c3152a29e2ab1c30b15e155865d683e286831bfc1a05557a92210d49cb85f90681553633e954caa9f1be421d554d81d20b9aaa2d35709651c1e2718ba50e0d54fe00b81a700b943c637f833c8db3179c87846d38bae176c7e645b58db216d436946c38d8620caa9cc2e9218554a637b95288c7f4a5c85b8afd0aa615542fd863eaa6718e434455298dea464aa8cd0130605543670d84d6963f284c59983a11649283656983a315e5281e5068b1f075e2d2a20dc41b140e2b62133c6fb0cf6099a2bec4b9096615f446a49dd8b962772987d30f14d5542e58d83a9168d139e5be89d109ce2d621c1caf9167e2cec0d18b1a84cf099c2d2433186620e0c10e4a0d94062832a82c77b0ede42f234ac695096551b6105946c83b307640e6821caa07010c2c54fc3833a3f0aa77c6851c8d1cc63e287b70e6152160ea81c9043950f63878af0a3cb1f048f25013824a50f264ec66f0bfd1cde3e287b70e6d2efe64e8bbf0a72404a7dcc7c50f6e1cca529d48514a511062208fb8a9d30f4c0f554e18bbe18843b7866084cf099c43354d78ee21d3446a84b6a8af38dc28e8e3e85c70b8ca2b54cf9c8a3de41888efaa8f751ec181838b0599531e83786b1158b04a40928ac505fd28f6578860b147918a63148484a98738cc78a83111dd152fea158ec49edb1f74399445388a63db2a5ed1cf0bce1cd27a3d4e3107118a63148f4692b70f4c4ad54b186323de2a4ac5bf239d15de2bb95a09ff323547fc87c28c5b18a43168e868aef15dc88f5265a92a00c40178df29927185c6494227844e5822229c45324ca3cba229c4531f7711647ad4fa78dba16921b1c7e50df60d8a220cfa71f6211047dd4fa7889a11647d354858c1652145a44a53a90a294a917c7a3245d52b63ee8dbaa17b0fcc85e481ba95a3cdc7bc8e4510363beaa57cbf918a22e7e29d8b9ea95b09dc7518ea91c4a206c75a54ab9c1639147bc8efb1e6e06c43b18516a94f38f429c8f5ea94b015ca23549f8f721ebc39850518f821eec35e8e1aa0633ca471a853b1e2d4056106909c94433c54719853b1e0527762e0866092db414480a844320610db61b68a210c162772387c96d2a8a3c443878f14a933386c26e54959c0200b471b548ba5ca370aa42c6090c0a2952a41d10f0b5d0b8e9a48055268e0374171496389da258aa3cc6ff1d0551be9b480a501023b2a1b1c3632a3d51b610181e281af196c06b404b8ba6012a215c317085545461db9150941f149c50750ab82a653ba47ec30f11f925761d4895c83eb163c0fa490d844a24324f1d0ab13c5432e16b90ca982b13a460a40d18d76034240dc53b10350a6e2df829aa7a7)))) (q (q (ReplayFast.packedGroup 6 0x29b2a6ec49d283f196416153b98b5e09c227cc01d09f20aaa2ffc7b10bfd30e61c893b918714f063878e5715e13d367a68f58a5fb1a7c91552f984c21a7a7b1cf630a463dd280dc2d71aa14046808901aa1972b8c579858f15d93ffe7db812e9f473ffca0148fba89223ea590c5111f4523f615888fc951f2c8454750a7815e4bf20cfc19f214d089e33c92f8816f02dc113462b841a432a16dc62b05b533d61188cf486671ec41994e9d9d3a0a9a816c4e920593ffe1628ffea6b308ac9ac45018a3e14025e2c03b178946768ce956890bb0c4442e5305a83e3c0297ac7dd25e94c063ee93049cf70fbc73d4fa382563e8a8c4d189142512c625889c28b6b238c2da52e5a3b21d34959897c9c4f336c74982771c4d2a2e0a494cc93fb574c4ee8014877b0ef454583a513f92c861d883a5077e2c8291ac62729ba48d2182c30509c5402618082ff0252452a1d5ca8b159e0eac53c42db85b652a27d4c3652bb9167e2cf85129d070964a484265a5ca09943e08e82958b1ec45624e57a7824c026f2cfa92011372e6e58de49c9b393472b550b860213e417f54a7963a1c4c578548f80821ef29e3cf011e2a0c3c77453c1a78239241898f28a7830c5418b8e34a6033c0478a83191c654a2680982fc812f065c04b438387062cca7a7d09b09b219e421d490f9da6243c7a7523b894e0b0a8ffc2791c49217e02a885ea0d32bf43cc950a9faf4ddc1614f97a94e3d627a6cd9d01de3822735cf631c86149c7ba40639cd641a40314dc384b6370a42cceff1ed23b6442c8f529da33b447908f4d1dee21647b04d859f2e0dca398c3f30e620dca49fcd85127e3f5a8c6c0132782171c9e351719e76427e7a484431ef1412e3028e9293574c044d5503ba0f613727e4caef09d226ba7ddc02320f6316a161c2c308a7178ca1842cb88a60b2a4ccc51b13313e1e3d8903b25111bfe62e8c7508b2320a36fc5f527090b2e7ab8fbb1e5d0b0e37f95692ab21b7c396929f04560dbc0b581770ace197c5af820d28aa543c16182cb095a3e1a5afd293213d28767e48e008dbf55640bb816b0dfe55b4252822b2ada5564ab4820728aa042400592930cbe1974250848b29fa10dc7f483390b8e151c36f8a1d223e16145098e7f262218145af440388061fa27f8ce8d271d3f6e8b8826c9b4f110c6d346ff858e1bfa7ced2591fb52dc65b8952908aa115c6f84f87ab5a4afa746d1bd1d193b96af880e501d210da5a6c92723fe0b7a37fd56d09421bfc43a81772ab126a612d890c8dff55b415e84a10cbe1bfc1b893f3257e55643968d2d2b591bfe252865f057a5624326865d09423e1c7ce93f30dfe0d848cc92bf0b8626a41b68d9f00d6412a37fc4f11f0e1fa4aac956906e619fc2658ee50dfe2d345c44f9d86d63e727f4d5cd1ee13e7615e865f2b1219342508f870fd25564ab4867f23864afc0bb95ac9f0f46f42788dc71d1b3a3483185bd291d3e168c682fe9d330234734c05b01d526e6ad180229353267c4e789af137248ec4d44e539ca63fc474c830d1f390b7e4b782de9ca339447348fe906223e125ddcbbb074e54ba50ecb65143a16545bf4ee59d1a51a2735cee52711394e729831906223e1a729ce53061e39aa4dcc9d11366344c4dc49a9935226cc4e689cf0492181c7595161a1aa1ef48b08146abf33cc479d851f1e695756ae485212ba945d605680bd044a349c8ba55d78ef63d1c3724f978dfe2132746d1bd20c6249caeb82de9ca33a3472883191f2d3a36186830f1d1956b620d8b1d0d6e2efaac6c27106ce09b2ac4d58918b14ec6106820503c5288e170892705be1f043dd896f0242288a3e2d12d0f8a4ec2904cd35241156261f783f1163954a66e984632041542ea3482692b2e016426f530189ce1b1c980507b81c641ea805c6210cfe138a6f0ce1b25f12dc6821900b08ba37820a4c7b3029117fe3d985fe909b21341b943d787ae15942af8b70a5f310c497c4bb998ba31d422d845917714fd64c3941109aa4fd2a76c1d30305538e3a882fc83a7074c0e3821ca90749646c390b6a9034b2437486b926050e3e10e838f2a3141662a388b8a09b1d34b37504997ca069c011855b00b608727f9d48304d93f6617e898705fe404c26694e29b8337047ec845d1fe5404682690110a3e408280dd0592036148c8244dcbab12372c28f8dd2941b28341ced50b076a0e7459653bba55a42dc1b953b182aa155c9b8c7b1207528365068ada8d6f4f84a92839307221adca49524f937226cc4e581a31391439630390e4936f26dc5a35189943e163c50c443f891610fa862c74f130d40ee3dc87c11ff53b960f481971a4d39b63748301029e060a6c3d52527c2435a66ad5252776435a64ac50d29c622e25ddca1f075227fa562c7b90f821f147fd4a95958a0c02521cba50ba1193e132864e945b2a54516464f82a624348ae46459a4e45720ebc1d703962e6a1acc3590fc6290c5178bbb0cae3b94327864510ce36ec66a8c9497770d646c38a42969728d44ea83a1146d290e1ac8a43282a19c497095689487290c32c8e6c9487290c5a586710d22308a5a5c3590fc6290c81d952894870d645dd8a431cda40bc5a5925707b92d2e926940320f9290e1ac87e31486159c5dd83e317ba39b43dd87c90ce219cca7687f7169629dc204503ba49e335692693709777) (q (ReplayFast.packedGroup 6 0x100c0768361078e3f648ce85690a8e3a4ca678ae281db0434103822b021203b41b983df0e0a0dd46498a59889644145f34a4586da4ddc0bf8089017643dc07e8177148a1e5c2cd80a72a4a3e0a522d5c10eba4ddc2b4817f045604240bb80ed05720f3c1b9870514b253f422585bd0b8e090c00990aa86db4ddc0bf80890176043427085fb02ee03f42ae84ef0666291452f836d06c244049e787af072a43745df87590b450db61a2836c94bf0d14ae0836d86da18a2522c39b068a03f4044855d09de18a41b090d1078e4f3a4f4c7630e010db61b68a3c8e03185c3684629a71a29ca2fdc20d02fe08ac04480bb021103f607e89e901b6036403a821304560dc40c0804119423a3c9bb80df01ba0864106808909de02ec2fd87291e8e0a2cb0c90f50cbe535a2fdc075011203f44f480db01b2084c1158371030201046508219041a159c5af931301ba4ddc1458d0324021f74a298395163a102207ec9e901be037406d80d9042601d411580fd030215a40208ca120fe430c145827120c617ecab340fd811201d4a8480750ad218a424d80fd0a8e55a207ec075011227a4106821306ca03f42b4862901be126c250823724124cf461e848902ee04bca088f850b460f3c04482ad01da4afc9328a1d223e2b8c6bd93a9265518a64f480df09de15a407e836506d605dc06c821904260834044807501da4ddc11c823724120b0c99e84b7187a291452f87e90e02152428386288e0315a4097956728221ee43e0870106ea310c6494a5fa6ee03b43ae8797057229663818d67005a3d12522c213041a53f42a385c5025e1214993941093d34fdc044d46501111b6671a8f1f0a4a3c5a199cb6914bd044603a80710456044406e8d3508964d1ca8d91a6822301d49a4806d1a7e04441378afd0b8e17ec082855a822301d49a4822b218602ac809935909b504161158d3f274d02ae65590c2811308ac19980890156044473990eb2516536c06c80db020a304401d8ca11d1e460c88991af051502ae0448333045603f44f48a450db23ee40554a4593d20ccc07e822b0516091c61280aa93d30ccc044810586e24452044c089222a0cca055d2d91ce90226044828b048e3094199803d045615a4a698155118e02ac875928b13d232845329112815708ac1998089007a0a2c1238c2529a603f43de40898666444c2de908f045602246c48dc6811315a419991130b8216fc2de828328064db4847803d06d60d9411580fd152a02ac04492eb1d3a4adca738aac81570ccc0b58177094656845b284ed015613842ae84ef253e55a40828439003229645228aad876e4afa52cc34507362d8c52c8b329463447c571433384560ccc556810901be159c06e810d09c23e04a2a855d230634b41b48a3123d249fc11e823f20ba004c2e0937a955b0ccc1b88f810456060408480dd01b603641458aad008216f46508e8f04e10cce73083331f02460a730c333211e08fc2de83450456042406f94fd23392ab61158f81292d0cce115810906660374a5485c5211e08ac08480df29fa55a253dcf4718790cce115810901ba036c06c8f8128aa081c2b4833303020104924828b194229962de90c30f99279ea518aad14fd0cce11585690212037c06e80db1f025154103810d09de0d140bb836506d64ddc53285e32bae1284122801314f62a2c4f390dd18420cccab349e7a8aa3984103822b02120374aeb89e694f70f944a287830eee192c86e960094cb4ddc115810901be51540768faf14ca46744f3929d29f929961ba8a650721279e277919d0a8e4afc53d89e7209628027d7d37728aa03b41ed894506ea29966108c928a830bf417f80130a8129163cb918128bd068e53289db148a299c5268591034539864a2839098a73ebc46c8e60823b059408e8ce918a62e0aaeec247184a57748b987cc9c971e3c7258796abb752448ee856895030d4c1a48a80a53b16f4aed47598eb24a72b01d60308115816553860515514a7694e9326ac0703d41578d66abaf1b8c27785df21ee575ab00c5691ae62b142ad50098d624022811ca4118a9300660090232042176480f50238ba6175481154e19b1e117479254479c8a11746b64d7b9af60c647bd46d18bb21b4205ac0ab016a303a63fd4472ad12c4e1a3835516252b2e63f8acaa62f4c5c21a5235a92a0aaa216d2350859029e7228f371c163ddc7b280a71e49469e19d833f0bf6469aa55d3eb05994fc61a2919ca79f4e34a0b42e7a52e0b9caa69466a4b7081c92d53a9a252226440293cf014606c471d532ba7e238da92dd45516bd324e6b38703005a324a7a2d55d165617647a24c93a5be03d46b38c932ab93d16aae8d6724b603d2529c7632ab90ef63dc87af29c10eae1de83aa889f367c2278f448eab4c9c8a382a90eaa160a1b6ca5307660db2539ca6b14a229a452cd3a90e3f181438f4a31a65629ca456ca3114ca29144568a58a71b182c3048b7a834306849c64fdf842604bc83d4f839eee52ac7924e679fbe3e0c1888e66abff00f412155f184f23de2ae6c20d237d568e4ee8d5c82b34b1c0ac425984b24aeaac4cdf31c1e0c446fd552f9592483c5744fff80463ffc06255299ea63dd42b68f6894871884521451d8a6a14747b44d77810a03aa343cd770d0e3a4a756c2791d59543e6b082791bed3eae2908faaa5fb4bf4acf49fb93f6) (ReplayFast.packedGroup 6 0x1d406c40df81be01d49a6806d01be01d49bb935b05c6317206fc07101720366103806c814f071429f406d80e202e49bb80a700da08ac08780df01b201d403891cf27d616fc4b2406d814e01b4038822b01fe03ec3da8b35038a4c5207dc0a7020601c424d936701f5040e0538075226e029c1158071020601d42779143020e06140a9934d0e6a55dc14c410780e2029c07f8dd71959040e9bb80a7020604160bf82ca8207029c0b380711bae041a053c0710172043408180a681bb0a0c88a40db8aca2bc2053c071014e050c0a28d35287d029e115959100e234ec0388105014e159c038822b02d65344038822b039a2d7c24d9568814f08acac8822b29a601c40538d3a816f1ecc3dd8790814f02dc06e816b068a01c411584ef287e515406f8339014e37542d0849b0ad2036c114919d0422153408440db868a0dcc1ee919d0e0a296205bc0dd00e213bc05b912307a60f641b987e900e208aca1f945501b6037c6ea85691fe6496438290d7261a0844084d10f17cd03760388d3b021208ac7d4834500e213bca1f945501ba037c19c8569093646742a38c21223e2b8c5b28b630c0a533a084c36b045601c427780b724160f64a2a80db01be1fa419c8dd509364fc4108910f1ae50416608943e820702e403840dda8aa34ec9ca8338816b4ddc1654071a6ee01c2044c20d2a22589a038c07101120b2a038c0b528ca01c40449377177102d6044807118ea08541f983ef045613bc05a807501ba061439b82992352344429784591ab5037605a8075011201c405dc3ef269e1cc205ac0710176081a038c0b501fe01c406e80890456040c0aa8104820702d4aba8102820b1ef40c24103816a519405a80ff0112040c0aa92c520a61bf40824103816a03fc115808901ba01c49bb807509de1ef4a5e91cf269a06142e081531f3e38a408193290531040e05a8075269a022407f822b00e21ef49bb8e2901ba2634502801d030a054c8e785c1060252f408184ef0572396c14c90d128c608bc24487af18f102d606e80890456062405a810883431cd4a4d86e682130374044955481bb4ddc08480dd226e06820d1cba50875068608480dd222a022411580dd02123e04a22818281bb037427780ff0456059c10e81a11a7e05cc0848089239e4d342e081052a3238a40d1836f21a208be19985a31ee2533c86541a381124eec8e785bd270a0224aad411186ea41da084d37700ea03760449558814f1e14201408981ba022405d8c77011202ec06e822b29b2506c053856716be03f69bb954681533c247ad82771d55029e16080890176037411594d928364a4c27780fd011202ec06e822b021e0364086817500e253640538569022252449bb80a90212141c0d18c4b2232389c14c822f078e5042160c08901ba03f405d810d29b208aca0d9293021e03649bb8175021229749a693eb0aee12ca0d1c59b23910426a7b865f0966525424240dd8212037405380fd0582068a171d4af191d0b069a68fb8834708ac06e810901fe05a404481a31a7e01c403680fd2646029c9bb82c1157e3a3c314948a858313b4081807105c6503c55b85ad096d068e08480ff00e201b406e80fd04564c8c1a8822b01ba159c08480ff02d234fc4ef80fd034613b49f181751a5a029c9a39377269a389c1a495b48347042406e80ff00e201b405380fd04564c8c0d182c105c6427455f8e8f0c53502c81742c1821203fc0b48d3f00e201b407e932309da040c06e8d2d014e0224a079377058212842d6c5a3269a0ae41facd031a2d0b0625b865f05822924add8f22834708ac06e8567021203fc0b48d3f00e201b407e932303460d4674791dd23da171ca8c41a38aba068c52e41098456022405d80dd1f02159c52f40dd8112029c05d84ed0ad2055411580dd07e6293c861930d015604b44908ddd29a6010490440dd811203f405380bb09da15a406e862902aa0424036807101fe4ddc1a883ef21a2473c0838d3f27d616fc2d18ff5096d0d4607e8089014e02ec276856901ba18a4084937714e50a6619983511e21042604480fd014e15a406e815504565154084820729a6010489a959520fe43e452085bd28c653f475d40dd82aa08ac1fa959901ba34fc67680ab05c60a646ee85eb0ab61ec43dc87c10b5a4ada314c56902aa029c07e8a6501fe18a41f993391a7e02aa314ca6501fe05d4038806d0ad2055404480a701fa18a455683ef21a234fc2d14aad811203f40538a6500da01c40ba8629093613b4539ca41239e434cada462994e603fc2ae932309c213bc05d941726ee0ab43ae865f096e4e64166839b269a29043148edb1f623f347e787011cc529962b480890176029c115810929a6036406d8a65218601046504a7b82464f72532c0fd0112029c5328a73a1a208bc1e3941694cb02ec115810929a613b49bb8a4121f2557c2de94fc869330b41a9834915ed029e053856702d605fc044822b0176297e92d8a45a6ee55a24cac74f1a2d17ee72291ff1ad90db621b91970869029e053817f01fa022411584ef017643dcacc820714f633249a58c3d0bce4a7400785cb0d6209b46c240eda71a4c3a053c17f011213bc05382c309563b7a053c089017615a49bb836d01da05dc1a280a70a8e4672076ca4506da4ddc0bf8089017604342b4820702d617ec4ca84ef01fa05dc1a2822b0572))) (q (ReplayFast.packedGroup 6 0x4742d0805b03c208949bb819907e2078c99684b312ca16fc316942d1821078e2b395d322d2551a0ebc01f26ee308c6f8405b803e0894073819903c612a42b3805b01ca10dcaa3405b844a039c0cc81e3015e12a4109801f07e201b40eb85bb00b6371a08ec3cd259d039e00f819907e208940b28143028a33a44b7907b045616740ee80e71762047414f82bd26ee2592073c22b03ba159c00f814503320fc4674814312de41ec0738177044a4c0c4a1948123ba0174693808f1a064d9427d84b2823b0594112940f023a2ec497985bf2a8908ae2b3801f028a06641f88ce9028625bc036907b01ce0594112914925aa2e6c496805923ba520437485cb0239039e1e681db03be11b404790c7266e121462085bf26ad007e0cc83f11cca37ac73a83710332089473e8c110b9a0f241e6801f26aa127c24d849d1a0608aa00fce65044a06642e68737079a0f4473e8e7506e23044039907b099a159c1f8801f03ca16745908fdf070a0bd4482911f0785007e11281990b9a0f340368e651cfa39d41b88c1100e641ec26680e701c6084c39b84eb1cc6159c0f084a523b2007c7ff8b218a1a2c842e594a8803f0f341e8856707e214441c28905223e2a6c5b38b630c723c4c00f863921963dec18b8e469cfb1cdc73a83710ace06641f882250cce32b46068abb029e373cb04936707a2167424d83c30a1e447c6a095dd05151cde7328e630ace1cda73ace7523ba159c0cc83f1044a39f467486671576053c6e7960926ce0f442ce849b0a1e0f0c940911e87872a6c1e18b669cfb39940cc84cb01c6039c6938e7d182255a424f849b236539f6036819907e2089401b87c69ceb3994731819907e2089402e906906d23a3c606815305ea41ec0718145017e1914b0491369ccb06641f8822500da13c43f18e6502ea05dc0a1814519d225bc73a8e9d06b20174671901b24be39f274ec49d26ca34ca73ac28b09e21f8c0cc83f100ba406c900925f22565862732c06d09e21f8c0cc83f1044a3994250849b0946168473a8cad17120d6473e84c12bb939f66a0918e9ceb0894b04806d09e21f8c73a8c1106e24684a80823c9ceb0894b04806d09e205fc739d33b285e40ba732c06d09e21f8c0cc822503ca079c0578abb094a2e4473291a10b75399660883712371398e0cc83f1044a01b4243848d091246cc0f2817502860514674896f20f6023c07584f100b20d62730cb11068e2bca6f8c7e30d2e12840a04deb8286051462143c380da270c1e185670aba2d6c5b18b031a5a2ccc3ea83b92bca221445f92110e2e2d3a49bc2e91d1d0f0e2c6806d138601b400f86391426087c1e1809d1be22044116931314b9007e6f582250c7201b46f8836f0fca007c4e184e9164a24dc48d931311ea554452e4df1938618e42748b332b1e088c9174deb87360ee41df8bdd15b1377661d914a9baf4e6c6a04903a4de240a36ac6a30da937563ed83e7069e1bbc99f898a8aa74dc42a94dd3840a084c0c24be98bca2fa22dad0bb062e16d444a4dcb89420b326c9c7090dc9362618b810a9b0b1e24aec4d7b8bbe5714a66872b2bb10cf6ad2833c9ab701b4ae74d5780aa00cc03b4d3f80aa01da69dc6fb1ed928de0368143164d276624f86989087109c2de9542814b01fc421880111ce40cc05283af188d27560498cac88cb0754ae1948487830f046f88dd308b237aa1e0c3c108b6117482b43c1a042119480c43bb93aa0f041dd8a3693ab27541da89d89a6b1ec43f3884c83db138c482928303d926fe4df8f7d1cc934463a5921a99f7030c67693652b8d02de05b91ca94730c8c561440f8f62103a1a4c349147133b61ec86fc99930f6406195c723521bf238cc7d90e31331e37b950a99571b6c5c74c97a53a179c66342e785ce1e62649c54d215931e63cb8795253a179c3a44c779aae02440f24c758f32553433e8e7d252d0436086821c919b2334212495f91d6257a28ed5f90a3a3d8a625cf131bfa52fc7814c43a0f633a2616cd030f1d2f9e527930c96d34b7416d84e296bf1cb49764b35a6d223ac6234af7806a061255fc21f013a46d255bd2bb09e12ab60378d26953f17042de943a953b437499392da8413105c104410f8cce043a54bc247184a3e9a543c4431e9129ce12392ba94cb1c7c4c54a5f911e10922bec57d096643a42714a5985fa0bfc00e8fe494930cf435885d092c355044b0450b8a1631e24fdc7b32765271e4c991d907c526364fd8a5c924313bc4cf48d5802e004403bc06d00ed1e46037911c823b05940a28143044a1e4400b808d121a04723c8c2a9054e25bc5c847379dca1e62398c311289d1bf62d081ea8c53004c00c80768587195c16145bb80a203aa2a4c5490b5b08347ef45779b96271c808454baafe3ce229fd4691f39113e79d8da308ba3de2226c5a10f2d100e3d894a086a34b0479c43398c5e0a9a199ca9d0c0a2a7a171d06d22922e0a160c7dd016e431468b4299895612a43cb42558956560a117c38912d6138a115c1e524390856227844d1b25081e37c8d448313264cae985ba821f54641a1410d8a963e7a084c765192e3dea083cf730ec63dd2081d4471c6d03ee5438a9681bf009c0168d6c81b317642e98f788173514c1f240758bde0952038d18711aa1e3a036c0df00e246a403880df00da0fcc1f78cfb26a2408a038c0710172) (q (ReplayFast.packedGroup 6 0x4f547468f1884ab02b415d80e5047200ec49385c7169a0b24162843d04aa23f221ec03b14460b845a686e313f607748b140ad81ca0aec11c85e505920b14142825d237a00ec0568147188a048c7e185ed255a10f412a8b1d1b1e3c9433bc4511e310956107874904aa4bd424b86771a2117b6056803b028e047c12e81230f2631147e182ad253200ec62288430eba051c091801d237a3a344818a010bda3bec6c584511ddd17b6633823512ca280c4d185ed1285268e78889a31da9280e7898ed713470c1c1bb8af126be2b0a4a1c5d3128517b62f686011e0a0c1c57849658d421a9435486e51ed1250e86791550c1e18542428eca9207319c7758f271d8e3c9478f8f19046a185c2e98c1a90872c743718f011dd63ca4530830b29460d3a3c9cfc527ae162a056c20f0386073c0568d2700162622072c0e50e6f05dc316c1730e25039601d84d30c5a0b148d482bb0592039439a8d0302ca05c41c98d1726ee4ca495f820f118e2f1458e820d2ad2002c69340e58c5a0b1499491a90bca0aec164820f01321cdc0b887930f6e0394aff85bd072223f43cb840f03ba166c9038b4b1fb6210a47ec0c31639210e520959487230f0c1c847c99ece148c28f8f3909523dca072c7b70076039457887b726521f245208fe71e2228d43038ad48f932cf4903864f081e2c723dbd5e9278d1e4e6c78f011e4a3ca413d871114de29544d190670fb6480c7e98a33237a296a072cc3901ca240a39bc62d0e27446caac462d82ea00ecae7911b2ab5179615d82c9058a14a42f28dff25ee0e4c31691a91a663b04061873702ea34043c993050e2629aa3c9c70f14051cde1648699093e18b42f285292662481c15d83590e6e01648df91988e6f09bc2de95fe8c5b0b2416282bb0a5217940618699093e128c2758dff25ee0e4c9f78b1d2662481c107803b0dfe05b4680862c8dff0a2c7f884088bcb0b1429482bb05921a6406184a3093e1792316d0db22c117960b9817725ee0e4c93893ef163a36fa294c03b09a7030c62243f1a3ca481a12ad25d13f61692127c7b10f721f040f6420f841e0fc412a8c5d09a6093c647852318e213ee0ee8ab0849f0fc404c8255049e326427d8c5118b230d447e84ad191113ee2698c8e87e3026412a824f09a6326410787b70f7e1e4c1f88c8f18a231ec61a8c590eca0ddc596420f8132095412782c5041d095603684fb09a6124c64784210f7e1f2410c87b704aa127c25493ab18d6426c63d876109cd13ee3e487b726f1134e269936509b305d437f44d3a3523094123828b02ee4d945dc420fa6c2083c1f781db128913369ce82aa88db3adc555441f99362c742ce81ea869f2bc4566834f15bd0f0e1f88201041a0664a47439f8ba20dbe130959e85eb0104a1b85e7188a007c9764047805e011a09fc537006204fa0acc1590a21047608e85370a623daa08ece410a52390a073ca8f01ce2b7c53f839f15ad039e3ae8a77075a0ee456740bd9dda38dc1888f3a803f0894073801f023a061417a8225079a58248b280bd181d0bd600f80e7023a1cd4a178186823b0dc417a811d226d02360468b68823b039c17a8167023a2e4217ac01f01ce0bd40f7814f23de0dbc1b88225250e066468d823f222a4a042e08dcf293e22ac1e8930905ca49fa17ac1ef02a208948ba960881cf039c1b89445003e039c0cc83cd05ea4bbc1ca87532c32527a1c2d0cd01024daa17ac36906e205cc1128e6d0b8243e2073c1450286007c0cc83f1044a039c11583c30f6a318404282f51d1e1bec17b81a10e6a17942ef84b685eb0fc40cc8225003e050c0a2822b05ea0e121e1c2f5044a0fc40cc801f02860514115906b070b1cd4899912b17590bd611283f10332007c0a1814504560a7498c422b8b9239da073c01f0332077c0739133072a41c439a40e7828a050c00f819907e2089403691dd181a01744b7907b1aa244cc981405b89ae0b6c26c401f833201b402d83f1195a007c2b380e71dca4bfc0f1962126a5078e7ad8d9708ba075e9bb8f2e81cf0664073806d044a016c3338abb1b9e0f449b396090452053c0a883f117123034656801f0ace075c94b93771b8d075e0eb8359094e1a620ebc3f103c6431c7a78cc326a6075a0f1c3f103c608ac8b485c71bae340c984422ba2fa075a0f1c7bb205e531c1cc41d79eb63cf4071c4511b2d016e073801f0ace06641f8822500b6038c60883710e5e075c0f184d308f23a1c45c83c303ca079c05f83851fbd078e08e84d70f760b6c98191b91bde47a425941d7823a06641f8822522d216f411f40e383ae016c07180e901ce047400f856703320fc4112817f03c60bd411587af083e135c8b488430b8a12cc25782a703c24c0a20fc0e700b6089400f819909a20f0c0f284932a8d0f0e247954685eb06641f892f324be574c8b484d7093212540f2422b81ce04740eb805b003e05fc0f1822b0e66559426b847b1b7617a4aa3422b81ce04740eb805b003e05fc0f183f1120a20e43a7961883c71f043d987bb0cea19e426982db205e4a8480793032b46523425941d780b6007c20f405b81ce0664112805b03ce075c00f8ffd0d31075e11280e70332016c0f383c90736007c036935303c63e5c0cc80e7044a016c0f28be903ad078e59989c316c6578c5a741d7803e55b42b393e32a8d016e0eb801f01ce) (ReplayFast.packedGroup 6 0xab46d08c231ac20aec1628d8113d24ac2611c2731afe367c12185e31b4208f4156911b1b2214ec20885ef2252223c44a889311c6239c6118aeb1b02146615c92b106321462611c273047a090c2f18da122363644894888f112a238c44988e71846366415685b90d4a424c6c592b121ae0ae41ba883f1b011c4e6bf8d9f04ee56540bb871298470ab46cf85d51afe17bc35182091b020ae495887630d9e181c2d9471384e61c4a60dcda32be23ad25fccea31b1609e477d4be980460a741224a9f85062a7c12142c385864f9202dd2ff218e016a5e2c5d105561d4c27c4bb98a6a3922153c0bb054d2d36037818095670a5c5a643e787ce0fb45594bb39bde55b2082c1052ad92e660369352853f0a7c14e94789697128c6e547b780de01cc61d43a18f6e0e82507cf5b1e123d7c6198e3c8fe736847bb8f7b1ece283c72344d98102185495143f3882a02043f940bba6ee320c62e80bb08ba2e6205dc0bb09b22fe205dc0bb18aa30941f98b4b276e31441848b6986462b225a5c0bb18aa320c5a58c8e817702ec94f4b4b9f7230ca05dc28902fe02ea572c06d09e12b7e03780730045257e2ed82b312be4efa56cc53b08551df63b8877d0b5d2b5e2a393ac95ab4e7c050807b05a52b4632a80b6959f0ae43194ac39f5a4e62558c6e52b661caa556cac520192a3e036803a94ff57fc16640e580da039253bc525209d29bea2081389343573405c492192422682475c2b50c2a020484988eb1719296eafe8f5e94af0ad428c4029805a00a252ac4b9096e13aca074029805200c46b24a3f9faa45ea51ac06d2b9e50d43e345198ec6176428c493fab9e24fa519cf790d4a3bea478d0910c721f4c4784a2380e212da501c3190e050b5633282d4929b1f5c4a6431f863e0c6c0988d22940301b47e449e19c8217a422c8e3693b300e469f49b180da34023a4c5d10e9218843ca49ad822a41ea10cccfb211d083e1078bc4811b086404647bf8bb64332173c0e905cd0eae15683aa8d73197c35c438f8f7e0e3a4d1c33923e9266602c901a92cb091c61287df280d256e1cd95ac80c70894031426787e6099a4a1c76f29ad249e094947a91fb005c62b46b98b364b921c7c6b9071d228e2ef95048d0f1674061895a87df403cb0542a797620a9a0e0c3710e69069e69681a70ad2070210ac2151e8107060d3921511fa133c338911b28ce556a0d3c8fd099e07043f381a72636485434341c18fce23f40d3931b099e055490a86712662468492b9271045a13bc962855b02ee46e411e823f002654042e09649033607020d3c8fd02aa598490a933125ee1f9c8d09271045a0fbc0d383c7045e228c2ad90dd0732524c481c5c1047d228e93881a7242a23f426783c70d0f19c4a218dda834f23f426781550fce468411695372cc219c4337933124ae5044a398943034e495c1a29215223646720d3d25702ee23f490a84cf0ce219bc3f38d2d045a0fbc6ed821120c2005c00c81a70d0e259457886e31476182c88d8e9315c51a1e47e84cf0ce2376c00b801907de08b43378211034e485469692712cc226648dc83e3055a1b8c26793cd09de1a0488d88a30d0e26c4035844f1b22240c49385fa91471b8c451499991fa48543f38965ab824a048c34943a58a4ccc86a8dda924f0c4429d8d831b6a36ba481cd5f1ac60c446b548fda42a4fa493848a394e2113a42cc2bd24f903b60768f1090ab153477248438a8e3b921ddc3bb14ae28fc1d989e08aab155c2aa85f90871210611290fc8f9315a40c247b5805a2e340d8800902711e4e26194508bdb12ac4ec45e59a1e01da294c055050a01da27dc4890f31134e86e8f852426538a21ec8ab02810fc64d784e515c10cee106820503c9073e861869f292104262ef80610bfa10ec2a6843927221ca431085d10d5a1ac4814867d1765041e6bc8109020d056e0ad833a815b1f8c900403b807605dc21e803b07e2073c0e180ad222a083c145805d2bda349a21ec17500770fc40569115007602bc556403b87e202bc05681cf038600ec847820f1a4e002c6e643f1815a417a01dc0ad00760fc4593814687e302bc2ae80ad222a423c556955887433bac794830b1e0102b607282c5221202b21c8cf231df20ddc76940ad815a03940bb828904ab4ddcaac40ad8186095405680e5047200ec622814721aa0074091839107420fc4956828b26ee57ba1f8d29d04e20a2a1d0c9691d1e1b921c8c0c30076051c08f8255015a083c0ba816d26aa1ed48b0955b09960b2a1bccf211e2e1164792429b8bb6228a12ac0c300760b1415d82550a520e447948f011dd60c2c76385e5013204c40a381231e3e0a6c291851f21fe12a4791429b95a226b456c8ae513de0de43ed95e5044649da12ac03b09a60aec1628391058a1edc164825515a22b641d183a115ce27bc0eec1dd0f2d095616287b7015a0aec164829b1dae3dec77e87c904aa0ddc27d8ad70eca3dca14dc2c50f6e0aec16482ad05363b6477f837707e21e5c24b84fb10b10fc658e8ad703ba1d9c7ba429b858a1edc05688fd04ab039411c82bb05920b14156820f00761e5ca9681dd0952125c27d83f113323b44251817502e2458426b938f051502b615d91bd059e039411c8273058a0ab401d80ad14460a6c49382df1bd21abc2e3811f0f26121412a8ec71e363a9c42a8841106e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e723e6c0bb12091f1e05d89868f7b02ec5cd4621817618823dac0bb172d1eb605d8b8a8efb02ec5c4471d81762e0a389c0bb13bd1ba605d89108da302ec46346cf817620e2353c0bb0fed1a6e05d87cc8cef02ec3e3467581761ef232bc0bb10e1184e05d89668c2302ec34d45eb817617aa2e4c0bb0b91014e05d80528b6302ec2d845fb817641d22d2c0bb0b4915be05d856e89c702ec271421d81760872086c0bb021917de8c493110b9e2d722f2c5371771067e00e92830dca067c242457da37208f40088a228ae3084ca91426381762ec415540e38176006c0718f6d260235141b8817704c615c451d8a5d23d2423c160838b2061098e036817704c615c668d8002873f267c2748a6884c729745d984f104c6099e9bb95a084c702ec737849b2389038e07183712501038e36e80e329ca08fa071c0e30176006c3ee86dd0db6035ca4d8a9709c64e6c3be874f04c6097411f4263854a098c134824500e64934a01916f0b8641744f24263801e098c12140e381761b6c06b86dd0fba006c03687bb0bee3a0433d85fb0e9213c465b85a1001e005c06a90810af9035e05d80d6803715c403691dd00360da437d949b0ace4a5c7b686dd1d1e1ac41338261073e2a5c33a84f126a63cf461880e31eb5099e8ee801b06d21bec7b686dd1d1e1ac4a4d8567252e099c46f45718176006c1b486fb1eda1f742d88a2f11461a5a00dc01b17ba15c4073963123ba18442f245718ae218464d891dc8ae315c400d8bdd003e0edc8ee83690e6a159c2f2cf251b1e4a5c33b45719d1e0bdcb0c401b9a5a16dc00d87890bc9006e747857105ee18445d5801b2c3118462b8801f0df60f941b491dd1a76054c852908300da3a3c17b85fa8ae334b42b845fb8bee1e2c36e8e8112ca19ec87484f10e3915c60a991dd1d1e0da403683dd07b6168411285fb041a01642b887731a0515c605d87dd0df61f0c2d782dd0f1e0fbc33a8b9b0ae117ee05d87dd2a320e3ca6245e586d234ec5d585b787ca007c1ee40fb8cd603ea28cc4790f3103ee4f28bd101f5102e5958a5308110e2e1878eff0632393c6b7845d1ca90c3e186830f1c910b7e05d8143028a071c62142578176089465241af9b86401a0a6c657239504fe08b8309027d02a605d854712cd028605d896b05ca3a52001c273000602840a680a882f32784722414da862170489b934f02f205fc01b806d0c52179416f87c10f6622ac9b982972156102a054c0a12576000c01b827300da18a4aab80a8814309cc88d800304e644dc001803704e601b4ae780a102ea556a050c273000601b401b95cf01420b1c1628257029a090c2e089272ab602ec036817b0f8d0286001803704e601b405095cf2a8d028605d82730006095c01b806d014206bc28c817b02ea05343e3838b29551466139800300da106e01b95cf2ab506be139806d035e4c1412b803b22ee4ca406184a30f2e568420d40a1835e4ca498282570142146406184a30f2e2c7228cc0a1059a09cc001806d184e48d213ad399091a0b32054c06d09e24d4c054425784e64d34001424ba69a0536139800300da206c0a641af800609ccafd8345035700dc036814dab9e4672077c32121b9039608a8d88814b199ca7540a3844a2e82050c27327d6000a025c1a706e5000e139804b223644bc38980031c164db48dc8217007a44547bb92b11daa4d2c156861718361d8c07286d10bf5000e389804b04e609d4aca911b00062bac7bb400384964ac402587131d6601246408c8504e6446c89785190056176c15a9129111e226444a8893106a207440288e311ce02943da85fb21f246a42e08c1b0ec6295c84985b3061e16dc2dc86110c263bec36786e90fae0c8412b800301de425a001c8050146000c56a80a1035606bc428884f00f607fc3d686ed0299092e04c87131d66012c139911b225e14649f48f772252223c089824b11a63b5487986a691a709cc11e8011047e16fca2285fb25021c4ca2c82a917f228cca67837528991a9e8948899100a00ac035939e849744a444988e71132201444790950bb601241188c81190a00ac20882ad05723b54469883f0c2e4ff46668c4715120dd43a082d104961f4c08a909910661a9c35083031df51c4e0258273223611748974519809609d4aca87130bf614ec2988525183655bc35285188e27012c13a959504e646a460d852f02ee55ba13ac27b04ea3aca28ccead1ec9012e1398d7f1b3e09dcaca911b1b2214646d191a90bf6012c29885251b363664352c6af1879012e6cf82731afe09dcaca85191b464a0488d804b283e3682025cd9f04e614646d1934b007a543c94082ad004a46a42fd911b1b22175c894888f1132224c84a880511ce1a9495882b91b0250ac41f8ccd27fa4e7c623804b043e06cc3a09131019a42d2352c273223636448948899100a207494082ad0f6914661398d9f2236364438985fb0a7627a4009803d2a1e30946d091290a32224c2dc86a10d4a1a8c4738d8b1b320c0c1ba883f1b022fac9588c35856a424a612cd9f04e635fc13b95951847446c575d41f23d114666cf87130bf627a401e950f04e635fc88d8d910a76175c20885ef046244a444788951126044c575883311c6239c6c086151b2a14648a3823f06ea1cc46c5945925620c6452b4519855a14624f4c27322363644121823d0bc6) (ReplayFast.packedGroup 6 0x110c398418bac7242c49c040e58d52046c49d4079a6ee062c648851b00da01e40728bd919de14e401d8c0281cb01e4036851b0316324429a8c6700762fba03cc51b085e039401588a100da00ec28d842f01ca00ac450806d12fe01e464885a70a4614ac22d8445113622c4659848d119a42ec6958d55112a11dc4678c4f0b3206a4a2e452b885e03940158c910bba297a291c079192230643598c1e885f146c4bf818b00f232445ec8cf70a4633ba072c51b12fe062c03c8c9101ca2f6467b8cef085e148eb19848d19bd10be0728ba30a3633bc648852b0a72489467540e58a363244072853518ce31ac4b940e5885e01b428d80e50a4600ec60c452380f2146c6aa897f006217644b840e5885e01e4648852300621acc5de8d590066324401886b300f211642218d4f1a2a015c0b4817f02f61b4465d80e50045148e217806d12fe01e464887ed0c3a00ec60b8c1f1972165c4658c131136110cb1d8c070a46302a3f6c4590c3b00ec60e442f992201b428d818b00f22fd45f78b930a6a165c65c88a1119600c43f68d01178610bc4ba861c92e3123469246b38bba1aca466cc910bba109444a88cf12fe176465c8d3d1a4a34342918d48914332442ee818b00f22fd45f786b3919a32e22ecd4272c75146e4bf818b09462f2a0c5c97f19221acc2ec818b0a3600bcb1f8425114222544678cb912e234742448d3c92e33244359818b0a3600bc2ec8425112a233c65c888f0fda25c44bb84891a9211646a949778a4612246868445085e2ed44d88c2e92e317644508c648a374ddc28d8cdf0316597c23c852f8b562d3a28dc18b19221acc62f849b0b564f2445288cf2831062e64889710316146c4b9937719dd146e0c586b31922146c29789770936048c4bd848919bd25ee2d586152792226c47293dd186a33024bbc52f12ee14cc24d8c0292ef126c675452f8bb216ac29d852f182e048c4bd84891a42421c3b1897692f70ad44bbd3dd199d146e24d851b005e14bcb1f8d388a3733ac28d8ce683174ddc62f897712f6062c64886b30bb200bcb1f853b178e2f3c5d7898517f52ebe6828c13088a05d45d74bcf8b5612242a3854d099613242a78d1d1826074c84382ad056a332c02089df1cf60f925e3c5a70b522dcc2cd8b6c885f16ac2d4842e930b25dc4bd818b02460b7c0208146831716ac2d3818b16b125ee4b88c7c92ef32444bb8567294525de366967292e3324429a8731a6ee317a237c0810b56169cb1a846e8d6701e464545238a8e130cb284079930a317c4b88079186e32442ee897b1142148c29a8bc712ee319c69e8bcf1a1a4d742a387310d6619540718568979f11146354bc7894225fa4bdcc61179525c603c898518c232444b88c5f0bba25cc4508bed12eb11645f949738a5e593a4b8cc9118c2261403c84a112ea25ec4b885dd0a5e228203cc079130a31ec6308c9117c225cc66f8c0b178e12846924bc798e21d949f38cc48e634d742a385c7197a277203cc98518f630dc6308c910b4e321403c873119be14ec64447319922318461b8c7b130a01e464985d5190a320c64a8c930baa01e46418c8f190911be2d3963680f332142d585a717b22f8429d84a121762fbc44788950226226c467847708e211bc2cc8bc700f2183c0da82a917aa0dd41c08731179d324e6428bf3192e169c6498cdf1913128485d8d251912225264bc53b192b14e42508cee9927323c2ee88a0991f169c25096392c9633ba644c1b319fd32164ba897312f61774641c53b1141261663d8c61192212742f0897512e626142538976930b169cb1c88a5119e4d5c4c285392c6d31ee245897e98e3169c4c8853522f12286b1c88a1284531ae0ba8bb4986f318464882bd179625fc61b849d18be31ac29a84a118f931ae2ee897f18d631c263ac1b7008d31c62458c6498d7594ca114c678a6a14ec60c4c61894a25fa3dfd3c9210a1efa4eac08f13a92c663a08b1898bb199c5294c59988210d43538199221d315e11195de98ab00cc0e5867698a305140b08256988b01cc03782569887132c02b82569883002c21b4af782aa089412b8af721d930f61a29142987316846a548399fa220e228fce6b187238fc28f8e48934b063c1be422193ca088410f89a4987339ac29085391ed128d672487111c8902ee05d8a34956302ec558474981761d22612c0bb197d093e05d824e845702ec1154c1b81763182232c0bb08c9275605d89d4976302ec5d84bf98176325a0f6c0bb03d92f7605d8c9297a302ec6bd410f8176043a2a9c0bb0aa52ee605d8c7485c702ec171422f817608ba160c0bb0581068e05d81a2866302ec19840a78176029a5d9c0bb291d2eae05d8c94974b02eca764b9d81764a22521c0bb14852e6e05d93ca860b02ec1824b9781763e1a5c5c0bb20b12e2605d93f483a702ec0e94b8381764122575c0bb201522e605d88b895ab02ec67e4a978176569a52bc0bb2b511c1e05d870694a702eca8c41d981760762519c0bb242d0ef605d83bc944702eca424a0581763a424f4c0bb1ff5278605d8a0493bf02ec7374987817645a24b3c0bb2385259605d8e10922302ec6744905817632b2471c0bb2381234e05d8d728e5702ec39548c781763a1a451c0bb226921c605d8cb0907302ec66e405d81760172108c0bb0421002e05d800a903702ec5d247f78176)) (q (ReplayFast.packedGroup 6 0x2864072842309da272c04e818903161284a0685a30eba06dc0d88c0b210e307a0dbc5ab19ae421c662418b8312169c01f83ad14322f2c4bf85ab16a61cc407284ed139602745528421096e197c2e78c7c831300fc2d3873101ca0eb450c85ab16a625fc5e58079098e130c244818b036606242988d0d0d5e144c6a48445025624145da418b807e169c398897f041616ac5a984c3180e110c60e40e58b4e2d7401fc97f0e622f2c03c86bf007e1e942d581f903e607f43d080e50b1a1224250859b036e484c0c582dd169e2d9c1438b2509da13ac0d889c316c61dac48e89131236203c43988f506fe0a348de8ab9266a117407b42dd84162fec0c581b701ca166c03c85a9026a1b8c9568ae8831706dc072859b12fe128424483ad17961cc401785ab0b52285c5088a13143e116c2758a1b0c7213140c585251a390a1e1058bcb0e6200bc60585d9183d06de07280790d5e166cb0c807883131cc45e581b305b903960c484ef0d020eb4105897f0e622f2c2d585a70b5213ac50889c1013a2a6432c8481050e03948948f3f111e16e445884fd182606cc69e40e5850e16ac1d6818912fe13ac5088bcb09de270404e8a990cb212040db868104161cc403c86bf0f4a07e40f987a101ca2d64415859505bb149469e40e5a64e16ac03c875d0b662b84b3a88e5026a2ffc45880e518250a1e3988421031216ac4bf84eb075a28445e584ef1382027454c8659036e5944105852f08c20b745ac87df079e2b8486b8b23026a2ffc8d08c1d05d610bc22e8b01180e2e54382815f050e14fa16ec5ab075a28443d281f903e61e8416e4189875a25fc398842100f211dc156851b23b611e427684b70bbe0ef40c492b30b0608344be86af1c36137c29582e70aa2576451987e50cd60f8423742e7855a1e940fc85a9165259344e48b6f05ce4ae455e452b8bbe1dec325881b0ba1146e23b83ad179616ac508809d00da270223bc06d075a25fc398842100f216a423b84f108f212dc2ef851b13ca2a8c1de81b70b0611bc357878925c6198437c87e50c41146e4bf84f10e62108423c84b70cbe01e46ae95350d5a160a237c20b0e6210845e58cc51c6a11842378cd0836f082c5e581b1036e306223bc3ad0e62108401f87ab0b5611dc54c8aa71526269c8ed84792a2612dc31a958e8903082c2408bca88ef25fc23b847909e1120660f81b31aa911de1d68731084201e435f87a50f4212dc8ec86350cbe2c7423b848116fa2d0c48f8768890300fc3d591f900f21afc01f87ab0f4a1e845a3876921c2246a23bc03f0f56267450d958f14110eb64bf8bcb0e6200bc03c81a9075a13ac23b85df09161284240819b03120ab40c58c64890301e423b820b12fe12840f58789073618d41d684eb09da1afc01f87ab0f4a169c3d08b7513962de4ac78769167e246ca7488f521222a9223bc3ad12fe13ac0d487310842169c2d48477091216742d08b6d16ea2de45ae84c50a621494240851b1ab22e1c22185471a29146e5e58731005e18e40c58d291a3a10bc5e0448197961cc40178d4f09023482262c20b17961cc40178c0b183e120631c818a88ef25fc1d684ed09d6082c39884210f56169c0f981fd0f424d9c25b84c7098611e45ba89cb236e299c23b8c451bb111de2d3897f075a11e42758b750a36130c26384c504164d9c03c86bf007e1eac3d487a10aba21c40ca847709022dda23bc6f90e521ed42ad445b84161cc42108079183e2e1c29885071a9e2b5c68a84431ab10eb61d685a70b562d4c105897f091252ca1d6c5a70b562d4c0cd8731084201e48f3859d08b61612105c079075a1abc105961888b754d425b42dda0722b82105c079075a1abc8ac847705ba1cc421085ab0e9a264c2cd820b096e177c22d877b0cbe192c35c8ac50ba227a4521961d1c3605d4b018a98875b0b7423b8731084201e41d693d10b0612dc3568d5c875b11dc16e921312fe2f2c398802f007e1eac3d285ab0b1a12842cd859d0a56284c49a8a11143e27fc2758a1b0afe062c1d688f08aff1cc4211807908ee0b749099437082234746958c9f01ca1aa431b88b7105e180c694452b88ee166c2c682dd026225fc5e580790d7e1e942d581f903e61e8429581bb104220a4439891d0ed62d6459684ed06fe2744146809d1556166c5a596190ea24f72295c4770b3a166c5dd8ad308ee16742cd8bbb075e2bca23bc5a716ba16ac5a985a916da01e48b5897f0d7e00fc3d587a90f424ab45bb84770aba13ac5ba84818c0a30fa23bc5a70b522db403c916b255a2ddc16e8bcb216e41c42b28d211a72328cb1c908d01c90b764bf847700da13c416e85a70b562d4c5a7851b0e62108403c87a503f207cc3d08ae109022d643718d412072159c63794fd142216044384481a3c61f7c3a6881b11a653f43c990d506b2066c2b742dd85ba11dc2d58b4f0a3625fc39884210a5605dc036817506b213c216ec51b129601e463d851b08ee16ac5a785a716a61204295897f00da05940b884f12662559c2bf85811222017407588b305b914ae2d5894b16ae1594684842f1a99148e831930c88ef01e423b847922d511de4bf84c30a36414c23c897f098611dc28d87310b4e13ac23e8b750a46156c0208be48a47169c5ae84210df22ddc0ba86050eda37b228dc5a70b52596a23bc48912fd116e35790be885f) (q (ReplayFast.packedGroup 6 0x14ec79b45999ef61c447bb4189a8fa06222cbc247000508061008fe08b131444a4890dc8b0b196c32588388b074bcc008927a8ab70104b0c8071028d13eead59578873f01b41cf40f981f24ca41e3913681f308b469694d301f2450c89b40f9845a10343f08d2d0dc61f3c03684fb14e2276c7248e13026a298c07c8a4a89f7340400143ef8b82473a07cc95d14b9030627d84f0816301b40aa90ed225a061402b8c2701f102b605880ad280502c624f855b016102b624f855b015a02c69b687e30d2e22ac699817f2ad102b62c183710b06069c9b693ff0fc61a5c33684a325ee0fbc061849f17be02c414580ad058a3e8c12f8b1d0dfd02c62ad84ef018202c49b693ff09464bdc3f186970cda0fbc2c1933127b6252c0d382730982030c24684eb0b7601bc0ba817b120a184c05685891ce21edc2fb8b1d07be38d47c48fa11fc63ae47f5830910ad160e9b693ff0fc61a5c33684a325ee0fbc99884c101620304061849f0ab6160cacb8003131a1614396879d2afa25b22c2c00309de4f6c1ac81750c52252c9d695c914b9160e9b693ff0fc61a5c33684a325ee0fbc05880c118da0da45d3818b8d625862056d36d098202b49ff958c815b0304058936d098202b40c593ff04da09c44b496188b031ccc68186fb265d14b608e8e370a5a3cca2bec28328d1156e9b687e309d6156c97086968ab715f40c587e30ab658622bfcddb0d2d15f62758fdc8ab71b3c35786712a95155602884de8aa3045456f452f94c21b8c71440db81b62b8a28dc19f1a3d13f61758efe89db447c53044cd8ab6132c2b844c5898e16ea242cfb70f791206275966488ef13ac25c446f8dba1b6c33d908283a3386c2dd419f88ca11bc0cf83cf0035067e3c481d1284a1ac423286dd0efe1dcc23787c31c361e2c0cf84b688df1ac4180801326de0f3c8a044658d6233e2230c54d0e0d067e3c5877f0d620c0cb3a819e83a31ac40e88303002648ca22dc1b31c7907461e7908e833f00742428ff90b7e067a046c4c9086901c60e8808d250201c20e8c08d00e207443c38789249a4db40f5444da2de45b46838c44885f058c486403f807e3752211c03f22990f8601f909887a300fca6443ad807e4d1217ac03f105907fe01f81fe85c300fc46e42a1807e236a12dc03f11ad08ee3bf877309c50866790907314f9077687484b683a3023403894030b4208940468071249a08644dd838903ca52cc3bf8371032e4a0c8458bf882af306c25b4149818633b2046c65f044a33ec1ec85a1018621d4664952b25aa0b3425b8143028a06bc9cc4071ab8e16840a48071220e1d740d4808d02ae1e5c16e821907a21504ad08a611e063c5471985171dd1055e0a483ac811b05241d6814900e202343cb8a8d07a20e2488985c1240e0c0c0ab951722b90526036825b27ca1e5c0a4821909e22594aa34149a7ca1e5c0e881c507a207740a48071011a0864924823b054612e425b85bd214e131c3088d190b920a2a12dc7df29be4fe20a4c25b044a168404683d9046e05240d7819519c1096e2d08071011a0f846a582a105c2427412d821301c20a1432242a1811a01c42d082a107c21e5c8a382f5071208949398c7685eb076c84784b6854308942d0819924be0f4415082f503ce419469343e1a7ca16841d6c071011a4db41c4c22503ca4d9c1068c4522e50bd63a78c4885bb1f7461640158bc600520c1c9a709d22a9a053d367044a060c0f2820d188901c605380710fbe0b74a6f869685bb01b427593fa814f01c432a869880e308640468071051255b2038c0710b420864046828900da029c25b84f10553130cab440a780e21134ae3808d043201b401e911328ee16f455d8289014d01c67eb908f011a0a24ab685a11fae423c038808d05064db437e83d124f600447fe92230eee1e0c325800f0bc60d148ce8b9715d5029e232956880e3571c83c82a9089a07440a18145014e01b483d85a103ba12dc25c808f00e21f7c27842c3828a095a154c4bf0585023666494450119083e516820f00362a045148347144d0a1e0e880a6811b0b7414383d11992441c04687b10f661f743c18785237208f411f8011002616fc2e082a9060643cc72c922d186649a4426822511be40540f2408d8b42332411e8013050e0f4411f85c1060600442df82a90b7a003c8f4908f05ea02349b38a8d068617ec8de857c85eb332488a408d999247a461c82dd050e33248f482f50ef21d343a583ad011a445489b908f047a004425b91ab25bd02363dc8389011a0b921d6ccc91a350bd666491e90b421e3a137c05d04dd0b9e22e8d8a85bb0b7466482e7211e08f411f95a1002617042cf42e78b42147a16eccc915350a1e66491e90899083e53c8a25145a0d3400d8a748417054c12b41fdabaa515cae441dd83b607720fcc5e7049e0bd48d4924d042601040bb833f02ea07e486a8147003a0b34145820d05ae09c426691571a8107e60ba806d02ee46a49268041028641ec1668999051507ce8a881f7129106de2aa843682df058c0b7820e83174db43f186dd195506260e4846481cb132c3be403f807e1cc2054d1bb1fe100fe054936d007d02a601f897f191602a42468bfb18ca00c42ec84a30a6e31f2043c085010e2412054ca8f007d01e62a393e3099602a201fc20b12fe1cc45e580790b56169c1d6803f16a6) (ReplayFast.packedGroup 6 0x10ac77640d58bda43eca0187bb0b4e19cca6580d5260601c492a84ef007602b40738e351e4a3ca46198f01290e4afa06ac03d09de34dc27786710ce603546bb866f08721bf4482955a8b4f4db42d3853925ee02bc0ea8673299619c401e84ef0076069c55d8a230b7604048dc824528263ea490245a78a72069c1f24539a5ee1a643ef91cb0e2a50942518d4a874f0e9c29c40078616001a26dc2c70b4d13163bd84da81ff03fc2624265801e09923dcc7d721c905460a88b4c8f531ee43d446b38d6626fa30ec01111f917d63ed861c811b17d4046410189de04021b7c36506dd107e1cd841e80c741b403147bd9642143a3dac2b316691d660d287588b6b14ec2da47ab89d229923d4c7b117b91e961128ba48f4316f46f0479d80da0fc23c9cfc9147a410a3c6c2c708091e1e5e680028f0730a445647818d9e1b9a3bbd29706b11dd60f08a9c8edb29cc200476989d222048778889101e1994485929111191d460d985b88e970f7403883da8e7b13ac5704731818602bc40c8225038628dc1154715894a549a383c70715f62b741a58b488e0f2c4c56546ff89e24d4c01046fd98fe55b21a9c35315c51bee9fe90892791172610685c91ba51bae01b95d088f711ec26f4093a0f6008c049909a8dc316f42e386f703411b5672583e48d734cb4049c093043915e6ad08579223d040633986712939014e00b800f020201b4a3b80528d573c1c9c98ec484b7096c41946459efe3eca2d3c5e3077a169c3c494cd0f99164e20a81ac89071f5424189568ab71d0417583a906f910ce5f2802320f610cc8ca84de8aab129ca0f4539831e4b2a294c9e71541149ea34959709b913667e4864488cb01b40c1445b893a0082221d41510cd09de0838ae680eb1d8429c8ae6800f044c41a832304ee33c40038074867b015c2aa42f5815e349a178c0370082061a177c4f108fa137a058c15501621562128d1a9269a061a0f1c9b1000500869bb802083af1ac40cf86e68043008416541ad804e174c26c412582461abc2ad404d8bce57fa010c1e302fe4ddc78481751c7a3cbc7ad803700423bcc0268f5f15b214a4755404d9e1205d471e80210bce00dc1218c31009900860ba8e3d00423d7c092934c80433cbc0ba8e3d1eb63c2435f853b1866049439a8d2d00da05a46808021069101360268eaa82534ddcab640d38a7a4a5a026cf5b1de601347af8ad903ad01361a2824705160134779832306124d5479784431e7a0cf4563404d8bce04a41428eab05123c2413993551e5e14947aa86af26ea364c78e8f2f00623d6c2eb8ef318d20c8c08b83090bde0d6c434886f10da20d4089911711c201d412882ef026e183402680d30cca063c1bb81ad05a70bd442782d282533bcc1428eab1eb60a24784813102520bc49aa8a9085e30a247848f5b050a3aac77981290bce3d641918309285a119422d8eab1e123bcc191811706124e8c37090f10d421abc56682f11eaa4d5442d8ca91e5e445c2c9895488cb3aac7848ef306460c246a1845b15e21c547ab929d14c24a0c1278a4888b7251c563412982623d7c7cb842a824b0a247848131050a00dc09481251ebe3e5c18b8ae2824b3c242f386b1024a1b92094c289026204a42328a0e8253116c01b91410d62179c144828523ba0c0400e81290a4e586489986b1033e331ca4d452780da1b9c482877103a21f3222dc709050a3d6c1448f091ebe175418b85891eaa046429386d51202445c9bb8f2f006204f2092cf5902621ac48a086ab06263c74a1281f10572381c22d8f5d1d9a00b4422837506060bfc09280208d571ac47ac961900e2067c78e8589036a3d5429089ee8aa70b1c93d42199dca52a4a19405b8d72016c24587990f1201c432d864b0b061bac36d86ab0d5e4494ab3855304311bae32d864b1c36174406b83ab90ce1b9202dc65b00b61baca86405b8d72016c3c480710db61aac35791250dd6590410cd56707ae08641d58f208dd71244aa346b98f1248f22d4c43f09b9136e36780d688db05dc0b984bf19c90b6e2368f4d134d090632d864b0dd6128424a859b0cbe1e1c16d94ad09b615a4ab582412b3d136e05584db29210b6e32d864b0eea1e343c086eb0942129c256859b0caa197c03686b90f0e1d7416d80ab2186206ca5d86fb1f924f9472b42db8eba1e1c3c686b900da197c32a859b092a12b425384a10dd6196c32587750f0242f416d91c71ba21bf433c8f4f042616a437d8fc92492395a37ed35317561bea16dc2591d064a64468935305b61c4c37dcf1d1c0e3d7c7978f55062a22f2375c78d0c96196c3c394ad2c5a579c35c46d1a49e270a360c41d14111ae625086b9094e117e7868fbf2182117c7d846b989421e043ba8787094e3ed46d9881b270a4e1c29e8175283a3972359c315062639220e8c67b03a1090601b824084b71bac39e86c10fa2096ca1c466d9e0206d4787466b98a623647d545198a3213c222dc45b1c0d191651e90408c6b2b6c59c863513e2087c4d74635955e25845774621a6ce457230ec7d90faa2e020dbc4cb036d0cc61988a528c2704aca5a4611877a1dec367852a88db11b454d45fb818e315a2eec803222e06cc53745d9a4963c822e7c56722a516e65aa93be8b572764001436f8b7a17141b745a9a97649822d3c2c71b0909ae1358002839f524413081ce8b3f)))) (q (q (ReplayFast.packedGroup 6 0x4c2c8cd839d038a40ac8939377269e4a320e2cb33168e1b341ce8b3f163601742ae81c50ace0e0c59d850f1d1e13d4a058fec838b2ccc5a386cd0e8e2d143719145123a21fca5c84f326ee45ea0e1c071168d058e9b680ad0d31055e906908e828b000c0a1c70f14d5030657e80028177199c5ce4063a28601c4060817f044a0f4c928836106d6018c02e91650cd221d4371806d0c5201741128c5523364ec45ce8143091213c40a28e5307ae00dc05d8432828b1b8c51e80db20ae415474b903d1c4223ac7f7414380ba01b40a18fc9147a13643c98e8b0a662b8a0a1c05d044a01b47298e5107ae00dc5cc95cf017659a2060c22507a649441b0836b0cd2017403680c303d6466c9d88b9d00e21b8c0a180c11c923bfc1868f2882870f4c112836b018601740f5866900e21b8c928836100da030451e8f788183446c582800323322bf40608dc680c7017411283d324a2018c91d914280c70f4c43a405d80ba055c0318143028a0894036824300764fcc8d485bd0b7e070c8a181c502c605940a992a702aa1cd40019570838b050c031911b27e646a40a282430b82070c0ab914300ba40940e28b3d038e000c03895f714d9071e52083490e6a173c28e41c582ae070c8a18071028a018c12185c10b7e16f48d493f300da00ec88d805d028608949538ce3043a095c0e281970c26015403082cd055609942bb834924ce3c020e1c0630e6d058e0ef81d3059a25bc131405d82ae018c0a18145044a066400f83cd038601740bb8163038e0dcc12191a90b7a2e6c0ea807100062c14a7d8f6e83ab4b1c54b9482838f05140cc805d02ae0f3403182252d020d840b98177072a329c736405d82ae450c02e41c382ae0f340cc8143028a08944b78b2f124630343a98a9480bb018c9f98157079a01b438a801f00e21b8c0ab819900c6050c0a28225053a349c115805d00062c1478a95db1481055e0319444814b4b444944089834e1bfa031c089211e055c0448143028a058c03181c702e605dc1128dd92216295a044c143028a055c0b18063038e4d8c0ea817302ee08942aa82cd152e0852031c1d502ae0dac1b8822500da01c40318089014a00ec371914905c6039c82e85291e51029603193e481130294031c15700c602240ea8163028a08940368fd725aa030c14182cd17622adc9cc95f30555018e04484eb03aa055c0b9817702860514112806d00c615bc0f4896f1aee127c0058dd880c7055c0bb81d5011205bc0b9820d0386065c0cc819b05064ddc03190a9096e09d4afa91aa82df19649f2408982ae11b434c81d502ae08940ed808925aa030c0f484b50506066c56182cc8113076c0ea815702c605cc1b88143028a089403680710dc60294083802109ce41ec2b7816f0cce066c044905d05b502960ab816302860514112896f085e26a405241db88da055a0eac157050e07140b98177044a07540478d27001608520eac1df03b64f9c92941578286051411281d52286055c4b79109081a077c0ed83c90f6642748a3902724f612da0abc21103aa450c0a18145044a49ec924908f0b7a086c0ef81c50456055c87689871bb1055e036803b02ad086e99481d4842307548848211028607548a183c924921704195421183aa08948a181c502ea49242de869a83ab086c0ea8211038205140a194150bb1075610d801f044a0b7c0e086e1282a50dc747827103aa0a2c99d806f02c24d5417a8d270586306c60284b283ab089410d82df0dc2007c0e094371d1e09c4036807121be050c0a2828b195e01bc0b081d5058512fe81d86fe85bf086c0ba806d0a72050c0a282250cde40bc25f933b09ca00ec9bb877b0ed60b7c5b883151b651dee0ba840905be36f2272c1d50f5912fe9f3853902ea19bc25f828b09ca10243b5cb2b062a557a337c21b003e50dc74780711a8205d4112876b0cde0a2c08493652ad11dae0e2869b8d360a2a337c21b003e08940b2806d00e2437c131866f0e2b00ec166466f843601c429c801f00360f74964924d074114e629c807115e508460b285671dca084229cc5390cde05d4145466f8eba2b6c3ea821b003e2b4c3a08a0d00da26bc0a18145044a070489986bf2bca220c476876b0b1a432c0cd92b3045514e610d801f02860514112853903821b84a0a94371d1e09c42ecc1af249909c634d879104e114e60ba84e514890d56a518f14869f0d3c57f834706aa2c5210dc21b0a72139414542df80da13c416f8565898612da272d29702aa139229cc21b148913960a1814500c2418c83d82c2843705d4036807100de31440a1814520f6086c5278397a6ee556a10dc0c700ca579c78694b704362d945a789c32a3a13948e9421b8aca2d5c5bf89cf09ca25e2108c9891219075683d86fe81bb0ad4ad840d5807a13bc06a85ed21f6037432180c51a6e129429c92f7099e0f941cb80fb1e4a4afc04385d881bb03549b684cf25ee500c03884ef21f612342f6803b0d02128cad0866f290e03740ea8d07020e0b9410d930301ce3c9c78b8d711dba18ea0eac66f290e13bc2f690fb007a13ac12285bd28ee075410895688cdf4db401e84ef21f6123425180af01aa133c998823d015a17b401d86810cde2aeca3095172bcd19be7818f071e2638cc78780310c2a56748a08f148b7700c43fa84248b4f3c9422a8f1688573cdc71b8f3b1d52) (ReplayFast.packedGroup 6 0x564837946923b9027e40e813b013e04c427d409f903a04ec0988421223e0bd414f8031103a04dc004813b05c6201404f831f2229027e0988421038a14ec0189245013e0c847bd922d17d60e92190cf751b46128452d42f5853e207409d813108420c8417a43a59e52383c15a92448643549401b806d2b4205ec2bd8676863f0aec1628d8685eb04c4210911e853f00c440e813b0a76334c0988421063e0a7c77f8321223d0a7e17a831f0062207409b8115027614946698289050a00dc14f8ef50d5e0e762f386e50d5e173a1b9c6af2c310a7e2f3818b03ae4504127906f2816374414f8ddc86cf05ec5d88ade85eb207409d85310062334c292831f05120a1417a432185120a142c4431f8062207409b811502761494298853b19a6108418f83c10bce0d9c22e8dab0642378a1b3c5e71f36411c190c18b0d624eb4372906f06ce32d218fc81d027600c4669813704e60c7c08a85250ffa1084190837315ae0e0e1c18da71b590e0e222845d1f250dce6d4832b88ba3e62190c5e703161ac45af86e5049e41bca0587390fba1c24190874f03da0d6c0368e1b09e236ca18fc5250a7604c477f831f1d4211746f3431f884214442a38b2a85eb3bdc2c48f6085c714dc09d42df9f92008216dc05d11150b46249849f09ad040608087c6858701741fe42b7aaf6367a080c2fd02022e7214ec5cb05ee0aaa0f7c05d03dd09c60368642827f063c3a0842281b309c4144932926ee036413889b123e61ec49ec87cf00de34b415c82c50512350c8a182ad006e3dec14e80231ef23c547078eb51e763b6422c8f6f02ea392409f95a1223e33cc2b4429d81b20ae413891f30f6601b416282891a86450c15b829d058613c4261861d29810b0e14e802118b64d4a15bc287053b3014996428785de13745cc802084e300dc88d807700ae45c2137ca871e7504fe30b85db082208c4894942b107e223c44981b3212a239c9fe864105a20f4419385f1170a2c3a06cc0d91ef23dbc22c908f1e750366a439329290e26c47bd806d02ea05a40bd8d2d206a39243d889291ef2036437f92bb04ca04fc9169604827f521c78a80872caa06a40f083c91eea423c2a08f3b027e3bfa132c2a70b7e50b2131c2b91cb508ae9f38186843710d421b85c72c890856090805d028d084654f800f231907d68b395b283d3165457941db8d6639320eac5e31465072e02e90a0838b37cc707853b1c01070e7bc859f1c8902fe56d80710386071c52380bf296e3dba05fc1c300ba071c5238e4903d22a4c5a383bf03aa071405f803303962944037817f010e008c0968b3303b6321c4d895da83b73e947e381e10a423f2a0eac1cb14a202fc14481c700e2291c02e81c31dfe392418494c2838701c40e386e2817f071405f81c305762a4a0e1c071017e0a3411281cb14a201747d481c7168a071404c8b3303aa2b6c5a28b4716662be425e89071092070a0eac55d266645fa0e1cadb077e0ada05fc1c7168a08940e58a5100ba3ea457c86ef038a02fc60891ef068a157456d81c324be2d1ca35890711da07a45498b3303aa4f843ba91d083ab2d1c59f89b70e7e40720e1c1cb14a2017456d82251f522be40e38b451636344c0e140bf844a072c528805d1f522be40e280c3015e02fc55d8a9319b2288c05d8b1b15b60e9495e41cb84e607a488a81c4838f071404c806d137a07545a184e9038e2944035860901e6203c47c80c316862a4ca9981c2838f071c0e2805d044a0dc422681cb0b9a076a0f4c0c30389076e03689bd03aa2d0c274802083ab058c0e241c7838e07120e9c01f00e20f720e3c01f00e24b4a0e2c05d038a0e6c56d81d5119221ec0e3801f1636074c90f8b3e83a7438c96682e91d1e2be20e3c1d5119221ec56d81c7038a0e6c02e822503a60794a5983fd03322cfc58d90e3259a0ba457c90c30ad1074e5a281d51182244c56d81c5073616342d08b47228a1cfc0e941d583862ccc0ea858d03b6007c58d81d3122e52e459d84f32559076e0ea859d168a07140ea858d15b6071c599839b167e1cfc8a28919121207a458d81db22fe2cec37681f483b707141e6875d0dc62d145998adb038e01741128155030a157425e8af9218654940ed41e98e7e451448988731a26245c8718af92a722cea0eacb3315b61b343ae81c700ba08940f294b3071206340cc8b3f136e2c6452885731636245c2798b3b255a2d1437183571f95074e2ce8b3e838f2ccc0e2839b00ba089456d8071168e1b340ea81e5296606540cc8b3f136e2c6458d81c703a60da45a28449123a21fca5c84f30a3d074e0e98ada838f2d1c1a286e306d2071c57c41d580e2071411281cd03aa1b8c6a0836906e229441378002838f2cfca2d81c683ab2ccc56d8071168e1b340e281d506e20d945a28af91a262c6c1e69487211e113a0edd08f223d07562ce8b3315b601c45a386cd068a2cfc0ea8af906e6007c58d82eb24423bfc59d9525255907560388b47167e1cfc0e281cd0b1a2ccc56d86cd068a0e6c1128369168a112448c886103aa0ba418f41d5838a0e6c0388b4716662cfc39f858d06d22d14224891d10fe08940e68c0d00ba07541e68b1b122e52e459d84f324b2112c98641d5a23608f411f911f002617046ef41d395f253fc27e41c7a55a488459d41c595b601c4599805d1b9e066c0f5858d044a)) (q (ReplayFast.packedGroup 6 0x63c0ff43d787ae3e2a1a0c1570c92194c93092f9068110be51f8e34880b277c0ec85a287fb18a42e743e1879e2652073c3b70332039a1e9cf7107a330cc7ba43c5aa821a221d9ca6d0c7228aa1d8c6050c1229aa1d3cdd922661a9a179c11b05e50a7614e959b06050e36385870d0e220f821c4c9f302a229a21bec12d15bd0dee7bc83171c890c2ea618317061638c21a9c5a30912540a18dc31b24590c7e54995490e3e2aa218dc71121e509d63b8874f0ee609d425b430f80ba0e22175c73502890b56733830f1dfe0c6472742cf83fe214416a41278e9a049a149ce810b4907ee38c8bf117ad06e63398d0a831b128c010408b81165952078c66b1c65032625d86fe8157006486a9520813702ac2b44069813601c4034409b9a5a2ccc4e181fb164a2d9c49e888110e62224407926700d2088c571822500ba026c0648b030ab64b340c6966d16b903265b18e8f02a60da417483c1263e01940fb84e901ed026e0348ae303f62c9469689c31666026404d8b030186006a04dc05d127a22044398889101e088c2ad934303ee2d6c078856700ca11fa034c1fb164a34b45998b6314264694440887315c601a40648b6680d32d8c6968b3303f62c945098b1f234a2214430888110e62b8c034838d153606e458189371426270c5b18d2d03f62c9458f8069071a2a6c32f87dd16664694442886111122204439888711ea2b8c0dc8b03013622bc0c7898113060df4871873b0f461d0c3a28b5d0f86461c740846f09622d3ca9891f9074a174c92341b9831e0d1c2ad82eb259a2d9c5ae87dd0cbe461c35f831a80d32b8c59991a5110221cc4448829110a21940c789c304463f4c0de8b4f0b1a03245b3806916060d1c17592cd05262d740ab8a9d1dd101a68d2888110e62b8c4448829031e088c0dc8133101e26044c1801b1d1e0ab417484e906fa0dec3a2806885271f741a383a729f21cec5ad87950f1e1be4065ce81047503260c793210ab60ba416740698fb64d0490180f30192032c149806911210b3e7478b0283f72d8c6968b3313860d4c0fd8ab915c6007c1b88a1307661da48eb41fb86a609cc5b189c309d234b459987db044626044c182cf078a2a6c57183b123aa221444488bf10ca20a400f960d14260e3458191cd22a20d1c032806900ce07dc0fd80c9037204c40998ba90fde15742b3883716b60cb418f8252878b4a5437f435396c634b459987db1386088c52e8a0b0c12198c0358ab9169e4aec1238353080106061b58adf03010f0602e915c874b1e6c3d1868c84af1fc4306421b846e095a0abc45302ad07d631390c7295259920abc15703e908662a3821a83eb3f5c8478c23051255b46118289074a0f0403694dd09e207d425d848b093a129425082191b2a35841e2888f11364e4c5fe8d8084330f0403684f10976122ca6e84a507a2226c10c8e05272634bc6fc421987a2226c03694dd0782574c27884bb0916127425083d32ad255647f4845d1ea202049c9847308e23b54307856d0432151c7b243d380da53741e095d309e212ec245849d09423cb479a8081272611cc23895692ab23b24307856d0432151c79843d180da53741e095d309e207d424e84a50942223c1e883d32ad2132caac947d07fa3c5c1db93e503d50ff61f28b910e950f4e22e8f7913223dc21e8ce0b08ba38021e0c49d078255a21e2cda31b3a26446c843c180da192ca6e84f10cb6127425284a109920f0403894f1172e4f9450285c313ca4afc50e928f055e4c921e0c3c100da13c4a6e92bb0b050f061418c2283eb07d45e843bf8b8e09843d043a586d6308a1cec05703450cf69f5956882a30174112815120fa01cc5d0432186e2159c65a431f8de217cc2a242f5879e455a10ec05d271105be11286571882599410e849509324d9a0abc157044a05bc0d386550cb20c7c25284a105e90c7e0d3816f02ae089432a86592ada12ac25382f5926607920abc65505ea1a4c0ab42f585ea1a440abc1572ad90bd634e81a705ea0c7c32c83b6863f127495f41b7a1aa19d40a38123036d0bd632c83e484d309a402c8526853f56bcab541f580b613243084089811207d4a0f836b223507d6044836b23d105660018a6a81633b4c70482af1e4502262828089016213ac3389230816308b420280b102b207d4044811d0bc653343308625067a258c4ee807305ea0a7c4f093852912195a17ad2491ba502c60fa808905ea55ac03681a7045a18a4613840d0f621ecc05882e30b9216a217ac1f501121964347822d081a1ec43d980b105c616a410691ad1ba6010433b42e3a70a44744c3429f9c3610fca4c41f5823a069cae941d780da1bfa044c06d0111056608e813b8bc648a208ec2c72651027e08e852d1e69013640e813b0062334c02685251dea00c440e8cd305c604ec2988137022a013429d8eff1df23bdca2d86af0b9e179c2cd937e809b0a7c018881d026e045409d852505c621f404f804d02b2062c3ae819f03ae1ac41ce41d79fd64a04a0582ad06ea0f120acc04d013e1ac414f8031103a04dc08a85e703161b9483782430ee21f34237800f2b024772026c09f053e00c440e8137001204ec2928531100a0564940804d055a491470f4159813e1ac414f8031103a04dc08a945b05ea179c0c581d70dca056483790b903ea420a17ac6b12502179c9ba8cd50dca) (q (ReplayFast.packedGroup 6 0x112452793e30dc6055460081850a8e336c5718a9b2c1250447858645023216ea052d3772b6900e601c822500ba13bc003862901e202ec05282fc817706640b180330ced029602e822502a60614277862901e2083c05d8093014a355c42f856908ee40da107c2250fc6007c08086e902a6230a078c0bb000e00e4078820f09de024c03887e30c52309c11280c30fee0504716837926aa437cab984b681e302ec0038039041e069c52080c3218615a416140bb8072089402e80bb01e2069c520815321861f22107d257041d03c602e82250072001c2778c5501e2058e1149609041d03c605d84ef0c52089402e809321ae0bf40a980a5030a1a6427585230ad102ee27786290fc6007c05d940b05a102ee05d937700ba28ec01b89b1049502ee27782250fc6007c02e8256816f024c2604039844a01742778163016e00e42d0859d01e202ec3f1801f04af4d34314825705a340bc37440bb82d213bc314822500ba1b8c1eb82572a4a2f9c18080bb0b8e1ad42b8425783b600dc21140f189de19c427586ea8073024c277825701e219c4ae88033007212e2078c02109de309c0038c7326ee03c212bc4ef184e4ddc275913701e3024c061814125cd02de02e80b701e24ddc6ba8ae281e32b8c2ce80b700ba13bc314937719b60fbc28940b780ba019400381630aba29f40a48225018658240d3816909de18a404986bf26aa2b8ca0586e30fc6159c5d384c11c5a03c451d83f10b1a167405b416389de309c02e803710310566b3c86712a8e0b44247830e828b0bc427593e31362024c998892905e2138497b80a1034e05ec0b4855d09de01942b4937702c650a43e695b5269a28bca9b82cd073610dc1878c450b3a031c0e386d1044603dc406888707fe1f5473040b7816e071c3689531044603dc8e98979100e1e7c5ac8b1716e502de0e3834d162226cc57a8b0b04460e8c24140a1a85a17a42de89b101264cc449481a70142001c54280b7270e467205bc9b101264cc449480a1285a17a4a178175000e069c5428cdb15350286a178378800f024c1568e7304ae02840ba8007016e10c4156809321e6391401b914108564ddc7bc8efb173e3cda050c39d014201cc00380b7086226c41568093228243cc759870f08563bec1918b0e814326c41ce80932662069c4fb40079362114c1db80a1028a0e7403981590142114c05b843113620ab4178842b000e01740b0816d204e116e0db955a88575164122400781264ddc600957724ca10ac2128459111e3dbc77b80071d5d05661db8453016e10c44d8839d055a024c22d871102b24854998892904de017460483db0f6e251222dc4530862024c91640a1876e114c218839d012605d4050826fa45a30cc72c412f9dfa37ec1598ec28143114c049937702ea05ec0b483b7016e26c41ce82ad176225ac0d391cb0142083402880372802008c09785690a8e38e4619826e876f114c1bcc0931a65095e4d880932a7d02de01b9657055a095c02e8175249a02dc1bc425788620ab412b81510479095e12b8453016f37fc1568093016e0eda229c2ad285d095e156942f2cae10c44d8839d01261a0460080031e2e3c94753926520623ca42f784250e22095a218c2ad01a90e7615680d507390b461689546873b024c9348431055a0e7481395b48893188c04996472aca13aca9e93da88630ab401b91b105e1108e0e68676877f5974178439d8126035489f40f19aea4eb4078436f8fc64a821a0c8ff25062fe219fc0372b9d0846141821086071d045f142d387da0b4a17dd3772b6d098695d86fe84bf4a6c8d040d1a922098412f815f0e0a3a0c861805d044a0f040c28073188a00847db84cd01a204b456f80872c910be694b843b0bf224a2178c0930d310b8606682e10846214c192890a81271964049429f80ba18820a0c05d2965024e0a084e10126423caa341418cb249f422d814082df1dbc2d74141812655a2059c15706de4bf2049c65923d2024c0ab90632809024e32a816f02ae19c404993eb016617f427581410c3e19648c992970a9a24c402b80731f761b8c00e86bd12560bec95a938e833b0674482412b8a2a04ac48241f589c615341ce40b381260bc49f5409382ae07d414585e3053e49240fa8157053e01040b785fd28fa018433882bd01663fc4054834105f21a4c0b88092853f1964275908f02ae0a7c6ff816f0bfa51f432a8dbd22ba0eda14fc5e302de4a5c2a689310bfa19c432a81570c8e13ac8c9861f24624bec7f8940102821b8c35e41f582ae07d4a3483590bc24d5c24884eb182259920fac16f02ae215477292bb0a9e10c457e833f09d6483495a82f7232505be32c8157053e055c2248a4f03ea13ac0b741f5a52e0bc20b7c1570892293c32c825903ea05bc1df90b72186486435d85e30ba21894b32820d24860c0a224c16f0cb20bc42fe929720c64e3c7f880e90c4e13acb3292b5012a13ac974861f225a055c3289193297614241ca8adf22390bc60ab8659280908ae93c92d682df0bc411586232462015c0ab85e3058e492430f88e31ba608040b783e48457055c11542f185e2597422442f185e2055c32c956a85e3055c1788d5a8893055c14582c724f911160ab828a887f26cc2748b0c886f50841ef40b98d621b6c05c443585722682219d11b06b1084e8fe8297041a084c74691fa83ff) (ReplayFast.packedGroup 6 0x4ddc05c85e70286084c94187c48287556c94e93848173025c0b68161278102d60b689b1000652f40a14097816a34b40b0803700da05b41008dd3226600eca5e94150e6a01bc9d081f1267606842e380b9044a311457b8819012e4ddc12582e32a8d068605a816d297a01bc9bb80370e6a07c49d085e7136201b4101954f0341080ea0a933b0e6a179c89984432a8e17449d784f082db01b40b640b580da02d40b6c2892bf6106a0a7c15700964cc41a140b59362000c05a814326ee05b20a1c251028502d69bb814f00da1bfc0b08201045a26c46e980b505ca08ac15c820300760e6c8f082570bce4d3456f937d0dc9095e036870f2aee0bac59b8ab916c627143ed87692bc908aea17908f0e1e55dc5b240b58f82053c101822b0ab2529405a414f82c2374c1008657029e08ae36f8396829f00dc0368161030a08046e98657029e303c01d822b0dfe091415c91e0845b00ec0b08dd3040200dc03681a7045a061432b840d029e303c3d9822b048a098c01b806d02c2374c0d3822d0402195c0c28c0f081a1ecc05a824ba3ee0bba115c5bd05c60bbc25f416d80e6556a0b0d37702ea05b402e8161006e116c1654229a6ee08a40ba82ca845326c4036833f05e2098437f80210512015c01b88f326524ddc11485a71672028c1128abb1f6e2b5439884ad018613543d481830456007c49687e92bce0c14952422b830626d427480bf07722df2114c06d067e0a24226802126524ddc10acb390b4d084e3578cf8810b44a4447802f0bae104411982b3199a1c043008084841f010410a41fb8c2a223c449889b11ce11d4851856b16c104f609e90b31fed076e29b93bc83a71c443b085b4836f11243bb41afa90e423c2f394f10df9058e0b1819189460bc20c4d45b2acd058e0498163239505e61c18f911f1a11446d241638126352ca1289fa81eb024c3408c010e063d0caae80f51ace4b7c014875082ab1b1437685612769049e79c87631e750436049933081a31e9c0fd40c9a0d2122c13440af812616a2045c06d007a0b1488985c100764454a3b8b2728ba0dac3fd8944810b1a0c0aa4053aad255b40c49558807701b401d80531c660b1488a91130b8216fc847936d01aa00f4a128f1314423c0c0188085057e02bc04588f7111e226c06486aa815f3b147818a211e2a3c4c71981a900e207841e495f70a2e3ba438082ff25320a3a042c053058a423c3a583752b1601b401d80531c660b148478f030822509478a936d1e263c4488a8c01050a3a9411885ef08aa0084251848d1e1e3c1c22c85010c2a3c34785885d1dd2021c1be4053858a444c2e09115211e01b401e9477021a0a140298071018a2c9ca2e8085015e2514180890511e6556a057c50500a70b140869115050a444c2e085bf00da00f4a1280531a0616dc0c88363057e55840624053821a0b14889936d00da00ec06a803d284a014c1f280c501b2021c387871b02f1014ea1282c500da00ec84780530042128cad0936d007a445406a80af10322d8c2b480d1035e058c10586390665014e162810d00a64454142908f00da00f401d9425024e0784ad081b7015e008c1158a60836f0b14847936d021a049c0f0942500da00ecad080d503b5049e27082c5222a0a1488985c126da035401e942500da0f94062945d07c603644d5963d0f821ecc3dd951f1759043616291130b82423c9b6806d007a51dc01d80d5284a049c0db83e5018a022c04281d3094600840ed9577223e08b4086420b9c8e30cc7bd41db95c62d8c696837b16ca1a142cc41d387ca56844e38d2d0bee0f4c0e941b7815e01b401e803b28c1058e5838ae706962daa093c2c522261704847936d00da00f401d80d5284a01c4062808b28ba058c0108071024e2c9c60084a305ba568428981af03a630cc0db8f3a83a728d45b241b780621094447889b18663b647a99529270506be1bd8ae282c701c40938b270a26447c3f98b6315c61a141bd41598462164a0aac63704b505368ec89a3054a4aba0a4c223078905162a393ed0af62442096c00314d1048e09182da824301b449f40eb80e6556c039921502d2024c99895172bce56d205dc093096e2954285915a80e701cc527809b89d60bc2039c2f109d6434c05d94510bf2171c2e293e30c4601cc0379215007213bc04991cb25ee50b404d8f01163a30eca258be9072a048407540bb89d651442fc85c70b8a4f8c0aa90d30892188c039806f242a001c01c84ef01262a140a692f7069e405c04d80bb01d605d40b681b681d7024c97b90630c460534a2885f927c60554224807301d606bc8548213041a374ca08959281d7405c04992f70bf20554039806f242a00e42778e9921b224142ab90dd072a076ca5340bb81262d2c083409b87be0ae461d821307322eb4180812d01d6241455640398136112401c92150176579c04d803900e6054c5278c4305e1026e05d803900de13bc0398fb7000e4854112805d012605640a28c73004217340e98a8502a6097c0c284851082167404d4145807202ec0378073242a089402e809301861a640a480a310825824998858d0b3a126c0b18169057226c4a8b90db2bce252c0a24163844a01746e993db258a082c389852e82b300e4275815881770bc405d80f18186035205dc03900de01cc112805d09d64ddc71980070352024c42085a1014a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c026400580f6025c0289377000202d40b089b101f2001429b80090b86007625b810b13aa1542004c537006e4e8400e8ed51bf206cc085800900f9007601b9141055a14dc2088233003a382c6fb8e0d0bae0c742f78617111e224c41988e70d4219043ae9618803b14dc0d9807f285601f47bb400581f201ec0368037012e05ec028806f26ee00040b09265108202d42f3800d136237cc7228e471c4a175c2f7800522824e841568e2f176e1a8402381fd049e1b9c37285cf0bd608ec00e81d0808f185c47b883f11260dd44738bc8800b0144139816126ee000493289b11c4a01ec72280f91c8e115401085d71be6104401b809702f601bc42080b50bce170c25b8e3513aa1d9c15a8adf0f6a279408a8e2f0c6204e447b8047111e001467a819d156603fa09cc06d03fa17ac357807903a20eac8ad40f980f600dc04b805100de4ddc0008161108202d426d85c310b203e471a8df31c8a38bc2eb82af00fe2794023812b8cbe54d40fe40f9812e01440b08001016a136c2e1803700de01ec4208537142501f62eb8453008d01ee01b805100de4ddc0008161108202d479a816100a238dc70081b31e6e4994006809702d200dc03e807b022a046408b83671e62361c776407da74207c47648f3924da211408887b480f7058471b8e010366025c0bf8f0324ca3c5c18981371026205c40a8835100221ac3e580511d92058471b809702fe3c0c78b83131e6e26c475485ef1c020034139806d285e0e244f6899b055a0af43028223171a3ce41ad800500fa01ec341832505a6094a000c0b526ee0144037809702fe058401b89b100da0264a128087089a2b7c03b945d022a0ab416480f900023cdc71b8ec91d523ce479a90ff24da08cc30b85ef036a0c4c3b389f5125e433c92e8ddd0d4224a417f89eb06ee3bb2000c09700da021c01b805102c205fc05a9425089a01dc16482ad15be0454a2e85e726ee05ec4d88411025638d47228e2f1c8e3894721876724da08cc30b85ef219e311c35088e511d2425444b800103fa1b9c37287dd064241343ca40018c2e391403688f708aa00040108e39052a23cc27884cb06ee531c718412ba84a03e4018812b027204f40da8ec71e4a3c9c666926d063a41144478893091a226c4738f1b103e311a09ec0311e463dc4189813c827304d429b81fd1d622f4c6c386b71df20e4451c412b821614dc0fe8f231b0e1adc189839113d5042e01881392166225418e88f71eed03e67198f0f1e223c0c336853700621fd418e40b5812e02d40b093772b4205fc01d936d0f2e00ec72b827681b338e46c4909e81734e1c26585c7120a010c09540b582c24ddc02895a11362025c006803700da01bc420817f2bb601a45308e331e1e37f40d98a1280ef01b404380c4805b49a413790f2801b025c02891f30fc205ec98986e3006e01448848553012e05fc01d89b123e61ec4494817b262648541fb827302c201b403b80d9005a02e418b80b50dfe0c2c6f98a351c8a082c7178e2520f643742ea82330c2e01fc2f781151c7e082420b86a310d2211c418835d049a00349bb92648173025c0bf8f11012e05fc0b08e3300a2485401b91090aa603649bb89b11e0642ec447802d23e61ec449480b506163a947898ec521ba17bc1048f0a816b0ae4215830a805b00dc02891090aa6025c0bf89b123e61ec44948161005a02d41e382fd022a02e402889b1012e05fc88480370aa600b405a91f30f6224a41e382fd022a05ec989816126ee2bc43888a3502163cda05ac09702fe26c402891f30f6224a486e817b26262bc401b91090aa600ec0b0908f0a8210ac1ba911f230a0c6c53e402d80ee4ddc028921500da3f2404b817b26262bc40bf91090076058401b89b1016a1c440168e8b1caa37d47158e9f1cf213c426584c7046a00bc25d907b1d0a3a2408a80f8805b1c440168b9f1f2a13c44d6810a805b379470a8ebd1f22407c27884cb098e00b411881170976400480280f9809e0fca05ac09702fe05849bb8e331dd256f47814077812e05fc0289109136247cc3d889290fc205ec989921502d205844828c450f6e53fc1f1878d01b201dc08a830b15e202d405cd3771c66042c78140b58e223acc5b48efa80ef014490a809702fe05ec0b48c45221247cc3f089050f6e0f8c3c680d913621ec449494ff02c2060418580512212025c0b48c4523e61f8403689050f6e0f8c15c817f02f61e343d787b313aa18cc11c89b10f6224a4a7f921500ee17442019387050d01de02891f30fc2025c0b48c45136201b448292151f9205ec9898af102fe44243db83e30f1a00ec3d889290aba01942ff842900ee119c3028aee80ef15749bb84b3113a22ec21484f1044e54ba028c09702fe058402881e301f228ea028c9b1000600dc12185c1269a01dc028809702f601b419f93eb02d205fc4d880b9016a056c494938b18ba103c1dd82fa8173446c0d540b5806e090c2e0911b269a025c0b0806d14820ff488f8348812f025c0b0806d02da374c05c94150e6a179c0d086ff0402526c05a822909b902d6036816102da374c05a806f0172505439a85e7028650bc0d080970dfe080c4d882e50426137c3709384842744cc246848b08fa130c1668adf088613e2101c5c5087611ea100ce9b2aca11ea0d0c0932675050e0b680b90e6a32d41b992ac8173) (ReplayFast.packedGroup 6 0x127425284a109c2042432f87e90cba1934076815712ce02cc0b48af1061e02c409c8009233905a6250865f021205a45bf8c8702ae3c3c78a82c70eca3c020b4c49d094a122c250865f02120ab40ab81690d961b24363834f1e0637f47838f0f058e020463a8f0082d304240ab8c871e2904e60ab812b02724e3a076d3eb0212024c0ab81d70c9a197432f87e902c212740768a412ad2567c91584c90bfa1a7a076c1090126055c0764161a7d604a2084c16102120af488d93eb0f0e55a20b0c2c702124fcc1648093073e008425085c310ea276a084c10902b74ddc002956c8213024c0ab814309421274084815b025624c428e804682b7042424e84a102ae0b1c002865f16563d0caaf84090eca0c545794151800a55a2084c49d02ae00140a1812b021255a20a1c00504a90326956929680db01b4064413d8cfa53d209cc1570256073c94b412b800a0a2a036c67d01d201b2072c0e51c8904561218a7f09f2004414e4111800a193a085c09327fe1304135402380ba3284011811f2a0d03fe1ab8607129a1e9c8c540fb8dba0a4caa78dd881cb53bc0104037844600da057c1c901c901b603680ae81f301b45a840eb80da0982071c06d1cd103660368782818b01b497840bb80da10fa05cc06d0d8102d6036949c816301b431a40a380da1462050c06d0441025e0368c54810f01b46e4407f80da248203ec06d096101ee03689c280f301b4a2e407780da1072039c06d0ced01be036950080d301b49d2405180da26ba026c06d139d010e03689cc807301b44cf403780da2672016c06d13a100761f481fe801b1f8c5c74005807200b400e809726ee00340bf8161136201b437f800509c2576c2b486e3044e551ca0e938709d900160368051003a00040108489005a00e400687e91362098437f800500de025c0b4817b02c200dc2b480430b46028c622804d057210ac2a4822e809b014404b802d000200dc037801d00da1bfc0108489007215a402185a3000a05840d4817f0dc626c4aed84a126ee0034af38a211895010e0b48043120a132c83d8507189a162a01cc02d003a0004028806f012e05a40b0803700da1bfc01c823900e60084026818b0dce1ab435785ad188a0d4a026c051003a025c0008073004212244d891dd005a00149bb800d02fe058402681510b46134c20f8068809b025c0009377003a01b4028807300421284600817f205e340c244803904721bfc4d8856702c20014932806f006e0ae402386331442152c0e2911f0172137c433907b0ba20454350804c80e700e4028801d00da025c37f802d000a4ddc006816902fe138403982c7140e551c25984d1188900e60288097005a00149bb800d02fe50bc01c85b700e7054410a403980a2007404b8001004212242b3802d000a4ddc006817f02c200e40a885a3161203ec034d031008d00e604b817f1a06000400e806d00a2008425093771802122437f89b104c2159c0b0800524ca00b4006806f02d205ec01b91a3008e2414510854b038a447c265907b022a00e428687bd0d421c74026c0d91d523cac7968ee1082500e637f922707c900b600e809700024ddc0b080390b3600b42b380e30f8247ac02387dd1172447a023c06d00d100b604b8039136201b400e8001008e13c495d807302fe576c25084e1001a0014038855d02c200dc016804c80e705a40bd8264809b01b45538221150a0c7a023c097000205fc12089b1012e01449bb801d000a00e4010816902f605fc0b0803700da1bfc95d818309661ae48638adf24ea49a472c811522823624916402da28200b201cc051000a007404b800126ee00340bf89b100da0ab401c84f10976128424495db008e1d74af38dfd1e063c4c3698f06808f08e43ee80471a060fd46dd902f159d011e3ee92bb04ea3a040f6403980a208e404b800126ee01bc4d88039079e1e2c3bc87852a8e05ec0bf88f303ea068c46985471712414201cc0510472001404b800126ee01bc0b4817b02fe00dc4d8865f0b3612cc35c82cd2bb62b7c318940f25762f141558679044e436417a874f0ad21f341604005803a025c000937700a205fc0b08037136201b4251803900e201dca2e823905920b1424b800505be008472b85a7283a402418383131c6100e604b806d010e00042519377006e00e406281e10452551a01cc00109464ddcaa382c50002128c114401d812e4ddc006805102fe26c4049933100e624a401c88fb003900e6028809702fe0bc404992f7007200049bb806f006e03ac699837306a500263028706800b47944944001801a014404b817f02c226c4000809301420bc49988073047224a40048005015a127c00ed5e7233900262138e38800b014404b817f000201cc0499331000a00247878f711e6a0dbc9aa83d08013025c0288001012605fc039800513624cc464e80a10472001c0b0803726ee024c97b868100de05a470192651e6e3ce40d9926d0b723b2405d8366800b1084adc8e030a6e06cc00e400180a201bc04b817f02c200dc9bb80b50002210403d80051e1e3dc472180471ee6136c42c85c3001202c444c89e502560c72023c16100a200147b8809702fe3c3c03d803702f601bc9bb8001108202d400684550042011c0fe80792b71011e2eb8e091c860c7444c889311ce00248a093a1055a3b4c41f8111188d002672185c31e46)) (q (ReplayFast.packedGroup 6 0x242447a80330c1600e4028804301fe00b201cc0bf00d6088c2cb8400806717d41fd888711ea2dec02683b114164f4c035822315821db45ab400b80020d140058071261e0e7c5348a6b017e2c1401c8a3b22be088c068400b800229a40048071001616dc4eb83b31e4d002e03883450186007c5368a3b149a0ea43a08a5d0d9a071c3ad858d0b1e05045334001813601a4000803303c20d1402e81a70b1a01842d0859d07360154010849b24ca1b8c00281cd0d020024112844f02065564ab4877d001653f48318e1d1d1a171c001911f016a2c145718b6506ca0c4436383011dda3bf4097947480d300041a2805d034e163403085a10b3a00cc1cd80550042126c371800503c2073400482250352287422781032ab255a400590631c3a000c88f8b0515c60d9418882b918423bb477e94091de901860008033039a0024112837100c2309403984c10e2e01ba030c0092a76000401981cd044a0da41b8805d0012130445187e31c5a01848f7855d0ace000c45640618fc60004716803326ee07340ec877d10e24e5c6ec403380ba0d1411280330fc601c49bb8061015a373c0cd8005224e159c7168c5923390186000803326ee1f8c1b88009044a0174030809711aa373c0cd869480c300840198369003e08943f1810100024ddc038858d00ba069c1a287170f3a021c07c859d076a01a46c7873f0eb61afc22b82d4806700041a2803305e2126c8ce40558f3a03140438069263a03e2019c0010322018402580010b421b8c02e82251b9e4c2c9d8803326ee00042d0805d034e039c2ce806d085e01540bf807b00ee297202ac15300ba449c02b95a500a901b648185128067001402e8dcf00c2000400491270ad2151c6a380010b42089402e804b2762054c371800900da00cc197838f18ba171c2e585c12152045203bc06b1b1d01b600085a10dc601745788ae31476182c749406180021684371805d034e1a04004822503520d941df8061055a45940618699259e4c2c8cd946d059a126c27590a915be0bf43d282ab043200cc307810300da35f47c7811702320caa036cc01005204dc40b90b311ce225431e8dc51e72499c85d8a7680c30d9400081a703221684371822500ba373c985919b28da065c0738adf05fa07bc7928d8f0ad2118c2a38021093600cc2178ae280b72aec56a4055844a4eec31f843b0b8e043a019c38b29c20b52000c05d000207ac0b188750065000602a805d0d020024112805b055a0f6406181e506764d9c0ca81970002029c1b28371188a1a64141823713721b8c9bb805d044a07940ca82fd032e0504004806d098646ac98b860f0a8e2efc5718c01143a49940818fe9299e01841a8406d801212da000c05d00b6030c19d81b900ba089402d80c303ca050419d806d00020cc42e5809b001255ccaf5400180b60ae403b806d0a7e0da402e800102fe089402d80c303ca05041ec8009223612dcab993a301e901de036805d00b6030c19d86712b0e0da402e80c326ce51a40a7406d8002016c061804b0e5a159c112805d06760504389851f02162972000c05b0186000410e40618c7a1774474405b80aa069c3a5405580ba08940cc81e703ca0f3406a4033834e00cc1cd80e7039500ce019805d034e0f74112819901aa0792019c05d03d6341c8b6805502fe00cc62293770241015602e81eb1e4a363c22e8463114d00de1f6832706520b3a00ac077006e02e2004c0050012015400a809300b6177ca6683bd0f9a055c09d405b80124f9402d80210126128400a93772b42011a02dc00509c204a200ac05b002a002404980552ba653f40748157040a018409585e3000a4924aee401580b6002402a809302ae0054095906300da02243f4808102ae04ac04994710bc627f409c40818bc6024c33094cd24c501b6002809300b6055c00a812b252e153400480550bc62ff40ea92491fe2263c3f440158012015404989dd2ba60054030c00900aa024c02d946900060e7c01084a509161284534937703ae055c9f5829f07623fa450e95bb007205348ed8ed5145602744e9405b80b6008424e815080b7138407e4055800a291404981d702ae0154095805b0482192c32d806d00e2002494b85fd24d62b142e8806109c628140408403074224c4a1e40818c96196c0ab805502564a5c562800900e2090402d809303ae018450285fd2976056c252849d0a3a49242e18e5713dd01860ab812b0bfa1744030929701261ecc545813d21860bdc8a783da80b7196c004809302ae1e2406b84c50d62075c33e805b085a02a2036c05502ae1f74095865b0c9616140b794ac80ab0024049815703ae01548c88f6d0db61dbc295805a80ab024c004864b0cb6075c038815700da000c02a91c70102008424e833d099217f493584e3140a4fac91585d10fc20bdca8992be810313840b0406d812600240eb839f14d229ac010849d094a122c25d81570482024c1d8833d1e22320479b8f711ea2382c26480810c223de44c8888f113611cc30c861b0719015657e806c8013055c08e81090126055c326865d0cbe00240108a0100aa579c9158d1f02ae0b1c1078e5680ab4ddc0ab80051b65002604981d700120af48de40098126197432681d70212050c0ab80090f8219e433f8055245652ecab3405582ae03b404980090256193433f849d29ea0154ab440098126) (q (ReplayFast.packedGroup 6 0x29c9bb81732ab1029e9bb9576809f027c053817f02ee4ddc0278007008e04d408140a7813e1c9c1a2856726ee01143ee919d014e1de44ef86710d4d029e006806129a9027e0068379001a029c00482dd26ee16343ee87330dea34ec04f8007009e159c0388047026a02a41a38e33015605d4aa7955e8153001c02780450736027c023813501762c343ed81f312b22a0c0c783cf15e9029e0068734813f1f7404f8087810e13a48578b42813f001c0278b33026a159c59d8071002a15740048045073600343ee809f1c962a4c00d858d013a2be40df8825104e22fc4068337241e484491f8b3f08522cc455a92ff016e028a04fc007009e2ccc2b38b3b00e200540048045001a1f741e78b1b088e461c59f404f80e2027c4f28015141201c4022839b009e218c44091d507f2286c1a29448809f01c4003800d009e0d141a38d3b13f1013e0388567142e01141e789ff000e00241cd800d0fba0fe4a7c888113f221cc74782e921c6013a04fc071002a001c2ae8009008a0e6c00687dd055a28242b3801b1426285c4fc834707f2221445f8337009f461c50c400780e2027c02789f10fba02a4004800d055a01c4725858d002a01141cd80a715de058c0288adb013a439c44483f9068a001c7719377036e359a053c05115b61f6c0f9404f8a86069c50080450796027c038855d073600344f8805112a2253c5698a3b15de087c04e818f00d618244088abf01e604c440588071012203c44f883b10e6208c47c846908ce06f41d280310bca23dc1bf89a5111e0a4408b827d009e1faa04fc09f14fa01c4004800d0fba27c405480a70b1a1e3c3a68aed0b222b8a054c4e1140244e43ce40a7801200343ee80a7230e2bb2053ca3b008a0f3c56983d515b6014403889f1002a00241cd800d0e8e02a42ba80a70ef202bc4cb880d110e254c16e40af95b60144022839b15c202bc5778a0b0c121f6c0a48e5f0df6554a057c7dd215d02a6028806b118a2324406887b132e22348f88ae125862aba053ca3b008a0f54028806b079e2b4c56d807113e200541cd857508d6029c43c8873101e22044cb80f723ae2b84063848115dd029e02283cf15a652e4279857508d60034004960b00e227c40c78a3b07aa2b6c028801507361f748f8828d014e2b84af1899715de202440680211046221c24d80b703760fe45718131068a160471340a794762b6c0288bb900422abc50584eb15dd027e53e800d0012027c1b882dc813f027c02287dd0ef2231c09587c326ee001415c8ff12ad1027e0068371205d025e93a8e590a7648b2044c01501e644ec04e8e2d142101565718ac915da0cdc5744045808a00340048d1700c24ddc2b3805502ee340a02ac579008d01160068009293e345a006d3770dba01141218005001a01545d4800d0dba01141218005012e1b6c3ee87230e9202243ca85af0889022600680970dba0154022824301120c8482681fc80ab1b740228243012e01c43ee8147023e0dc4004879522660154488400d8dba01141228243000a1b6c03887dd033e1dcc00690d506e204ac74793b90cf634c43e691ac801b1b7402294250f12090c0068005012e022436d809f0476032c33d8ba90e5a53cc0ee409f8e46027a022c005008201143918725030d011605380cb0f1200f4022800d012e2b9425c40a78012025c02280410112004c36d87dd0f2a1d3428981fc813300145d440978db61b7404b8b411c36075a04bc7710f9a1cac04c807126ee435400287710fba138c37c86f70f9a1cac07d83a6811302243ee80971a5a1f0c57180a716660d1c58140a780e2029c86a80890fba025c39584e30df21f340d193650881029e04480970e561f3404cc005030d025e36d86dd1682011a006c6db0dba0032044c061008d0036049800c81030ebc181407b8572500203bc05d22dd01ce04993ee80df024c267406d81264682034c0930d2d018604992f680b708c40d64055951e07e2026c2b30b71010e23084e28073179c558403381262952016c7e31a69002e038855d00020d1402e80390086002c01684e115ca127c24381eb073600cc026805d044a07940f5836529fe06641ee84bb0dc605fc00481a9055a562415c80df28de1ffc44d805527264f2476b40559ea638ec1888ef0809b2bc457795150e3e0fec56d402d801600b4061908e805b00040bf80390016010c3718009044a01740f581e503320f740108a0122360ae41b294ff017600b402694cf08c60adc5bd402d805a13a45be404d8d8e344cac48da31ef6245476c400b801600e40bf816b00020024112805d2ada2b9402681eb03ca0cec25b819909860f7410d828320b50136000817f2ada2b941a280c3233a132c057804d0ef9002e00580030072010c0bf816b068a0174ab6919d09c224c4225803303fa2e449334043868a0da41b89377001603048ce4039a6ee041401c872f00024ddc00f8bf702fe05ac1a28ae50b3a015201cc03902fe04a201cc16b00021384572849b007200cc02181d909964fc202ac05d233a132c2648b8b03b2447c93392be808706340bf800106e201746e7802115ca126c2b48043009b039c95f404380ba4ec40bf816b0506057410d4039873600041a2822500ba02fc506801f0332466c2fa81e7013200e42fd805a807301441da802c8067002c0008345017e17d41fd8885110e) (ReplayFast.packedGroup 6 0x30c02680390592005c01e84a90b46128c88f80210af6000488f95772062361c58e910926520bb4121877d038616f43428e170259013616280c305762a3cae082992062447c35b9162805b00840008b63005a2b8a025c391121d00e635b911f0952147a017c25d0ba100b600b84e10d0a419ca5880e48047101c37187e118f1006689286e4802f4ddc00283511eed000600b8001068a0bc427590631856467200bc1a7000a0064016806d002e001401c8001005e024c3d787b30fbe0f941ef804b052e47f4043805901c20104011404b800a012a01cc039009a077cadf404b803200b60009469223655a2000c019000200142194001807200640258017000a446c00082b921b60bc400184eb2ad255641b6853f0a8e05dc52e911f033e1b8a000c01922360014049823d001e00043f38e2d0afe55a2000c019047a004c007823f0b824a0488d80050072012c00b809300020f941ed87df230e1d3c71688d30a264c342b48dd8802f001400c911b2ad2005c020800f00b60bc427580192236001401c90630872405c00c81030006113c95f83191475005e02d804f05e213ac00c911b000a00bc0498243047a16f42e080170fce01841b69063149e53f40af802d0006249c037877d077636fa00bc019047a01b412185c10b7a013c17884eb2236017c00b806101c6293c29f80a90efa00bc049892680c3006488d815080bf006412185bd2696016c17884eb22360014049826d08720d646ec8b2b0812102c0bb8a0315e5016e56887df05e213ac00c911b000a00e401785e72696003c0088013128601cc469859b1bb2093c0c4404f809e1384178404f807200640258dff14820084275800522360d64831955e8073069c3f1803900d10136002807a807319cc00c911b000a00e42f3902f009a000c2be9568809b00e42f380050032446c340807f147600542278a6d0d9a297201cc0050032446c121800f0df900be00281a702c60064178849f005e128c2758b39237200646c78f250812370422e90631b722632017c001003200bc2f6835928d255a2017ca8f0032304410b91be8033006407882f10032127c2518005151e0bc400c80ad02c6018406a82c505764afc90a804e803300149bb801900c20bc427595692ab23a34772854720c642a4106809505e24ddc00284eb2ad2418c0958019255602dc85494fd202e113c772853d2ab2151c049802f06a228740bb810324ca447c01c845d11ee2f6c6cc40339e5a11746ca4019a6ee001400c805b05e255a40478093005e0d44aac8a1d09123fa4936805f0d0205dc3be810324ca06cc026932500664e6202dc2a905e1006600295590126006425b40399b223cc479684170d46046402d82831d51006602f82f102a20064002921506ca00041b881770b4615a42698547083e1d641ef92be8033024c017800505e205441a88a1d0aba49b402f8345021a0184340875d00e21f7c7de85b1103619c48308ddb011a12dc2cd94fd001e005c00c90d50a7a040c932836502fa0dc43be8b83010a06bc8888039055a4afc35085b3036223941c288b11e5a13fc7a540858206069c049802f06a22b44227911f29fe0e1c5718b6507ce4c9404280bc80bf001414582f12cba017a019c1a5091200ca04ad40f0912161a03dc00100de2aec14f406f80020f02017c09b005e04ac831805f800a2912017d377005e03540308681005e0bc4056848d09d6128c06182ad02c6024c0028a8f05760b147928f37009e01bc02f8f511b3e39147f486150056076a027cb1d072644644ad402f9e6e024c04a84b309d6013c0029559005e01ec0bb8e9304321c0c29d8b2a80f7025402780052ab200bc0bb86a52b9500be00282ad01261a040178e231c3256146b4402f81261a047bb802f055a4f7ca3a88f7199a1d744498ee717ee239c15c903f21923c92027c093012a01ec705802f0d023ddc7a8804f27bd01ee0558e0b005e1a040498095096613ac25b8f771ea24a1430a80051e4a5564ab48177272a39147bc81c3173e18ec77d875d18420d7c03d40ab9c16024c0558681005e3ddc76a8ccd009f0014aac804f02ee070a04ac09b012a02bc34082f10912382c79b8f71005e0a24aac80b301623b52059c2f109123dc479b82ad0d020184aac82b91e4a01cc3b394750a6a2fdc7bc409585120bc42448f711e6e02bc34095592ad202c476a940f012a431c42187548163382c4af81771cfd02be0498f768157024c87940a9aab65144aac408f811e038a053c0051b19027e13985aa813b08d4354882e81130e0452c82a328b208fc954874a810f19cc14b91fd000a436c1668c110422018421a404f809e1b8c0d781a0809f06bc7de401580e2022450487dd013e055c00691870fba02240438071013e0dc41b4804f02ae0d140068b3f14a22be403580150c1222ac7de8b42802b2b6c00a8045073600343ee80a70daa2a4c2c6809d21ce20f414040a787360f3c58d92cd10ee21e441d880f04fe44ec123824916624aec55a408980e2005404f834506e201141cd83f91112203c442886506d2013c0ab800d0fba029c21e8d45040e1384546858d015202ac4f88a1713f2276ca7c806b011227fc1f089e481570fe4444880f105202acabe80b71c5a0362055c4e100d6265c07b81f7221a1cf2054c3f91112203c52e899709d62d3a053c047001a)))) (q (q (ReplayFast.packedGroup 6 0x47cc57986e303d21ebc02094a31f8241fc1a98fca805f2bc4028804f00532b6c06d87aa804b4ddc02e804f00a234b456d80151316221445f80250aba159c0ba90d52abe0be4214952e804b01440278adb1316220c476833515c22bcc4f8844122661cd422f86bf098624e45769559006a015c0919502803b001c53e401395920144029801315e2007456d95e7044600fc3458ae30ebe055200ec01d09a600941e48c9a804b007456486f30fa6014c56983ad11de42443438a7c803b004c564814b0de614f41f5805109a627c4012801d019a033c5578ae10f3210a42b1920e804b01444f8821f15e21d7456d95e716720554571401d8fa60144029913d003a29f456983c71935007610f813e80272b240288047002603340678aaf15c21e64214855f241d004e02380130abe467a009c14b0de61f4c1f5805100a613cc9098ad30e820eb4150888111de424453e80130cd227c410f801c8027014449e8ada8023199406683ed006e0b82003c2ad000e2a3c0418011002605dc0b28171227e49a492494450b7e04ac04880851221004e0028007151e004409880290025006e54784b88027001cb2b8a8f0022005c01882b5257d004627b8007855a423c00382ad00260024a019281285e005cac5836b0022006c041800b00f5004600382ad002600249409403285e562c1b2836b010605f400893950e9632341f2877f0ee606bc8ce86cf0085001e00282ad211e020c081844f004a0024009919d009204a40b58017055a001c03a8fe90946004450e80230ad20ad426584c90a9a4afc3be947f0809001e00385690a8e28c2012c01314420124571401380120d14009803b005e0014012402f8026005c002803d055a4ddc0178d6d1b3e364409484a31b3a074c8a08da2805f004c00b82b1000a00f415680711daa09c401784a3025101c6009801705624ddc0028129094600bc03c845d1d9100be1a280768027004c0178031a6ee01fa017c017000a0ad4012d377257d006e71a82b51be5004e002802f0052020c1a2801326ee006c0e1911f012e2fac01280310516117422889311e5500c6156823e804b00946c8402f800a00a42f385e90022006c0e18c33089d00a600282ad005249340094029800a004404182ad068a00a49249445041e05940b8805d0b7e0a2c5d98085063648b4ab1812e80534ddc00281028037006c014910300620092014d3770052006c00b8011005e44a444c881d0dae117487980311df500be7058c331c1d00966c58b9f1b45006e9bb80111e6e49d479d80310e22558c77640138022020c15685e722824444847851b00260094017801b1b223cdc93a8e011c6e3cd47768309022e1b5c4098113113622c42288f2b15ae3cc463182f31e5a0dd48a3402f8e4207f200dc2ad211e040c0088017055a450401288f7113220742f3851b0dae362c22e8efa802334b400d82ad010601c482e85e70e521cb4a179281048a0a2c00882d90f9a1b3c317802f067101c6394800d0e5a0ab4a17914107ba004494083e503320a2c2f3818b1a8258643ab82d90d9d006e04182ad010e01c40228d2d0036001c9bb800500920f6c0bb8c09288a0f0c48889450c560a2a043cd2d000a005cb2b82ad00fe0ad42db92be810b0b5c1534083800a0ab4847955880ff001450e407d9b2204a4754848902b23cb203dc2ad143a037495f407380ca029a037c247000101b612c802280d3089402e81848003000407540478002011a030c001154d017e00080a280b70004232405980025812029c0011401013e0008aee809b12ec011404ba23601260008039000a040cab683170632562c95f8157002e30040259265143a01340188211009e36447648f371d5249d4024823300a61ffc47289251fd2075c25d8489002e51bc019813307e5014e2f7883504124f140778f30809f287418b958b02ae104485d888f113220140278d9f21e63acc76a804926d204cc544404fa176223c208801708ba4c946bf910304661c0430b85ef0d85013601c81030622533c17380bc8097001404591210b7a014a01cd377000a113a018c2b9011100b60008ae4804700040eb4019858a0aec016804b003201143ae80230592005c2f38a8f0dca1abc358804d095200e401884970db20ddc569830d1c6e0a6c71d404d951e00b42f3802300960b1402286e50d5e4ddc0fe404b805a0aec01e82c50096013406185a327c22c749a584070dc5013602584a9058a3c5c79284550319012e0168023151e4ddc1b981fc806300c476440399dda3bd42928e3080633b3c2928e2e80470b2400b80310046030c24b800116c61234010807d0d0a11e42fb8f70804700c401c82c9005a0aec01e82c500e2125c011403181860004018937700720b2401682bb007a0b1454784a303ae005c15684bb000a008c0c5804b0ece28540da810280470134011934a809b006458f403180024ddc5b182c9002e0aec54782ad00421a1406184af01ca3b547a88f37010600c40fd88f680734ddc00082c9002e0b1415d8ec70c2e2a3c71a82ad1e2e176c01888f70186223c449889b11ce19043ae80391e4617dc2b593831e36123423c807d004100e62d184970ad64e0c78d4019808a179c00c402d858a0b2401c804d0f2e2a3c016404d80720b241628a8f009a041c016c4a3005901365b38039951e099c54782c50576) (q (ReplayFast.packedGroup 5 0x3cdc77d8f651ea200ac11a811b2c1e019c1f94015800a126cab480230996051425d8489151e28741078009002e001c9368033002a105430a93c90f7e11743fc86031b3202746c54015804612ec004926d041e2a3c0028017000e3cb46c88e011dda00549e49087004e22a4452875d100a22d49c081a90b4615ac00e8f3114f604940938f16803b0014354811b00fa034c28140159b22114479540138aca00b2008c7032abe0c240bc4003a0061c0a000c01d00060004008801315e2579c036801500a22abc066804f00020d1402995e1048e576a00ac051009e014c00083450006004400995e700da2abc066866502a62bc456d822300d23054302902d11de258403290ef0736458c59c911d2471004e0088013038201440278003002a2b6c00882230fb60ffcaf18ae1110a22fc2ae8567004a2abc12c801f00a900962b3855d15b60144111804f0fb600541ff888711ea22048778889101e221445f80530cca4cd4485888d08a2091c8ee952e802701440278003002a2b6c11187db07fe578c570888311da221445f86bf001a2bcc0a1856715c62ba49838aed08f2007c55786650026062c747401fa3be3b9402f401194760044304804e802b0e6c0228b39003e2832008c00100062b6c51d93c300a20d3456491dd048e00444f8806b002a2bcc9208885107609f2008c051009e014c000800315b64f0c1a68ac923ba091c0088aaf068a0442008c7db0cca064c485827b1095000e696804f00a2004451d8003009a2b84000834500a62bc40128aaf0cca03343dc88f911de203c8778db6804b46f415c93288023013c00083451a862bcc3e9802513e2000c0268ae100a234b49948af1078e2b4c3a0818f00522b240088aaf237a0a3491b8873122602045714029a3e61ec4027805300a24aa49ec8aaf048e0334af04025987a0002001c051043e018c4f84001800200940148167147605fc017809f15b60d84001955b1d7e4a5a012c0250052013c51d86091b3d00be02780291476182402880250fb6088c505840100de2aba014c0250002013c029805100522b6c3ed894123a62b840668aaf05064aea014c36b00010096000804f00a201ac51d837106d600a45784001809e014c02880731b1a00045578665004a2b6c111898b08322204877890b048e09e41458a3a804b34b40174001800200942a1802f000100960398d8d004a0142000c0731b1a0144000802580d628ea000c051009e2b6c4c5888510ca01cc01281870aba008c00087ab04b2091c5788ac90ace0cb4574402f800e29f45718d4315e61b8c1aa402580a201cc6c6805d21aa2b8c012806b147600bc4f880530a0a) (ReplayFast.packedGroup 3 0x14006801526ae5562006c00d00070064002812926ee55a49bb80090006008c00984c90681003e95f81030626562a006d3770035000e00e800d000600142f3911b0486556400787290dfa1e0200ec003003a0054316801d002a1cd200ec0010096000e1b88003003a4ddc00a8f0d000a36c200ec0990023159c001812b252e0292001d37700020014095800303822ea46ec81250191000e00280150ace4a5c0018011001a062a00dc0490001005e02d831e802b05d400b93772ad2005454780090025005e00a800926ee006a00ac0050252083c54780050012005c003849b143a55a401184cb091212ec0a280151b3e))) (q (ReplayFast.packedGroup 2 0x1c0048025004200149bb8011009255a4adf800f0036004c3c580010056008c792800300b100ae00183e4802f000c00b402980060182013c00301410096001805a8047000c4f1401f80064a0200ec0032889006e00194028033000c555400d9552000e001800500320004006804a8033005412a400d8472) (q (ReplayFast.packedGroup 1 0x1f840018007000234b400c800d0d8e1b8c01c400380060016000911b003e007402440038286001c0018371068a157401480170016009a001c001002a) (ReplayFast.packedGroup 0 0x2800323e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34522 : (runProg 6 (evenMask 217) (s34522,get4 s34522 0) p34522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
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
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h88 h90 h100 h102 h106 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z7738 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z5135,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),Z6127,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,(R (R Z6949 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z201 1),Z3614,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5341,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1906 102),(R (R (R Z6389 u24 24) u88 88) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2859,Z7139,Z2859,Z2859⟩⟩,⟨⟨Z390,Z3848,Z390,Z390⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5628 u48 48) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2108,Z6572,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1478,Z5872,Z1478,Z1478⟩,⟨Z2339,(R (R Z6779 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3217,Z7577,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R Z7767 u116 116),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z5190,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z7028 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3661,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1063,(R Z5402 u106 106),Z1063,Z1063⟩,⟨(R u102 Z1964 102),Z6420,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2912,(R Z7171 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5662,Z1341,Z1341⟩,⟨Z2143,Z6611,Z2143,Z2143⟩,⟨Z3097,(R (R Z7517 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),Z4781,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5987,Z1503,Z1503⟩,⟨(R u102 Z2394 102),(R (R Z6804 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),Z7639,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3519,(R Z7824 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 (R Z913 u81 81) 82),Z5236,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u36 Z1820 36),Z6311,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2778 u38 38),(R (R Z7090 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3733,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1111,(R (R Z5504 u48 48) u112 112),Z1111,Z1111⟩,⟨Z2002,Z6495,Z2002,Z2002⟩,⟨Z2966,Z7387,Z2966,Z2966⟩⟩,⟨⟨(R Z485 u12 12),Z4268,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1392,Z5744,Z1392,Z1392⟩,⟨Z2203,(R Z6663 u116 116),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4879 u48 48) u112 112),Z697,Z697⟩,⟨Z1519,Z6031,Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z6835,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z7672,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z952,(R Z5296 u106 106),Z952,Z952⟩,⟨(R u36 Z1836 36),(R (R Z6364 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2801,Z7114,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5562 u48 48) u90 90) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2030,Z6540,Z2030,Z2030⟩,⟨(R Z3013 u90 90),Z7445,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z593 76),Z4468,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),(R Z5845 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2245,(R (R Z6717 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3194,(R (R Z7552 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨Z1550,Z6071,Z1550,Z1550⟩,⟨(R u113 Z2573 113),Z6868,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),Z7700,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,(R Z7751 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R (R Z5144 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z6136,Z1655,Z1655⟩,⟨(R u36 Z2666 36),(R (R Z6955 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1010 82),(R Z5356 u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1952 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2882 u24 24),(R Z7149 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z400 u88 88),Z3860,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1291,(R (R Z5639 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2125,Z6583,Z2125,Z2125⟩,⟨Z3071,(R (R Z7505 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z616 76),(R Z4672 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1482,Z5911,Z1482,Z1482⟩,⟨Z2345,(R Z6790 u116 116),Z2345,Z2345⟩,⟨Z3221,Z7584,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z7782,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5197,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,Z6256,Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z7062,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z276,Z3670,Z276,Z276⟩,⟨(R Z1074 u81 81),(R (R Z5413 u48 48) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z1968 102),(R Z6439 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1351,(R (R Z5694 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2147,(R Z6619 u116 116),Z2147,Z2147⟩,⟨Z3109,(R (R Z7521 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z671,(R (R Z4809 u48 48) u112 112),Z671,Z671⟩,⟨Z1507,Z5996,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6812,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z7645,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R Z7837 u116 116),(R u1 Z91 1)⟩,⟨Z922,Z5247,Z922,Z922⟩,⟨(R u36 Z1824 36),Z6332,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2783,(R (R Z7094 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u82 Z1121 82),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2009,Z6508,Z2009,Z2009⟩,⟨Z2980,(R (R Z7401 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨Z512,(R Z4376 u90 90),Z512,Z512⟩,⟨Z1396,Z5750,Z1396,Z1396⟩,⟨Z2218,Z6675,Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,(R (R Z4890 u48 48) u112 112),Z705,Z705⟩,⟨Z1529,(R (R Z6046 u24 24) u88 88),Z1529,Z1529⟩,⟨(R u113 Z2532 113),Z6841,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z7679 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3581,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z964 u81 81),(R (R Z5307 u48 48) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z1844 36),(R (R Z6373 u24 24) u88 88),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u63 Z2823 63),Z7121,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1235,Z1235⟩,⟨(R u36 Z2049 36),Z6548,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7489 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z600 76),Z4496,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1430 76),(R Z5850 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6728 u116 116),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3199,(R (R Z7556 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z721,Z5087,Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6079,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6875 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R Z3316 u112 112),Z7717,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7756 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R (R Z5168 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6144,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),Z6992,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,(R Z5366 u106 106),Z1031,Z1031⟩,⟨(R u102 Z1956 102),(R (R Z6399 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2888,Z7159,Z2888,Z2888⟩⟩,⟨⟨(R Z404 u88 88),Z3868,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1298,(R (R Z5649 u48 48) u112 112),Z1298,Z1298⟩,⟨(R Z2133 u106 106),(R Z6590 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4708,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z5954,Z1494,Z1494⟩,⟨Z2355,(R (R Z6796 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3225,(R Z7594 u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7787,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5218 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z6280,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3697,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1085,(R Z5430 u90 90),Z1085,Z1085⟩,⟨(R u102 Z1972 102),Z6452,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2947 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨Z1370,(R (R Z5728 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2151,Z6635,Z2151,Z2151⟩,⟨(R Z3118 u116 116),(R (R Z7525 u24 24) u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z688,(R Z4831 u106 106),Z688,Z688⟩,⟨Z1511,Z6008,Z1511,Z1511⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7649 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R Z7843 u116 116),(R u65 Z115 65)⟩,⟨Z939,(R (R Z5264 u48 48) u112 112),Z939,Z939⟩,⟨(R u36 Z1828 36),(R (R Z6350 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2791 102),Z7100,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3756,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1142,(R (R Z5525 u90 90) u106 106),Z1142,Z1142⟩,⟨Z2016,Z6519,Z2016,Z2016⟩,⟨Z2987,(R (R Z7406 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4407 u48 48) u90 90) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,(R (R Z5824 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2229,Z6688,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R (R Z4900 u48 48) u112 112),Z709,Z709⟩,⟨Z1536,Z6054,Z1536,Z1536⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6845 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3265 63),Z7688,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3587,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z969 u81 81),Z5312,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1893 u38 38),(R (R Z6378 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),Z7130,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3827,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1259,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1259,Z1259⟩,⟨(R (R Z2081 u100 100) u112 112),Z6556,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3035 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4512,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u76 Z1440 76),(R (R Z5858 u48 48) u112 112),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2303,Z6737,Z2303,Z2303⟩,⟨Z3209,(R (R (R Z7561 u24 24) u88 88) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6882 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,Z7726,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7762,(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R (R Z5183 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),(R Z7013 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨Z1052,(R (R Z5393 u48 48) u112 112),Z1052,Z1052⟩,⟨(R u102 Z1960 102),Z6410,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7166,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨Z2138,Z6603,Z2138,Z2138⟩,⟨Z3093,(R (R Z7513 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4732,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5974 u24 24) u88 88),Z1499,Z1499⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6800 u24 24) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3229,(R Z7620 u116 116),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7793,(R u65 Z65 65)⟩,⟨(R u82 Z903 82),(R (R Z5228 u90 90) u106 106),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1814 u100 100),(R (R Z6296 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,(R (R Z7086 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z288 102),Z3706,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u82 Z1107 82),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u102 Z1976 102),(R Z6483 u116 116),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2956 113),Z7349,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4188,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,(R Z5737 u106 106),Z1382,Z1382⟩,⟨Z2155,Z6655,Z2155,Z2155⟩,⟨(R Z3123 u116 116),(R (R Z7529 u24 24) u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z692,(R (R Z4845 u48 48) u112 112),Z692,Z692⟩,⟨Z1515,(R Z6018 u116 116),Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z6829,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7655,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7850 u116 116),(R u65 Z126 65)⟩,⟨Z948,(R (R Z5288 u48 48) u112 112),Z948,Z948⟩,⟨(R u36 Z1832 36),(R (R Z6358 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2795 102),Z7108,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3771,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1168,(R (R Z5535 u90 90) u106 106),Z1168,Z1168⟩,⟨Z2025,Z6532,Z2025,Z2025⟩,⟨Z2991,(R (R Z7410 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z551 79),Z4424,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R (R Z5834 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2240,(R Z6703 u116 116),Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,Z5062,Z713,Z713⟩,⟨Z1546,Z6063,Z1546,Z1546⟩,⟨(R u49 Z2546 49),Z6851,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z7693,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z194,Z194⟩,⟨Z980,(R Z5329 u90 90),Z980,Z980⟩,⟨(R u102 Z1899 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),(R Z7134 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3831,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1277,(R (R Z5604 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2096,Z6564,Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4644,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1464,(R (R Z5865 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2327,(R Z6745 u116 116),Z2327,Z2327⟩,⟨Z3213,(R (R (R Z7565 u24 24) u88 88) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5123 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,Z7734,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7740,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z5136,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,Z6131,Z1645,Z1645⟩,⟨(R u36 Z2653 36),(R (R Z6950 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z998 82),(R (R Z5348 u48 48) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1911,(R (R (R Z6390 u24 24) u88 88) u116 116),Z1911,Z1911⟩,⟨Z2860,Z7141,Z2860,Z2860⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5634 u48 48) u106 106) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2109,Z6576,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1479,Z5883,Z1479,Z1479⟩,⟨Z2342,Z6780,Z2342,Z2342⟩,⟨Z3218,Z7578,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3452,Z7768,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z766 15),Z5192,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1726 36),Z6168,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2731 113),(R Z7034 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3665,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1070 u81 81),(R (R Z5404 u48 48) u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z1965 102),Z6431,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2920 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5683 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2144,Z6612,Z2144,Z2144⟩,⟨Z3100,(R (R Z7518 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z659 79),Z4782,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,Z5991,Z1504,Z1504⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6805 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7640 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7831 u116 116),(R u65 Z70 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5240 u106 106),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1821 36),Z6312,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2779 u38 38),(R (R Z7091 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3735,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1112,(R Z5509 u90 90),Z1112,Z1112⟩,⟨Z2004,Z6496,Z2004,Z2004⟩,⟨Z2972,(R (R Z7398 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4300 u48 48) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,(R (R Z5747 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2212,Z6667,Z2212,Z2212⟩,⟨(R u63 Z3137 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R (R Z4885 u48 48) u106 106) u112 112),Z702,Z702⟩,⟨Z1520,Z6039,Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R Z6836 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z7674,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨Z953,(R Z5297 u106 106),Z953,Z953⟩,⟨(R u36 Z1837 36),(R (R Z6368 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2814 63),(R Z7115 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3808,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2036 36),Z6543,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7450 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z594 76),Z4484,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1427,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1427,Z1427⟩,⟨(R u36 Z2250 36),Z6718,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3195,(R (R Z7553 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z718,Z5077,Z718,Z718⟩,⟨(R Z1551 u90 90),Z6072,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6869,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3295 127),Z7701,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3394,Z7753,(R u1 Z15 1)⟩,⟨(R u79 Z747 79),Z5145,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),Z6139,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2667 36),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5359 u48 48) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1953 102),(R (R Z6395 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2883 u24 24),(R Z7155 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z401,Z3861,Z401,Z401⟩,⟨Z1292,(R (R Z5643 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2128,Z6584,Z2128,Z2128⟩,⟨Z3075,(R (R Z7506 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4680 u48 48) u112 112),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1490,Z5915,Z1490,Z1490⟩,⟨Z2347,(R (R Z6793 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3222,Z7587,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z7783,(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5204 u48 48) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1770 36),Z6260,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),(R Z7065 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3680,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1075 u81 81),(R (R Z5414 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1969 102),Z6443,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2940 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R (R Z5698 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2148,Z6623,Z2148,Z2148⟩,⟨Z3110,(R (R Z7522 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z679,(R Z4818 u90 90),Z679,Z679⟩,⟨Z1508,Z6000,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6813,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7646,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7839,(R u1 Z92 1)⟩,⟨Z924,(R Z5251 u106 106),Z924,Z924⟩,⟨(R u36 Z1825 36),Z6336,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u102 Z2787 102),Z7095,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3742,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1122,(R Z5518 u90 90),Z1122,Z1122⟩,⟨Z2010,Z6511,Z2010,Z2010⟩,⟨Z2981,(R (R Z7403 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z531 15),(R Z4392 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,Z5752,Z1398,Z1398⟩,⟨Z2219,Z6676,Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,(R (R Z4894 u48 48) u112 112),Z706,Z706⟩,⟨Z1530,(R (R Z6047 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6842,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),Z7684,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3582,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z965 u81 81),(R (R Z5308 u48 48) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1871,(R (R Z6374 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7123,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3817,Z349,Z349⟩,⟨Z1236,(R Z5574 u90 90),Z1236,Z1236⟩,⟨(R u102 Z2059 102),Z6551,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3019 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4500 u48 48) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1437 76),(R Z5852 u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2295,Z6730,Z2295,Z2295⟩,⟨Z3200,(R (R Z7557 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z722,(R Z5103 u90 90),Z722,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6877,Z2594,Z2594⟩,⟨Z3317,Z7719,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7758,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6998 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3635,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1046,(R (R Z5369 u48 48) u112 112),Z1046,Z1046⟩,⟨(R u102 Z1957 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2899,(R Z7160 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R Z405 u88 88),Z3873,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1300,Z5650,Z1300,Z1300⟩,⟨(R Z2134 u106 106),(R Z6591 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3087,(R (R Z7510 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4712 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z5955,Z1495,Z1495⟩,⟨Z2358,(R (R Z6797 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3226,(R Z7602 u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7788 u116 116),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5220,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z6292,Z1809,Z1809⟩,⟨Z2750,(R (R Z7083 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z285,Z3701,Z285,Z285⟩,⟨Z1086,(R Z5457 u106 106),Z1086,Z1086⟩,⟨(R u102 Z1973 102),Z6455,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,Z4172,Z465,Z465⟩,⟨Z1371,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1371,Z1371⟩,⟨Z2152,Z6636,Z2152,Z2152⟩,⟨(R Z3119 u116 116),(R (R Z7526 u24 24) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z689,(R (R Z4834 u48 48) u112 112),Z689,Z689⟩,⟨Z1512,Z6011,Z1512,Z1512⟩,⟨(R u49 Z2510 49),Z6822,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z7651,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,Z7845,(R u65 Z116 65)⟩,⟨Z940,Z5265,Z940,Z940⟩,⟨(R u36 Z1829 36),(R (R Z6352 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2792,Z7102,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z317 15),Z3763,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z5528 u48 48) u90 90) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2019,(R Z6522 u116 116),Z2019,Z2019⟩,⟨Z2988,(R (R Z7407 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1405,(R (R Z5828 u48 48) u112 112),Z1405,Z1405⟩,⟨Z2236,(R Z6691 u116 116),Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z5058,Z710,Z710⟩,⟨Z1540,Z6056,Z1540,Z1540⟩,⟨(R u49 Z2542 49),Z6847,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7690,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3589,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z970,(R (R Z5323 u48 48) u112 112),Z970,Z970⟩,⟨(R Z1894 u38 38),(R (R Z6380 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),Z7131,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3828,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1260,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1260,Z1260⟩,⟨Z2083,(R Z6559 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4540 u48 48) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1442 u90 90),(R (R Z5859 u48 48) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2318,Z6738,Z2318,Z2318⟩,⟨Z3210,(R (R Z7562 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),(R Z5112 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z7727 u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R Z7763 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R (R Z5187 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),(R Z7019 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z249,Z3642,Z249,Z249⟩,⟨Z1053,(R (R (R Z5399 u48 48) u106 106) u112 112),Z1053,Z1053⟩,⟨(R u102 Z1961 102),Z6411,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2909 u88 88),(R Z7167 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3877,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1310 u18 18),(R (R Z5659 u48 48) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2139,Z6604,Z2139,Z2139⟩,⟨Z3094,(R (R Z7514 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),(R Z4754 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R (R Z5976 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u102 Z2382 102),(R (R Z6801 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R Z7624 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3510,(R Z7795 u116 116),(R u65 Z66 65)⟩,⟨(R u82 Z906 82),(R (R (R Z5231 u48 48) u90 90) u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1815 u100 100),Z6304,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),(R (R Z7087 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3716,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u82 Z1108 82),(R Z5493 u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1977,Z6487,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z7356,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4208,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1388,(R (R Z5739 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2156,Z6656,Z2156,Z2156⟩,⟨Z3124,(R (R Z7530 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z694,Z4848,Z694,Z694⟩,⟨Z1516,(R Z6019 u116 116),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6830,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7657 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R Z7852 u116 116),(R u65 Z127 65)⟩,⟨Z949,Z5290,Z949,Z949⟩,⟨(R u36 Z1833 36),(R (R Z6360 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 Z2796 102),Z7109,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1171,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1171,Z1171⟩,⟨Z2027,Z6535,Z2027,Z2027⟩,⟨Z2992,(R Z7431 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),(R Z4444 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1418 u12 12),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2241,(R Z6706 u116 116),Z2241,Z2241⟩,⟨Z3175,(R (R (R Z7549 u24 24) u88 88) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z714,(R (R Z5069 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1547 u90 90),Z6064,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2547 49),(R Z6853 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z7694 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z990,(R (R Z5333 u90 90) u106 106),Z990,Z990⟩,⟨(R u102 Z1900 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),Z7135,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z380,Z3832,Z380,Z380⟩,⟨Z1280,Z5605,Z1280,Z1280⟩,⟨Z2102,Z6566,Z2102,Z2102⟩,⟨(R u127 Z3051 127),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4648,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1468,(R (R Z5869 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2328,Z6746,Z2328,Z2328⟩,⟨Z3214,(R (R Z7566 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),Z5125,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R (R Z6115 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z7735,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R Z7745 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z5137,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z6132,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2664 36),(R (R Z6951 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z999 82),Z5350,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1923,(R (R (R Z6391 u24 24) u88 88) u116 116),Z1923,Z1923⟩,⟨Z2871,(R Z7142 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z394,Z3858,Z394,Z394⟩,⟨(R Z1287 u81 81),(R Z5636 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2121,Z6579,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1480,Z5903,Z1480,Z1480⟩,⟨Z2343,Z6783,Z2343,Z2343⟩,⟨Z3219,Z7581,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7779 u116 116),Z35⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z5194 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1737 u38 38),(R (R Z6238 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3666,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1071 u81 81),(R (R Z5408 u48 48) u112 112),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1966 102),Z6432,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2921 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1349,Z1349⟩,⟨Z2145,Z6615,Z2145,Z2145⟩,⟨Z3101,(R (R (R Z7519 u24 24) u88 88) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),Z4788,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,Z5992,Z1505,Z1505⟩,⟨Z2401,Z6808,Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z7642,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3524,Z7833,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5243 u48 48) u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u36 Z1822 36),Z6316,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2781,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z294,Z3738,Z294,Z294⟩,⟨(R u82 Z1119 82),(R Z5510 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2006,Z6503,Z2006,Z2006⟩,⟨Z2977,(R (R Z7399 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4356 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1394,(R (R Z5748 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2214,Z6668,Z2214,Z2214⟩,⟨(R u63 Z3139 63),(R (R (R Z7536 u24 24) u88 88) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z703,(R Z4887 u106 106),Z703,Z703⟩,⟨Z1525,Z6040,Z1525,Z1525⟩,⟨(R u113 Z2530 113),Z6837,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z7675 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z960,(R (R Z5299 u48 48) u112 112),Z960,Z960⟩,⟨(R u36 Z1838 36),(R (R Z6371 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2815 63),Z7117,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R (R Z5569 u90 90) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2037 36),Z6544,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7458 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4488 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1428 76),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u36 Z2256 36),Z6721,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3196,(R (R (R Z7554 u24 24) u88 88) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z719,(R (R Z5084 u48 48) u112 112),Z719,Z719⟩,⟨(R Z1552 u90 90),Z6075,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2575 113),Z6870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),(R Z7702 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z7754,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z5146,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z6140,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2669,(R (R Z6957 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨(R u102 Z1954 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2884 u24 24),Z7157,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),Z3864,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1294,(R (R Z5647 u48 48) u112 112),Z1294,Z1294⟩,⟨(R Z2130 u106 106),Z6587,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3084,(R (R Z7507 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨Z1491,Z5931,Z1491,Z1491⟩,⟨Z2348,(R (R Z6794 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3223,Z7588,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R Z7784 u116 116),(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5206,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1783,Z6276,Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z281,Z3683,Z281,Z281⟩,⟨Z1076,Z5417,Z1076,Z1076⟩,⟨(R u102 Z1970 102),Z6448,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2943 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4036 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z5704 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2149,Z6624,Z2149,Z2149⟩,⟨Z3113,(R (R Z7523 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z683,(R (R Z4819 u90 90) u106 106),Z683,Z683⟩,⟨Z1509,Z6004,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6815 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7647,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3538,(R Z7841 u116 116),(R u1 Z102 1)⟩,⟨Z934,(R (R Z5254 u48 48) u112 112),Z934,Z934⟩,⟨(R u36 Z1826 36),(R Z6339 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2789 102),Z7096,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1126 u88 88),(R Z5520 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2013,Z6512,Z2013,Z2013⟩,⟨Z2984,(R (R Z7404 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4396 u90 90) u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1399,(R Z5817 u106 106),Z1399,Z1399⟩,⟨Z2223,(R Z6679 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R (R Z4898 u48 48) u112 112),Z707,Z707⟩,⟨Z1534,(R (R Z6048 u24 24) u88 88),Z1534,Z1534⟩,⟨(R u113 Z2535 113),Z6843,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R Z7685 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3585,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z966 u81 81),(R (R Z5309 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1885,(R (R Z6375 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z7127,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1248,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1248,Z1248⟩,⟨(R u102 Z2060 102),Z6552,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3024 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4504,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1438,(R (R Z5853 u48 48) u112 112),Z1438,Z1438⟩,⟨Z2300,(R (R Z6734 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3201,(R (R (R Z7558 u24 24) u88 88) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z723,(R Z5104 u90 90),Z723,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6083,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6878 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,Z7722,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7759,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z5177 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z7000,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1048,Z5371,Z1048,Z1048⟩,⟨(R u102 Z1958 102),Z6407,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2906 u116 116),Z7162,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1301,Z5652,Z1301,Z1301⟩,⟨Z2135,Z6595,Z2135,Z2135⟩,⟨Z3091,(R (R Z7511 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4716 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5959,Z1496,Z1496⟩,⟨Z2367,(R (R Z6798 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3227,(R Z7615 u116 116),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7790,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z6294 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,(R (R Z7084 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z286 102),Z3703,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1096,(R (R Z5460 u48 48) u112 112),Z1096,Z1096⟩,⟨(R u102 Z1974 102),Z6456,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2953 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z478,(R (R Z4173 u48 48) u112 112),Z478,Z478⟩,⟨Z1375,(R Z5735 u106 106),Z1375,Z1375⟩,⟨Z2153,Z6639,Z2153,Z2153⟩,⟨(R Z3121 u116 116),(R (R Z7527 u24 24) u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z690,Z4838,Z690,Z690⟩,⟨Z1513,Z6015,Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z6824,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z7653,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R Z7846 u116 116),(R u65 Z117 65)⟩,⟨Z941,Z5266,Z941,Z941⟩,⟨(R u36 Z1830 36),(R (R Z6354 u24 24) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u102 Z2793 102),(R Z7104 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3765,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1154 u24 24),(R Z5529 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2022,(R Z6523 u116 116),Z2022,Z2022⟩,⟨Z2989,(R (R (R Z7408 u24 24) u88 88) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4419 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,(R (R Z5832 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2237,Z6695,Z2237,Z2237⟩,⟨(R u127 Z3164 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R Z5059 u90 90),Z711,Z711⟩,⟨Z1541,Z6059,Z1541,Z1541⟩,⟨(R u49 Z2543 49),Z6849,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z7691,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3591,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z978,(R Z5327 u90 90),Z978,Z978⟩,⟨(R Z1896 u38 38),(R (R Z6382 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),Z7132,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3829,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1273,(R (R Z5594 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2084,Z6562,Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4632,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1447,(R (R Z5863 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2319,Z6739,Z2319,Z2319⟩,⟨Z3211,(R (R Z7563 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R Z5114 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6095,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6898 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z7730 u116 116),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,Z7765,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R (R Z5188 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6159 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7021,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3652,Z261,Z261⟩,⟨Z1057,(R Z5400 u106 106),Z1057,Z1057⟩,⟨(R u102 Z1962 102),Z6412,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7169,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,Z5660,Z1311,Z1311⟩,⟨Z2141,Z6607,Z2141,Z2141⟩,⟨Z3095,(R (R Z7515 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4764 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,Z5984,Z1501,Z1501⟩,⟨(R u102 Z2383 102),(R (R Z6802 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),Z7626,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3514,(R Z7809 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5232 u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R (R Z7088 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z290,Z3718,Z290,Z290⟩,⟨(R u82 Z1109 82),(R (R Z5495 u48 48) u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1978,Z6488,Z1978,Z1978⟩,⟨Z2961,(R Z7359 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4240 u48 48) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨Z2189,Z6659,Z2189,Z2189⟩,⟨(R u63 Z3125 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,(R (R Z4855 u48 48) u112 112),Z695,Z695⟩,⟨Z1517,Z6023,Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z6832,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7667,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z950,(R (R (R Z5294 u48 48) u106 106) u112 112),Z950,Z950⟩,⟨(R u36 Z1834 36),(R (R Z6362 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2798 102),Z7111,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1174,(R Z5539 u90 90),Z1174,Z1174⟩,⟨Z2028,Z6536,Z2028,Z2028⟩,⟨Z3002,Z7436,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4456 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1419 u12 12),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2242,Z6710,Z2242,Z2242⟩,⟨Z3177,(R (R Z7550 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z715,Z5070,Z715,Z715⟩,⟨(R Z1548 u90 90),Z6067,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2549 49),Z6855,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7695,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3604,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R (R Z5336 u48 48) u90 90) u112 112),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u102 Z1901 102),(R (R Z6387 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),Z7136,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z383,Z3842,Z383,Z383⟩,⟨(R (R Z1282 u81 81) u90 90),Z5606,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2104,Z6568,Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4652 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1470,(R (R Z5870 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2329,Z6747,Z2329,Z2329⟩,⟨Z3215,Z7567,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z739 15),Z5127,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1629,(R (R Z6116 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,Z7736,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z7747,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R Z5141 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z6135,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,(R (R Z6952 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1004,Z5352,Z1004,Z1004⟩,⟨(R u102 Z1951 102),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2880,Z7144,Z2880,Z2880⟩⟩,⟨⟨Z397,Z3859,Z397,Z397⟩,⟨Z1289,(R Z5637 u106 106),Z1289,Z1289⟩,⟨Z2122,Z6580,Z2122,Z2122⟩,⟨Z3068,(R (R Z7504 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z615 76),(R Z4668 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1481,Z5907,Z1481,Z1481⟩,⟨Z2344,Z6784,Z2344,Z2344⟩,⟨Z3220,Z7583,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z7781,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z5195,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6240 u24 24) u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2733 113),Z7058,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3668,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1072 u81 81),(R (R Z5412 u48 48) u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z1967 102),Z6436,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2927 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R Z5692 u106 106),Z1350,Z1350⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,⟨Z3107,(R (R Z7520 u24 24) u88 88),Z3107,Z3107⟩⟩,⟨⟨Z669,(R (R Z4795 u48 48) u112 112),Z669,Z669⟩,⟨Z1506,Z5995,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6809,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7643,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R Z7834 u116 116),Z88⟩,⟨Z917,Z5245,Z917,Z917⟩,⟨(R u36 Z1823 36),Z6326,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u102 Z2782 102),(R (R Z7093 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨(R u82 Z1120 82),(R (R Z5514 u90 90) u106 106),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2007,Z6504,Z2007,Z2007⟩,⟨Z2978,(R (R Z7400 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4372 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1395,(R (R Z5749 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2217,Z6672,Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R Z4888 u106 106),Z704,Z704⟩,⟨Z1528,Z6043,Z1528,Z1528⟩,⟨(R u113 Z2531 113),Z6839,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z7677,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3578,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z961,(R (R Z5303 u48 48) u112 112),Z961,Z961⟩,⟨(R u36 Z1843 36),(R (R Z6372 u24 24) u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u63 Z2820 63),Z7118,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1181,(R (R Z5571 u90 90) u106 106),Z1181,Z1181⟩,⟨Z2040,Z6547,Z2040,Z2040⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7465 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z599 76),Z4492,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1429,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1429,Z1429⟩,⟨(R u76 Z2278 76),Z6722,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3197,(R (R Z7555 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z720,Z5086,Z720,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6076,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6873,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3299 127),(R Z7715 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z7755,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z5147,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,Z6143,Z1659,Z1659⟩,⟨Z2700,(R (R Z6958 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,Z5362,Z1025,Z1025⟩,⟨(R u102 Z1955 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2885 u24 24),Z7158,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z403 u88 88),Z3866,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1295,(R (R Z5648 u48 48) u112 112),Z1295,Z1295⟩,⟨(R Z2131 u106 106),Z6588,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3085,(R (R Z7508 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4696 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z5939,Z1492,Z1492⟩,⟨Z2354,(R (R Z6795 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3224,Z7591,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z7786,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z5207,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,Z6279,Z1791,Z1791⟩,⟨(R u113 Z2744 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3686,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1084,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1084,Z1084⟩,⟨(R u102 Z1971 102),Z6450,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2946 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,(R Z4135 u90 90),Z455,Z455⟩,⟨Z1369,Z5707,Z1369,Z1369⟩,⟨Z2150,Z6632,Z2150,Z2150⟩,⟨Z3116,(R (R Z7524 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z685,(R (R (R Z4822 u48 48) u90 90) u112 112),Z685,Z685⟩,⟨Z1510,Z6007,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6816,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7648,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7842,(R u1 Z104 1)⟩,⟨Z935,(R Z5261 u106 106),Z935,Z935⟩,⟨(R u36 Z1827 36),Z6343,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2790,Z7097,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,(R Z5521 u90 90),Z1129,Z1129⟩,⟨Z2015,Z6515,Z2015,Z2015⟩,⟨Z2986,(R (R Z7405 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4405 u48 48) u90 90) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨Z2224,Z6683,Z2224,Z2224⟩,⟨(R u127 Z3154 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R (R Z4899 u48 48) u112 112),Z708,Z708⟩,⟨Z1535,Z6051,Z1535,Z1535⟩,⟨(R u113 Z2537 113),Z6844,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z7686 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3586,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z967 u81 81),Z5310,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1892 u38 38),(R (R Z6376 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),Z7128,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z3826,Z366,Z366⟩,⟨Z1256,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1256,Z1256⟩,⟨(R u102 Z2072 102),Z6555,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3025 63),(R (R Z7492 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4508,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1439 76),(R (R Z5857 u48 48) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2301,Z6735,Z2301,Z2301⟩,⟨Z3208,(R (R Z7560 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5108 u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6087,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6880,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R Z7724 u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7760 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R (R Z5179 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6151,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7006 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3639,Z244,Z244⟩,⟨Z1051,Z5372,Z1051,Z1051⟩,⟨(R u102 Z1959 102),Z6408,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7164 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R Z5656 u106 106),Z1304,Z1304⟩,⟨Z2137,Z6600,Z2137,Z2137⟩,⟨Z3092,(R (R Z7512 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4720 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5960,Z1497,Z1497⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6799 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3228,Z7617,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3500,(R Z7791 u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z902 82),(R Z5224 u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1813 u100 100),(R (R Z6295 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2755,(R (R Z7085 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z287,Z3704,Z287,Z287⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5484 u48 48) u112 112),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u102 Z1975 102),Z6472,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2955 113),Z7343,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4176 u48 48) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1376,(R Z5736 u106 106),Z1376,Z1376⟩,⟨Z2154,Z6652,Z2154,Z2154⟩,⟨(R Z3122 u116 116),(R (R (R Z7528 u24 24) u88 88) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z691,(R Z4842 u106 106),Z691,Z691⟩,⟨Z1514,Z6016,Z1514,Z1514⟩,⟨(R u49 Z2514 49),(R Z6826 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z7654,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R Z7847 u116 116),(R u65 Z118 65)⟩,⟨Z943,Z5267,Z943,Z943⟩,⟨(R u36 Z1831 36),(R (R Z6356 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2794,Z7107,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,(R Z5531 u90 90),Z1167,Z1167⟩,⟨Z2024,Z6527,Z2024,Z2024⟩,⟨Z2990,(R (R Z7409 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z550 79),(R Z4420 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R (R Z5833 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2238,Z6700,Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R (R Z7547 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,Z5061,Z712,Z712⟩,⟨Z1542,Z6062,Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6850,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7692,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3593,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z979,(R Z5328 u90 90),Z979,Z979⟩,⟨Z1897,(R (R Z6383 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z7133,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3830,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1274,(R Z5601 u106 106),Z1274,Z1274⟩,⟨Z2095,Z6563,Z2095,Z2095⟩,⟨(R u127 Z3049 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4636 u48 48) u112 112),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1452,(R (R Z5864 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2326,Z6742,Z2326,Z2326⟩,⟨Z3212,(R (R (R Z7564 u24 24) u88 88) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z732 15),Z5116,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z6098,Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z7731 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3430,(R Z7766 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R Z5189 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2724,Z7022,Z2724,Z2724⟩⟩,⟨⟨(R Z269 u38 38),Z3654,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1058,(R Z5401 u106 106),Z1058,Z1058⟩,⟨(R u102 Z1963 102),Z6419,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7170 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1312 u18 18),Z5661,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2142,Z6608,Z2142,Z2142⟩,⟨Z3096,(R (R Z7516 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4780 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,Z5986,Z1502,Z1502⟩,⟨Z2384,(R (R (R Z6803 u24 24) u88 88) u116 116),Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z7638,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R Z7816 u116 116),(R u65 Z68 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5234 u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z1819 36),Z6310,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2777 u38 38),(R (R Z7089 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3719,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1110,(R (R Z5499 u48 48) u112 112),Z1110,Z1110⟩,⟨Z2001,Z6492,Z2001,Z2001⟩,⟨Z2965,Z7361,Z2965,Z2965⟩⟩,⟨⟨Z484,Z4252,Z484,Z484⟩,⟨Z1390,(R (R Z5743 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2191,Z6660,Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,Z4858,Z696,Z696⟩,⟨Z1518,Z6028,Z1518,Z1518⟩,⟨(R u113 Z2526 113),Z6834,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7670 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z951,(R Z5295 u106 106),Z951,Z951⟩,⟨(R u36 Z1835 36),(R (R Z6363 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2799 102),Z7112,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5541 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2029,Z6539,Z2029,Z2029⟩,⟨(R Z3012 u106 106),Z7444,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,(R Z5844 u106 106),Z1425,Z1425⟩,⟨(R u36 Z2244 36),Z6713,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3186,(R (R Z7551 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z716,Z5071,Z716,Z716⟩,⟨(R Z1549 u90 90),Z6068,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),(R Z6866 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),Z7696,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z995 u24 24),(R Z5339 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1905 102),(R (R Z6388 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,Z7138,Z2855,Z2855⟩⟩,⟨⟨Z386,Z3847,Z386,Z386⟩,⟨(R (R Z1283 u81 81) u90 90),Z5607,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2107,Z6571,Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4656 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1471,(R (R Z5871 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2338,(R (R Z6765 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3216,Z7568,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5134 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),Z6119,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2645 u116 116),(R (R Z6948 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3372,Z7737,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34522 ok34522)
