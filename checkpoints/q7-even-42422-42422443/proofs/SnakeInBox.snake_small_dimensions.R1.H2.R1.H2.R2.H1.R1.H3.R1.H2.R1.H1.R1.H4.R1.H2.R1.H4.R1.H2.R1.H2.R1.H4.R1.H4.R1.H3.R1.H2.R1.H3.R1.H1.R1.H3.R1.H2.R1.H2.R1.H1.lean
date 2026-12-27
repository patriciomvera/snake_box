import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 16375513130) (lf 57349)) (node (lf 11142328850567594852390) (lf 9298275985030361579536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192777) (lf 1008901980485746734) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 972892974609006674) (lf 16846315699) (lf 16846315699))) (node (node (lf 110510650499207) (lf 12886237248) (lf 9002983993249698086980) (lf 110510650499207)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 8265042170506912530496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 909801896888844296) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 927851485340483656) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 136355548954736) (lf 516151) (lf 516151)) (node (lf 121510733389981) (lf 1080977173957705806) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050873) (lf 14496235532) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 1080943082922639376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 1080962874132037672) (lf 40136939708425) (lf 40136939708425)) (node (lf 16376438980) (lf 107764958093380) (lf 16376438980) (lf 16376438980)) (node (lf 3424565) (lf 120956211920916) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3539313) (lf 118759201898546) (lf 1204363)) (node (lf 131954281660560) (lf 138548935098396) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 9298023803242437673012) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 16376389748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944059559947) (lf 810737553593761820) (lf 972886378411655238) (lf 15944059559947)) (node (lf 66524279136309) (lf 117660629778496) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 1116998268757901376) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329366109) (lf 990866692060708872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966516703364) (lf 123156241842260) (lf 98966516703364) (lf 98966516703364)) (node (lf 17248559289) (lf 810733700471226396) (lf 17248559289) (lf 17248559289)) (node (lf 778319) (lf 1080987069562355808) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 8855256889685120040976) (lf 2214830097) (lf 2214830097)) (node (lf 972888033719779464) (lf 981890277923356712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1826828) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 8117396146029278461990) (lf 3178821) (lf 3178821)))) (node (node (node (lf 565253) (lf 3416479) (lf 101162318168120) (lf 565253)) (node (lf 6863008549520194945170) (lf 98967723868206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158341) (lf 8855364995867386429492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 7969660047360073564168) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 109962102112296) (lf 14093533264) (lf 11745239183)) (node (lf 1116998273120780468) (lf 1671252) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733439179) (lf 963882483865796680) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 11140382732) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 98965710602256) (lf 10537361547) (lf 10537361547)) (node (lf 112713432342661) (lf 900805693018800156) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764448) (lf 8265123242996786741326) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 828743700665794580) (lf 3522833) (lf 3522833))) (node (node (lf 160532187643908) (lf 8043681215233716191248) (lf 160532187643908) (lf 160532187643908)) (node (lf 129206509461643) (lf 131955086458920) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 11140956198) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 864770297789153296) (lf 891820483728162884) (lf 11208351879)) (node (lf 12416622771) (lf 12080283700) (lf 12416622771) (lf 12416622771)) (node (lf 48934106587207) (lf 9298023804341949300790) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 9002812823478508863496) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035389081661512712200) (lf 100066497560630) (lf 120960372670546) (lf 10035389081661512712200)) (node (lf 1532085) (lf 15033172052) (lf 1532085) (lf 1532085)) (node (lf 53332555817045) (lf 1117002666804412488) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 1098979471933243404) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875768844) (lf 7084252365015470014480) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393167559) (lf 1080949679992766492) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 1117024657037197396) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981531652258) (lf 9150512881256066826256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644899552838074382) (lf 7600869301964008489006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200723024) (lf 990899676537126980) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3293529) (lf 972888576092618794) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 8117396152626348228658) (lf 155659)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 819754093865517108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727597867123) (lf 990910671653404760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 900799099506311300) (lf 1671363) (lf 134153572876356) (lf 900799099506311300)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 927853686309896256) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599027) (lf 972852292208951304) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 13691543636) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 900805692213231644) (lf 1564855) (lf 1564855)) (node (lf 139103322218653) (lf 119860458373204) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018081) (lf 884748) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 918829991159250960) (lf 1564833) (lf 1564833)) (node (lf 48933703852101) (lf 900819985864507432) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 891787499385962504) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 134150351650836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3342709) (lf 7748515317645549535288) (lf 1597587)) (node (lf 63225878454323) (lf 12482723880) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089990970954113218) (lf 8043681235024925491252) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 74772159496200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094371930122) (lf 864776894858919964) (lf 134153707094086) (lf 1206980094371930122)) (node (lf 35737953542185) (lf 136352327729216) (lf 35737953542185) (lf 35737953542185)) (node (lf 136354476007638) (lf 9150548936441364922432) (lf 136354476007638) (lf 136354476007638)) (node (lf 139105067245789) (lf 747678904554258444) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 138549404860500) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 9297969746852769595420) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1135039061183922288) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 81369229508628) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 7379562399781945344016) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 112163608395816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 972858889748545556) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 7969876236634862157862) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107762072748165) (lf 3359103) (lf 115461069619256) (lf 107762072748165)) (node (lf 8929061901273685835922) (lf 11677630510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672078421) (lf 1080962874132299828) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 9002677715489687502856) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 117658683621416) (lf 14496235600) (lf 11745222791)) (node (lf 32439015923739) (lf 16107798640) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1117004871196672072) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 134148203560972) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 109960827043856) (lf 14698111123) (lf 14698111123)) (node (lf 918844288368394372) (lf 9298059818845317169180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 101165002326036) (lf 3326229) (lf 3326229))) (node (node (lf 160535408967684) (lf 9298059812248247402512) (lf 160535408967684) (lf 160535408967684)) (node (lf 8634004080183119200394) (lf 1080977167783411752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 882810542673657912) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 11945787434) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 89619862028304) (lf 111063828348996) (lf 13356032135)) (node (lf 16443154611) (lf 131953475846196) (lf 16443154611) (lf 16443154611)) (node (lf 103366625961301253300994070) (lf 1008906378532257846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956283577) (lf 101164197019656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 981886984287633466) (lf 1098993765584830546) (lf 1204243)) (node (lf 1581237) (lf 119861129461846) (lf 1581237) (lf 1581237)) (node (lf 51133398294557) (lf 8265123239698251857992) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 13288128524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813397) (lf 8264843985735028801552) (lf 10805813397) (lf 10805813397)) (node (lf 118210990497927) (lf 927837185984806952) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 9150593984532266614870) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 990873288056635412) (lf 3326247) (lf 3326247))) (node (node (lf 3825541159) (lf 1080943082922999824) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 7379562416274619760686) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 107764958199876) (lf 7852679251) (lf 7852679251)) (node (lf 3473755) (lf 118753162035242) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 9002893911361545863218) (lf 1138821)) (node (lf 1581231) (lf 13691486236) (lf 1581231) (lf 1581231)) (node (lf 50033618231379) (lf 7379562419573154644020) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 118754504335448) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1138699) (lf 14362894422) (lf 945864778902536262) (lf 1138699)) (node (lf 7010591510958326464662) (lf 119859250413626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1080976073640771648) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 1098953083654373384) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 131955086876784) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441222253865320504) (lf 1008892084880736284) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1135030266232520860) (lf 138552156323924) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248821441) (lf 6567788569145960087572) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 810727103401459728) (lf 1564827) (lf 1564827)) (node (lf 12101460473106039095304) (lf 900822184887795752) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15503777959) (lf 9127583752) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 11140415526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 882806689282687032) (lf 1409359877)) (node (lf 102816619602099) (lf 13825065000) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 927853685504589876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980596) (lf 1098953083653816328) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973579) (lf 1008895937198424092) (lf 8117540281008563880010) (lf 1140973579)) (node (lf 11511056563710617616424) (lf 13422461000) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1794139) (lf 9150566950839874437184) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 945837291111350284) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642887) (lf 1080987066810892384) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 7600923335263932383260) (lf 1728707) (lf 1728707)) (node (lf 106389051217826615441096736) (lf 1008919572671791182) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195149) (lf 7231925398996240449556) (lf 3195149) (lf 3195149))) (node (node (lf 12953329809) (lf 7896071233846752313360) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 981894675969933352) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399517284) (lf 14966489108) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424585) (lf 111061815083046) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 972878681830260792) (lf 4764803079)) (node (lf 64325255864371) (lf 136351119769646) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 8265123228703135580212) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 882780298319052808) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 138549404860456) (lf 120953527566416) (lf 1187857)) (node (lf 12550824091) (lf 117661569302606) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855771) (lf 8265069196502723313736) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 97863783038988) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 117657408552976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1080976071224852508) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 9298239990318203011150) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 7748515297854340235284) (lf 3490077) (lf 3490077))) (node (node (lf 30239724199943) (lf 1008918476381487120) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758972100) (lf 136347495596072) (lf 13758972100) (lf 13758972100)) (node (lf 16040714415) (lf 14966784056) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 101160438923306) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133315338247) (lf 1134996725959720976) (lf 13153992772) (lf 40133315338247)) (node (lf 134702591025301) (lf 105565330604086) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 918844287629197370) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284664) (lf 882780299124572168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422740499) (lf 927847087293972544) (lf 14496399448) (lf 3422740499)) (node (lf 1482909) (lf 138552827412566) (lf 1482909) (lf 1482909)) (node (lf 68725987057693) (lf 9150593976835685220424) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 118753162035212) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 810727101253877776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489772093634) (lf 864790088797028392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 9150666044325327929434) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7969939277134040809492) (lf 3309867) (lf 3309867))) (node (node (lf 1333096278779019272) (lf 8855419019271705673744) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1071978770998018190) (lf 7600959373956556062766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 13288333382) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 972892974139195434) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 990889780731052082) (lf 1138823)) (node (lf 16174669969) (lf 119857237147676) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222141603906) (lf 7896071253637961613364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 1564780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033517067) (lf 16644333688) (lf 1098987168514834502) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 963875879145603136) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846119099) (lf 118756383326216) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 1080977171206242382) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559289) (lf 8264925057125391384604) (lf 17248559289) (lf 17248559289)) (node (lf 1826911) (lf 1135024767532761174) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 7969741118750436147220) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 8855247882485865283600) (lf 1564815) (lf 1564815)) (node (lf 119310502125705) (lf 112163071459368) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 107764957872140) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 97867675353126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106501) (lf 3187075) (lf 111063023042616) (lf 106501)) (node (lf 133602810945683) (lf 15033172008) (lf 133602810945683) (lf 133602810945683)) (node (lf 48933972369429) (lf 1135019268364009524) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239495) (lf 98966985670696) (lf 13556875338) (lf 3154239495)) (node (lf 136902151184567) (lf 131954818023496) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 9298239982621621616704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 81371108376588) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 1135043456478969976) (lf 3959660571) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 8855301932278463594524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345474265) (lf 8265105228598277226574) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326221) (lf 7969795161945964691476) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 9298023783451228373008) (lf 1368227) (lf 1368227)) (node (lf 120410282221707) (lf 1135017065582231592) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211047) (lf 105015708942378) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 8117540261217354580006) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 9003002001051137835064) (lf 9597689991)) (node (lf 3825639445) (lf 105565196386356) (lf 3825639445) (lf 3825639445)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 9127149576) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44532435656717) (lf 864790088998453300) (lf 134148204101712) (lf 44532435656717)) (node (lf 1126004372998078618) (lf 136353267253326) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 963880277192114248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 972878680487821324) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 136349106503696) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 8855364982673246896156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1080983764853276756) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912193109417990) (lf 927820693713305616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 1135026961187029032) (lf 1695823) (lf 1695823)) (node (lf 70926084186193) (lf 891820484734795844) (lf 70926084186193) (lf 70926084186193)) (node (lf 3424597) (lf 1098979471933243434) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605864921497911300) (lf 12080930868) (lf 115461874925636) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 12214501430) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 918844288031850560) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180837560) (lf 882780301003620360) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013707411) (lf 1080969474624847936) (lf 16375513196) (lf 12013707411)) (node (lf 1135012671697354908) (lf 138553095848026) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 123709890977997) (lf 9298276015816687157320) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034753) (lf 990907372917112844) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 927820693310341136) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 98961684070440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 9298276037806919712880) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 9002956945263654748180) (lf 3506479) (lf 3506479))) (node (node (lf 1342130966965346314) (lf 9150593946049359642640) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 44535523123217) (lf 1117004869451841582) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 14966931530) (lf 16443662515) (lf 16443662515)) (node (lf 3375457) (lf 118754504278058) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 7231952437086679138354) (lf 90117)) (node (lf 11142328850567594852366) (lf 10469310492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 8855401021365870575662) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 14093639762) (lf 16309182643) (lf 16309182643))) (node (node (lf 110510650499205) (lf 12885450816) (lf 120959433146436) (lf 110510650499205)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 8855337980866691924032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332411) (lf 7748542312855034740744) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 1008916278633300040) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 138554572243056) (lf 516143) (lf 516143)) (node (lf 139103053766813) (lf 1117005970976735310) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 1098997064119549964) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 1134986279256391696) (lf 1319067) (lf 1319067)) (node (lf 48933703852103) (lf 1135006070465789992) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 115461539487826) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 990873289130475540) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3228021) (lf 9002983983354093436978) (lf 1335435)) (node (lf 1466419) (lf 11677319208) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 918844287226544180) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 666607512983797768) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559941) (lf 819744752848519196) (lf 120959567364166) (lf 15944059559941)) (node (lf 35737953558569) (lf 119859653066816) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043081) (lf 1135012667535818816) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419804) (lf 9003001974662858768392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 123158389325908) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 8043591149838238384156) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1117015866581385312) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 801722100888190996) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 9297978747454954586128) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303624) (lf 1008911876090232872) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250187) (lf 134153237331980) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 101166210285606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 1098979471933440056) (lf 10000343173)) (node (lf 8929061901273753084066) (lf 102266258800686) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 46734814781461) (lf 9298086853637220974644) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 8117233999950018412552) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 13691543592) (lf 115455969345616) (lf 13892722831)) (node (lf 136352328261814) (lf 14362968150) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003542139091) (lf 981896882375311432) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 1098969576328445964) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 100065222246416) (lf 12550643867) (lf 12550643867)) (node (lf 125907571875973) (lf 8043681221830785957916) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 8855419053356566134862) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178773) (lf 7748461254658811691028) (lf 3178773) (lf 3178773))) (node (node (lf 160535408967720) (lf 8265042144118633463824) (lf 160535408967720) (lf 160535408967720)) (node (lf 129207314768011) (lf 138552156323880) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 12819251250) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 134151559610406) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355835527) (lf 900809545336029200) (lf 108864805060676) (lf 13355835527)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254355) (lf 918844287360761910) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 7231952413996934955016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956873) (lf 1135007172595253302) (lf 9003002015344788996178) (lf 9731956873)) (node (lf 1532061) (lf 16107044948) (lf 1532061) (lf 1532061)) (node (lf 68725987057755) (lf 1135017065582329928) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 945863679390810124) (lf 2023615) (lf 2023615))) (node (node (lf 10537361557) (lf 7379400270195359711248) (lf 10537361557) (lf 10537361557)) (node (lf 127007486189767) (lf 1134992876326518812) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 1135039055815114836) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 111060607123476) (lf 3326245) (lf 3326245))) (node (node (lf 1035923583015338118) (lf 9298086833846011674640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 8264952088618760306734) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706640) (lf 13154902084) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3359067) (lf 990902974870536234) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3178861) (lf 101167015591986) (lf 548883)) (node (lf 16040452239) (lf 102265050841116) (lf 16040452239) (lf 16040452239)) (node (lf 12396716465226540187664) (lf 7896026217641687826484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 66528306159701) (lf 14497079384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 109960357789828) (lf 13825761358) (lf 1098986069003436100) (lf 109960357789828)) (node (lf 135802102669479) (lf 13691732026) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 112163071623232) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599019) (lf 990866690986868744) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509587) (lf 13691805780) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564847) (lf 112160655343644) (lf 1564847) (lf 1564847)) (node (lf 139103053652125) (lf 123158993305684) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249018049) (lf 16375513100) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 7084360451406527102992) (lf 1826977) (lf 1826977)) (node (lf 44535120437257) (lf 100061195714600) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 945830694914506760) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1098959680724369428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7969876246530466807864) (lf 7158066364012550996100)) (node (lf 11289668611578937106450) (lf 12885426216) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 981902380672499858) (lf 8265042163909842763828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298276040563618513076) (lf 972852292208394248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1206980094170578948) (lf 927831143905607708) (lf 945866977925791818) (lf 1206980094170578948)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221000) (lf 9298122889031309770816) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599029) (lf 81366679191564) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 1008923975214694486) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 7084369465202851627036) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1135043459230433400) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 9932455956) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 918839886764048400) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 927851479636181032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 990873288258060308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 107763280150566) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3383707) (lf 9002956965054864048184) (lf 1105927)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 1135006070466052148) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 91268592222216) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 123156241842216) (lf 118754504278096) (lf 13892706439)) (node (lf 67623924949035) (lf 16644669560) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 1135019269706186824) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 882803388063301644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 13691387920) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 112160655704092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 828743702544842772) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 927853683088670736) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 1135020364117164072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 945860937456959544) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 1098976173398310954) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7305658333200028598407) (lf 1008895936393117712) (lf 9002920942854914785348) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 136351522422836) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 1116992771199762486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 828737105475076104) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1543675923) (lf 1080966176089964602) (lf 120960775323736) (lf 1543675923)) (node (lf 16980123829) (lf 123159664394326) (lf 16980123829) (lf 16980123829)) (node (lf 68725718605853) (lf 9150566955237920948296) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 108858899480588) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 8855139796094808195088) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 963865983540641832) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 8855446081551400173658) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 9932767252) (lf 3424553) (lf 3424553))) (node (node (lf 2751782921) (lf 1116971880478834704) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998051014) (lf 864786791604420654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 107759388057668) (lf 7852679219) (lf 7852679219)) (node (lf 3490139) (lf 120952453726250) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 108863597101106) (lf 1204357)) (node (lf 1433745) (lf 113260167282716) (lf 1433745) (lf 1433745)) (node (lf 47834460741651) (lf 918839889179967540) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528305913909) (lf 14765514844) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1812045835) (lf 14631067738) (lf 990900775847329862) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 927847081992372288) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 8117513223126915891208) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 113260637093966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11806492703664705568800) (lf 1134992876326158364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9298167940976811278492) (lf 981902380201885782) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9482761497348356702400) (lf 6789149498030877360148) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826971) (lf 7896017190651223769104) (lf 1826971) (lf 1826971)) (node (lf 12101460473106039078920) (lf 1008908577555300392) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1108016365720617126) (lf 14966390792) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375425) (lf 1098969576328478758) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73733) (lf 3449251) (lf 9002893914660080746552) (lf 73733)) (node (lf 100617462112403) (lf 688168) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076883) (lf 112162266316852) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748852) (lf 666607514460258312) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1140973575) (lf 1080953531236483100) (lf 118760812511306) (lf 1140973575)) (node (lf 94300641436780481776877608) (lf 117661166649416) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 51133398278219) (lf 9298140903429819285568) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 972858889278226444) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429905047) (lf 1117015863829921888) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 864776895999770652) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537184) (lf 1080977167783460942) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 8043645186436697161744) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 1008916274136809512) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441600868452) (lf 81371108990996) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457353) (lf 972868784883367974) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 9002983986652628320312) (lf 2617434119)) (node (lf 3557187605) (lf 138550143057966) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045637) (lf 8855419039062914973748) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 74772159741960) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9346855575561) (lf 138546787147816) (lf 1098999263142838352) (lf 9346855575561)) (node (lf 16845856947) (lf 119860592590926) (lf 16845856947) (lf 16845856947)) (node (lf 138003407790235) (lf 8855365006862502707272) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 882806686598234124) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 119856431841296) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 1135019266753396764) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 9298276019115222040654) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 7969876226739257507860) (lf 3522845) (lf 3522845))) (node (node (lf 56628003266567) (lf 1080976070419546128) (lf 56628003266567) (lf 56628003266567)) (node (lf 14765629642) (lf 138546787287080) (lf 14765629642) (lf 14765629642)) (node (lf 8855513644349823500462) (lf 105015709368376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 990893079265738794) (lf 3277139) (lf 3277139)))) (node (node (node (lf 22541129293829) (lf 10940022812) (lf 1098986069003206724) (lf 22541129293829)) (node (lf 16443154581) (lf 109963377180726) (lf 16443154581) (lf 16443154581)) (node (lf 119311441748119) (lf 900822185693216826) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 7748515291257270468616) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570453523) (lf 105564055699520) (lf 134154915053656) (lf 5570453523)) (node (lf 2072757) (lf 123159932829786) (lf 2072757) (lf 2072757)) (node (lf 68725718556701) (lf 9298167929425630068808) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 655372) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 864770297587630096) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 900818886352863272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 9298239996915272777818) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8117513229723985657876) (lf 3359023) (lf 3359023))) (node (node (lf 58827831894059) (lf 9150566924451595370512) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 9150485876150976970798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 14966898758) (lf 16577896691) (lf 16577896691)) (node (lf 3293533) (lf 14093533226) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 11946033202) (lf 1204359)) (node (lf 1581201) (lf 123155772080156) (lf 1581201) (lf 1581201)) (node (lf 102158438002440724053245970) (lf 8043645206227906461748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 884831) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624270987) (lf 16912769148) (lf 115462009143366) (lf 13624270987)) (node (lf 1515577) (lf 13691781184) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 981890277923520576) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 972852293551194120) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 1117005968225271886) (lf 98966516703378) (lf 98966516703378)) (node (lf 1581217) (lf 7084360458003596869660) (lf 1581217) (lf 1581217)) (node (lf 794719) (lf 1008926176989413466) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 8117315071340380995604) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 9297969740255699828752) (lf 1826959) (lf 1826959)) (node (lf 119310502109321) (lf 927847081589604392) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 115461539381260) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 801732000385220646) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 909828287046959160) (lf 4630618117)) (node (lf 102816619585683) (lf 16107044904) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 927840484922605620) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 7453151213295266594824) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 98960543219752) (lf 134153975529546) (lf 5301985295)) (node (lf 136902151184565) (lf 136352864600136) (lf 136902151184565) (lf 136902151184565)) (node (lf 104575551798932480008470554) (lf 9298276011418640646208) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056887) (lf 1098959680723648524) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 85771570872336) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 9298023790048298139676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 8855401038958056620110) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375377) (lf 97866467393556) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 918844284810625040) (lf 1466531) (lf 1466531)) (node (lf 129206375243915) (lf 113263388508200) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584211023) (lf 107764957872170) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 118758396592166) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 89619861667856) (lf 12348915768) (lf 10134560903)) (node (lf 7852204085) (lf 109963242962996) (lf 7852204085) (lf 7852204085)) (node (lf 102762974726248130400632900) (lf 9298239976024551850036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466033208) (lf 1098953083654062088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10035389073414974177288) (lf 1008905283517022260) (lf 8117540285406610391122) (lf 10035389073414974177288)) (node (lf 12953542837) (lf 138552290541646) (lf 12953542837) (lf 12953542837)) (node (lf 9224371956933029609626) (lf 981894675970031688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 990893079265738764) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875818004) (lf 138548129792016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217785703672605851654) (lf 9150512887853136592924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 1135026961187029076) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 891794095449096212) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 8043708236831480463376) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 1080987063388209192) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723052) (lf 945863686705791044) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359063) (lf 107757508788266) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152082650513412) (lf 12080144436) (lf 9002956971651933814852) (lf 9740205152082650513412)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 7600959383852160712768) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 9002893888271801679880) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 1116998271643877440) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 139103322218715) (lf 113263388557390) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 14093533196) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 79170474672144) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 963869282075574312) (lf 1646665) (lf 1646665)) (node (lf 958565) (lf 105013293342740) (lf 958565) (lf 958565)) (node (lf 3162419) (lf 8117540251321749930004) (lf 3162419) (lf 3162419))) (node (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 9298086850338686091310) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 1564752) (lf 16577880275) (lf 16577880275)) (node (lf 3408225) (lf 14764703786) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 828760193340211250) (lf 90119)) (node (lf 11142328850567594819598) (lf 95667980976156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843385361) (lf 8265123225404600696878) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 14966997074) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79174032212100) (lf 13423108168) (lf 9003002007648207601732) (lf 79174032212100)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 9150485886046581620800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266875) (lf 111059801817096) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161436819) (lf 1080973872671359048) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 138555109113976) (lf 1581247) (lf 1581247)) (node (lf 139103322218701) (lf 1135020369486250062) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050849) (lf 14764703756) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 7084333429808762830864) (lf 1319063) (lf 1319063)) (node (lf 44535120453641) (lf 837769590141796392) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 1564767) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 9003001981259928535060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3277173) (lf 134152364916786) (lf 1597579)) (node (lf 32439284441139) (lf 12080021544) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 7600959377255090946100) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 828737101985054728) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887580933094851559428) (lf 837759151358033948) (lf 990900776921169990) (lf 9887580933094851559428)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930377) (lf 8043744292016778559552) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020102025499227619420) (lf 9127690248) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838659603) (lf 131952334995540) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 8264952078723155656732) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 1135030265090900064) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 828743699055067156) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 7084387473004291375120) (lf 6509830173) (lf 6509830173)) (node (lf 118760746287240) (lf 1080969471201902632) (lf 118760746287240) (lf 118760746287240)) (node (lf 137454927306954) (lf 882810540257738772) (lf 137454927306954) (lf 137454927306954)) (node (lf 3227973) (lf 828753598149492774) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 7969939296925250109496) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 105564793733166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158293) (lf 981883680853753908) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 81372987424776) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 113260637044776) (lf 1098993765584617552) (lf 11745222795)) (node (lf 136352328261812) (lf 14631403610) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510733439131) (lf 1008918480139583560) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 97859890659340) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 102264245534736) (lf 14698127515) (lf 14698127515)) (node (lf 125907840311429) (lf 8265042150715703230492) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 9150566958536455831630) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277077) (lf 7969822183543728963604) (lf 3277077) (lf 3277077))) (node (node (lf 160535408869380) (lf 8855337954478412857360) (lf 160535408869380) (lf 160535408869380)) (node (lf 8634058124478226456770) (lf 113255335444520) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 11946156082) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 1098969576329019430) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 112161125957648) (lf 9002902928456405270596) (lf 11208417415)) (node (lf 134702591025331) (lf 119858847760436) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587159) (lf 900819986669961270) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 7748461248061741924360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715081) (lf 864793393975787578) (lf 14093746258) (lf 10805715081)) (node (lf 2072763) (lf 16643981396) (lf 2072763) (lf 2072763)) (node (lf 53332555816989) (lf 8043744296414825070664) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 13153894412) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 702640712344371216) (lf 121506572230805) (lf 121506572230805)) (node (lf 113812943986823) (lf 8855446047466539712540) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 8265123247394833252438) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 945837291111841812) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 981863889644453904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 819750795330633774) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843694) (lf 13154115652) (lf 17181843694) (lf 17181843694)) (node (lf 3391835) (lf 13556596778) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244397) (lf 828760195219259442) (lf 9518817189505810874372)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078722576) (lf 7084387492795500675124) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 68727597867093) (lf 14496292952) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 109960827576454) (lf 1335380) (lf 909835981749305414) (lf 109960827576454)) (node (lf 100617327796375) (lf 113262180548666) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 963882483328925760) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 9127460872) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 119860458971226) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 927827290380107804) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520908) (lf 131955086458964) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17248952545) (lf 134148204101644) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 7379508356586416799760) (lf 1269911) (lf 1269911)) (node (lf 48933166948361) (lf 1135007169977434152) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 972852292678778888) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 801731996492840998) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3375481) (lf 8117450199120411656248) (lf 1089541)) (node (lf 11289920813158069854226) (lf 13422362664) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089988771729391762) (lf 8855337974269622157364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863540) (lf 9126903816) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1206980094371930116) (lf 89620667334684) (lf 990902974870585418) (lf 1206980094371930116)) (node (lf 66524279119913) (lf 13691846728) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570696) (lf 8265123235300205346880) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599005) (lf 828743699054886924) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 1008926174237950042) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 7084387479601361141788) (lf 1630403) (lf 1630403)) (node (lf 53332555800657) (lf 963883575726997582) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 1098959680723828756) (lf 3326217) (lf 3326217))) (node (node (lf 10805813393) (lf 7600923328666862616592) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 109956800512040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 12819005460) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162439) (lf 108862791794726) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 8117540271112959230008) (lf 1543577607)) (node (lf 3825639475) (lf 123156980039726) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610181) (lf 8265105214304626065460) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 747672312182259720) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 131952334995496) (lf 1098997064119550032) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 16913105020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003407855819) (lf 927851480038883400) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 97861903990796) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 113259361976336) (lf 14698111115) (lf 14698111115)) (node (lf 1026930679425286276) (lf 981896879422521372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 9298167932724164952142) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 9002839851673342902292) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 112159850397712) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 123151745450024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 990896933730746424) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 882806686598234154) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 972885277557784644) (lf 1122313)) (node (lf 12416622741) (lf 138550545711156) (lf 12416622741) (lf 12416622741)) (node (lf 103367511432038939215052822) (lf 864793388674187322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956054201) (lf 9002839845076273135624) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422724115) (lf 1116994973108994106) (lf 990910672525819992) (lf 3422724115)) (node (lf 1581213) (lf 131955757547606) (lf 1581213) (lf 1581213)) (node (lf 68725987057749) (lf 9298140907827865796680) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 13556596748) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832378013) (lf 9150287701274697891856) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 819754091852234792) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 9150593986731289870426) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 81371108868116) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174537) (lf 1134986279256752144) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 8855301942174068244526) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 1098986074036666436) (lf 7986896947) (lf 7986896947)) (node (lf 3539291) (lf 655402) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 9002902918560800620594) (lf 1335429)) (node (lf 1974447) (lf 10469670940) (lf 1974447) (lf 1974447)) (node (lf 63228026200147) (lf 7600923348458071916596) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727329169461) (lf 14764728412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2885787659) (lf 15033720928) (lf 13288210502) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 131953878499386) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 8265069192104676802624) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250203) (lf 115457848393736) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 981897979403911246) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441222253865320480) (lf 6641611578635998052380) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1135028616763637916) (lf 1008923977966157910) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 8043591143241168617488) (lf 1237135) (lf 1237135)) (node (lf 119310502125765) (lf 1116994970222805032) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 105013292728332) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 6789203551122010554406) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 108863999754296) (lf 4630585349)) (node (lf 133602945179827) (lf 14362001448) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 1008918478797406260) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 1116982328255512604) (lf 972888577434910794) (lf 3154255887)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (node (lf 67626206978123) (lf 8855446067257749012544) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980549853) (lf 990873288056143884) (lf 16980549853) (lf 16980549853))) (node (node (lf 963870385950048390) (lf 1135030262339436640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565910847266882) (lf 8043645193033766928412) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 106390194929471084095471648) (lf 1117005965339295822) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260685) (lf 801722102901522452) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 113813212455051) (lf 1080973869248479272) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 12819152934) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 11140726822) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 120958627840056) (lf 4765048839)) (node (lf 7852171315) (lf 100067638165556) (lf 7852171315) (lf 7852171315)) (node (lf 51132995510293) (lf 9298140896832749518900) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515480) (lf 972852292208640008) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 44531361898509) (lf 819754099167117364) (lf 884816) (lf 44531361898509)) (node (lf 16845856923) (lf 123159127523406) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675210) (lf 9150512912042392404040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 101160438923276) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 123154966773776) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883271) (lf 927827290783072284) (lf 56630687883271) (lf 56630687883271)) (node (lf 942147) (lf 1008923970718318676) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 8117450179329202356244) (lf 3359007) (lf 3359007))) (node (node (lf 10847144912193109426215) (lf 1117004867438575632) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120960038027460) (lf 1008923970718318632) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 1098979471933300792) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 12348489770) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926016521) (lf 1335336) (lf 7969939303522319876164) (lf 40134926016521)) (node (lf 1098979476296319124) (lf 13691699254) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415303) (lf 927843783457488954) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521802424) (lf 7969876220142187741192) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 981890277923381312) (lf 14764834908) (lf 10134659219)) (node (lf 16980025501) (lf 131956025983066) (lf 16980025501) (lf 16980025501)) (node (lf 12839492374438441861204) (lf 9150666034429723279432) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034801) (lf 134148203872268) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 900799095143464976) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 112162266054696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 9150666047623862812768) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 115458653700116) (lf 3440943) (lf 3440943))) (node (node (lf 1342104577880973322) (lf 9298140877041540218896) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 53331750412361) (lf 927853685101936686) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 13557555274) (lf 16846332147) (lf 16846332147)) (node (lf 3342685) (lf 990910671452045354) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 97863783284786) (lf 1335431)) (node (lf 1974465) (lf 131951865233436) (lf 1974465) (lf 1974465)) (node (lf 102158438020455122562727954) (lf 8265006135112823734324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 16376127604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 89620666974236) (lf 8117540278809540624454) (lf 13624369291)) (node (lf 35737953558581) (lf 113262583201856) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987481672) (lf 1008911876090396736) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2072701) (lf 9002983960264349253640) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 1135020366734786638) (lf 98966046916740) (lf 98966046916740)) (node (lf 2105537) (lf 7379508363183486566428) (lf 2105537) (lf 2105537)) (node (lf 778331) (lf 1080983771027472474) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 91269397528596) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 6863008529720864587792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 105558753935400) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960491) (lf 1564684) (lf 7449960491) (lf 7449960491)) (node (lf 3522881) (lf 9002812839971183280166) (lf 3522881) (lf 3522881)))) (node (node (node (lf 172037) (lf 3375485) (lf 945857082321141816) (lf 172037)) (node (lf 133603213631667) (lf 16643981352) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 8043708256622689763380) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 666607517010395144) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 105564055535656) (lf 972892974139195472) (lf 9731956875)) (node (lf 105565532897460) (lf 138551887888456) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608357357961242) (lf 927853686846767176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 801731996492808204) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 9664004112) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 918844285615931420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345474209) (lf 9150548944137946316878) (lf 141302345474209) (lf 141302345474209)) (node (lf 3457297) (lf 801722104780570644) (lf 3457297) (lf 3457297))) (node (node (lf 3557105669) (lf 7600959357463881646096) (lf 3557105669) (lf 3557105669)) (node (lf 129207314800843) (lf 13690896424) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1564714) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 972868786225610790) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 134152767569976) (lf 11208302727)) (node (lf 7852171285) (lf 13691682868) (lf 7852171285) (lf 7852171285)) (node (lf 102762089264516544363790356) (lf 7379535399074901999670) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872528070710259286072) (lf 97865662087176) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10035389081661512728588) (lf 837769597188259894) (lf 972892975481421906) (lf 10035389081661512728588)) (node (lf 1581243) (lf 14362001492) (lf 1581243) (lf 1581243)) (node (lf 9224371956382669815962) (lf 1008916274136907848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 12348489740) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875817996) (lf 702640709391581200) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821732469624815622) (lf 9298086840443081441308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1080987063388209236) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 108861583835156) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 8265069165716397735952) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929465358) (lf 1135030259721961512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662171728) (lf 945863680263340100) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3408215) (lf 13153894442) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152083120300038) (lf 12215148598) (lf 8117540277710028996676) (lf 9740205152083120300038)) (node (lf 65424633258023) (lf 119858981978166) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 900825484228100160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615731) (lf 891787498379329544) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 136354475212896) (lf 532543) (lf 532543)) (node (lf 123709890977949) (lf 981897982155374670) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 1098993765584617484) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 963849490866176016) (lf 221199) (lf 221199)) (node (lf 44535120453701) (lf 981883680853491752) (lf 44535120453701) (lf 44535120453701)) (node (lf 827461) (lf 105015306608690) (lf 827461) (lf 827461)) (node (lf 3195187) (lf 118757188632596) (lf 3195187) (lf 3195187))) (node (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 963865983540953134) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 778320) (lf 16577880243) (lf 16577880243)) (node (lf 3440993) (lf 120953527566378) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 7969822200036403380274) (lf 155655)) (node (lf 11745419407) (lf 98966515908636) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192721) (lf 9298167915131978907694) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 115455969452114) (lf 2007157) (lf 2007157))) (node (node (lf 900799099506311300) (lf 1671331) (lf 13154222148) (lf 900799099506311300)) (node (lf 135802102669491) (lf 105565599039546) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 9298059838636526469184) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 945830694042075144) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 113263389204558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 864776894657396764) (lf 1564859) (lf 1564859)) (node (lf 123709890863261) (lf 117661435084884) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249018097) (lf 1098999263142838284) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 7379481334988652527632) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 864791188308672552) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 882780300131205128) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 9932996628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3309941) (lf 882806687403638840) (lf 1335443)) (node (lf 32439150206995) (lf 12214255656) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605361344659) (lf 900818887158333492) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205941) (lf 882780298318807048) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1206973497100812292) (lf 864780749122306076) (lf 13288439878) (lf 1206973497100812292)) (node (lf 66524279136297) (lf 131954281152576) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159866687688) (lf 8855401031261475225664) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020102025499227553884) (lf 134149546344456) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838659591) (lf 136350381572180) (lf 5838659591) (lf 5838659591)) (node (lf 614467) (lf 8855247889082935050268) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 1117024662674407536) (lf 1827031) (lf 1827031)) (node (lf 3408135) (lf 909808493555695636) (lf 3408135) (lf 3408135))) (node (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1135012667535654952) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 945837291984273428) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 9002839861568947552294) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 8117513249515194957880) (lf 13221666949)) (node (lf 8929061900174174208146) (lf 13691633710) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076869) (lf 1008905279020630068) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 666607518889443336) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 10939433000) (lf 990910671452045392) (lf 13892706443)) (node (lf 1531963) (lf 15034056800) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1080976074177642568) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 344076) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649893058) (lf 8855337961075482624028) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564909216) (lf 9298140911126400680014) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293461) (lf 8117396136133673811988) (lf 3293461) (lf 3293461))) (node (node (lf 1315106070263562244) (lf 9150485859658302554128) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8043708269824413548682) (lf 1008919572671741992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 14966734898) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 97861903990826) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 909834882237677636) (lf 13355901063)) (node (lf 12148170901) (lf 123157382692916) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151174) (lf 927841584434233398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283609) (lf 8117396129536604045320) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 87970662170760) (lf 102265520816186) (lf 134154512400466) (lf 87970662170760)) (node (lf 16980074653) (lf 16912449620) (lf 16980074653) (lf 16980074653)) (node (lf 68725718605909) (lf 8265105225299742343240) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 1098986069003108364) (lf 1958079) (lf 1958079))) (node (node (lf 14832345243) (lf 7895909104260166680592) (lf 14832345243) (lf 14832345243)) (node (lf 127008023060679) (lf 9150666010240467468316) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 9150566962934502342742) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 972858889278717972) (lf 3211559) (lf 3211559))) (node (node (lf 8486322024707295297670) (lf 1008885487811330064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 7379535394676855488558) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 14966882372) (lf 1990771) (lf 1990771)) (node (lf 3440987) (lf 115454224498730) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 107764085456946) (lf 1106053)) (node (lf 1071961176664227982) (lf 109961632350236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 8264979113515059462196) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 14967046232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 109960827576452) (lf 14362632278) (lf 111063962566726) (lf 109960827576452)) (node (lf 135801968418983) (lf 12482936890) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348809) (lf 1008918479602712640) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 74774039101448) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 123158993854560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441187619047669792) (lf 85767544438812) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1008927827197264028) (lf 136353133035604) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17248952513) (lf 747678904822841364) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 7600869285471334072336) (lf 1269903) (lf 1269903)) (node (lf 48933703852041) (lf 864793387331960872) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 12818907144) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 828753594659717158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3408249) (lf 107764488110136) (lf 872488965)) (node (lf 11289920815357093109778) (lf 1671208) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1089990970752647314) (lf 9298059832039456702516) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1117027414004498612) (lf 74774038544392) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171471) (lf 981874339434151964) (lf 13556645962) (lf 1171471)) (node (lf 66524816023593) (lf 113263120072776) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354476007624) (lf 8855419045659984740416) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304224719069) (lf 882786895388639244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 7379562406379015110684) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 981897974504915022) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178765) (lf 6789203541226405904404) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 864770298930003984) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 963880277192015912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441600868458) (lf 9932890132) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211591) (lf 7748542329347709157414) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 118759604551736) (lf 2617319431)) (node (lf 31339638579221) (lf 131953073193006) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 9298122882434240004148) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 801715503818424328) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 136350381572136) (lf 14764703824) (lf 7600842263877932630150)) (node (lf 11585104751532957843482) (lf 13825114190) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 8043708267617806041160) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 11945787404) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 9664364560) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878448541828) (lf 1008918477186793500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876647) (lf 9150666037728258162766) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 882786896194338836) (lf 3473693) (lf 3473693))) (node (node (lf 56628003282983) (lf 981896878617214992) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849541) (lf 131948912214056) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 12819300408) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 909828284765110314) (lf 3195219) (lf 3195219)))) (node (node (node (lf 22541129293831) (lf 1116982327450206224) (lf 990899676335702084) (lf 22541129293831)) (node (lf 16443187381) (lf 102266795671606) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 8043645209526441345082) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 7305793433487435923464) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570207763) (lf 900825483422752832) (lf 9003002018643323879512) (lf 5570207763)) (node (lf 2072769) (lf 136353804124246) (lf 2072769) (lf 2072769)) (node (lf 53332555767837) (lf 8855446071655795523656) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 115454224498700) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345237) (lf 9297861653864642740240) (lf 14832345237) (lf 14832345237)) (node (lf 127007486173319) (lf 837768490630152232) (lf 127007486173319) (lf 127007486173319)) (node (lf 8929278100447367282850) (lf 9298167939321234718810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 1098959680724140052) (lf 3162411) (lf 3162411))) (node (node (lf 3825541129) (lf 8265123208911926280208) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998050958) (lf 918844286823890990) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 972886377539240006) (lf 8255332403) (lf 8255332403)) (node (lf 3178845) (lf 134148203872298) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 972875381953134642) (lf 1597573)) (node (lf 12953444497) (lf 117658213859356) (lf 12953444497) (lf 12953444497)) (node (lf 50033483997203) (lf 864790090139303988) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434676557187077582389300) (lf 14967079004) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5033271307) (lf 16107462768) (lf 108858899562566) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 136351925076026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 8855365002464456196160) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 9002956938666584981512) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 1008919577168183374) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581241) (lf 7084333436405832597532) (lf 1581241) (lf 1581241)) (node (lf 1135030266232406172) (lf 1117010369023246422) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3187075) (lf 747678907372978196) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 8264952072126085890064) (lf 1564823) (lf 1564823)) (node (lf 110514274869385) (lf 900825483422728232) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 105015708942348) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 8117369124431514189862) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 891813888537444408) (lf 1409392645)) (node (lf 133603213615283) (lf 14630469672) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610195) (lf 1080976072835465268) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147507) (lf 6789068426640514777096) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 1134996726765027356) (lf 120959835799626) (lf 5301739535)) (node (lf 136901614297269) (lf 123158724870216) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398212635) (lf 9298167925027583557696) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975708) (lf 9932275724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 1135039058432458864) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 8265006121918684200988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 106390194929471083827036192) (lf 1135020364117213262) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293453) (lf 7748434233061047418900) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453062800) (lf 8855301925681393827856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314784459) (lf 1117002666804314152) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 11140849702) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 115459861659686) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79187223900077411688054791) (lf 10939924496) (lf 990893080339775544) (lf 79187223900077411688054791)) (node (lf 64324987412501) (lf 102266661453876) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 8855446060660679245876) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 990866690986557448) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44531361882121) (lf 864790095440904244) (lf 16375513168) (lf 44531361882121)) (node (lf 138001260109979) (lf 131955220676686) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 9298086864632337252424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 945857082320945164) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 131951059927056) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 8265069172313467502620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13060808272824844976194) (lf 1008926169741606996) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490079) (lf 107762072190996) (lf 3490079) (lf 3490079))) (node (node (lf 10847144912192706764806) (lf 1135019265948090384) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14765629636) (lf 1008926169741606952) (lf 14765629636) (lf 14765629636)) (node (lf 62129856946257) (lf 1098983324787834936) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342675) (lf 101162317971498) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205138888510980100) (lf 11678277678) (lf 8117513256112264724548) (lf 9740205138888510980100)) (node (lf 1499191) (lf 113261912113206) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1008908577555513402) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315055288) (lf 107761266884616) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403094675) (lf 1008911880586788928) (lf 134155183489116) (lf 10403094675)) (node (lf 2072733) (lf 136354072559706) (lf 2072733) (lf 2072733)) (node (lf 12839492374438441861148) (lf 9298239987019668127816) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034785) (lf 972892974139195404) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 112159850037264) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 927840484519739432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893029) (lf 9298240000213807661152) (lf 893029) (lf 893029)) (node (lf 3457327) (lf 945837292856688660) (lf 3457327) (lf 3457327))) (node (node (lf 1342130966160039946) (lf 8855446040869469945872) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62127843434569) (lf 1008918478394753070) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 13556768842) (lf 16443662547) (lf 16443662547)) (node (lf 3318163) (lf 14496235562) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1098976173398556722) (lf 1597575)) (node (lf 1974417) (lf 136349911810076) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222074355730) (lf 8855301945472603127860) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320629) (lf 16375513183) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 111061010333835) (lf 85766403588124) (lf 118760544075846) (lf 111061010333835)) (node (lf 31339772813353) (lf 12885590080) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 1080969471202066496) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926889558125) (lf 120955406614536) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 810733704834072708) (lf 119857706909780) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526433) (lf 7600869292068403839004) (lf 12953526433) (lf 12953526433)) (node (lf 778327) (lf 1135026966556016730) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 747678909252026388) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 8264961079325340647440) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 963875879145439272) (lf 110514207752328) (lf 110514207752328)) (node (lf 7181262891) (lf 778252) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 12348686392) (lf 4630683653)) (node (lf 133602945163411) (lf 16912449576) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 8265069185507607035956) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 7748299118475156291592) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 105557613084712) (lf 990907372917112912) (lf 9731956871)) (node (lf 1116998273120780468) (lf 13826097230) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357895706) (lf 112163608494152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 828753594659684364) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 95667175669776) (lf 10537361555) (lf 10537361555)) (node (lf 125907840344261) (lf 7600959364060951412764) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942040) (lf 9298122896727891165262) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 7231952420594004721684) (lf 3490065) (lf 3490065))) (node (node (lf 6778429481) (lf 900799095949033488) (lf 6778429481) (lf 6778429481)) (node (lf 120410416439435) (lf 123158993305640) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 778282) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 120957419880486) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 1098979471933669432) (lf 13355786375)) (node (lf 11363716797751741530132) (lf 113261777895476) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761367) (lf 864791189650931766) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125068344) (lf 801715507710803976) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10035389081661512728584) (lf 864791194952532022) (lf 9002984000946279481426) (lf 10035389081661512728584)) (node (lf 16980123835) (lf 14630469716) (lf 16980123835) (lf 16980123835)) (node (lf 1810525) (lf 1080973869248577608) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 101162317971468) (lf 2023663) (lf 2023663))) (node (node (lf 10478164980977407000588) (lf 6641530507245635469328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768159698950) (lf 1008892084881096732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 1135030259721961556) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 891794097328144404) (lf 3260709) (lf 3260709))) (node (node (lf 819750800901554310) (lf 8855364976076177129488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929432590) (lf 1135043453861691432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 972885278027612228) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3424599) (lf 13288128554) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152083120300036) (lf 12483584058) (lf 118760409858116) (lf 9740205152083120300036)) (node (lf 93696104730989123407855638) (lf 123157516910646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 8043681241621995257920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 108860778528776) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 112163609141320) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 138553498501216) (lf 516155) (lf 516155)) (node (lf 139103053766861) (lf 1008919579919646798) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657838145) (lf 990910671452045324) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 1008885487810969616) (lf 188431) (lf 188431)) (node (lf 48933166964805) (lf 1008905279020367912) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 105015709261880) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 9002983966861419020308) (lf 3326259) (lf 3326259))) (node (node (lf 61026049810471) (lf 9298239956233342550032) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 981880382318870574) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 1826896) (lf 16846315731) (lf 16846315731)) (node (lf 3473761) (lf 884778) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p38439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90a123c1bb048d0de6196837886eb0cb41ba4371865a0dc21b9c32d06e50f2619783c887970cbc1e5442f866210ba23ec52708f911fe293847e8a87148c2a144dd8a4a137226cc52509b1135e29284d689b7149426d5109865e44222a0c5230a8114fe291853e8a8b148c2a2521d865a48728f2c33123c9452e293914aa2e306ec8b851538612454a913c047224548960b7808e83c716440f1522389da47ca315c5630c551dae419876a8f0f20cc3c348278e8e209a910c58f0ce1487e02e806907410836374820d03394876034859106f1032606480c500550cee191833aa26f146c37f8532a0eb481c2f24fa99f5210dc228844d1ea13ea67d4844508823d4a7d4cf7108b241d278cd137145910b6198842c9e2b3c547d484591e313c56228844d1e29486e27791f2a433068c90bc13902b548562229076a42711642229078a423053405e819ca41f04e428f920b08221f8c3f2884b10821d2c3ee815b02ea11aa906c1a5100a056c3a9c79f0ea547ce0d591f2a41704f43438411097914de28d8536869b01141a65209892e123457552078b8617042b752058ffa20c64198830a407146c0d284ef0a6548069008a2b054a289a900c2a7055e29c2653cc9f194e104465751ff80ba47f60218084a3f73d64840843920f547e67c290850886438a8fbc6cf0dae1ada216c603085947d6293864b06ce120a216c105085947ce28d86ff0a6645ec18a51f18276104425d434f879e0d3a880ca83147a0a8c5544d69a21e44042088d68a3df03ec21751eda3c6479a8f5c043023247a600d8084a3cf01740f251e58a4a149c21451e38b1e162c37451e1866203ec21651758e0645d28efc331085944de53982a315311cae3fb872aa0d7010c0455065852e04bc0454809a0ca41ac1ed90728ee744dc3b94725816a08122c2c5850bda09f42ab81d70e4a20228eec6ed0c1e1a928edd1d323ad47662e785cb0add0cde1918336a3af02540fc45478e1a151a8ead07f0702427a8e9d1310e5d47468888a6b14aa0a9452c51cf8dae1b3433b51cd8dde1a928e5c3070bea17e416c512b864e167c89591caa39300ec8e451cb813207e28e4c57506791dbe2ba859b0646025401d81f90ede0cf23d4c7f70f51471e077803d04ba11148a691c5a29204423a3c7f70e8d3a8e35a862c8e931e443a44e939d26115c21f8e969d273a4c2228ea2a38715842b1869aa22b164488a51c1821a056a8dfc6dd0db21b5c0ed8299032a083a1f7c52301860fba8dec7110a8946ee3798312a373146c37d84070a6946de1918575067146d604a9162a36715dc2cd809522ba07dc8d8d1310eb146be8c687010dd146b619685290a4e0de28d4c711235146ae04c81f68ef720e43bd51a98a4606d42a351a78186039a7cfc1ef03d63e7a845c57b0aee422a8d2c105086109fe180827e8f4719e43d151a389122b0287dc2fd21f5468601a8338a33f0cb403180cd06f1078e0dc80690412078a8cec283222945fe20383fb139545e617e86fb22f245fc8cdc7932333212c3b951978312066407351958ff6464e420874ca32318ec0bf518f8bc244dc3e0518d8d161a242b7518b8b42174a8c4c1b903c544560dc9114a30f168c1e483c500461a442b7518582fa03728c1c13b097d46062de85e0a2ff16f40e68204a27f14a4066913ea2fb146c0d590fb0a6a45ee3cd8801900620028bcc301054643ea0bfc301039a16f4102817f050145de343813d059945d62e086e8a2e7149418386990dd145c63018105048945be2f9856f0c8218ba8b0c55722c216c28b6c58700aa0d728b5c1eb107707143adc0790e531d6c33cc83b0e5119d633c86cf0ce945a638186b6a2cf20343ae51658d4216c28b1c02f01ae029a8b0c80b1072201a8afc6a108ae186a8aec0390391456e2cc85aca2b3166c2d65157867216c48a8c7a5101b20ac406476fa2a21dba8aac80b0b591c7638e88250c35454e32781330529454641c87a0807f15e401f84590679453e22280ef022545362bd825d0391452e3278133090145263af874590261d123dac7b510721cba090c1590159046e34684d8811f0484009811a811b023c007808c8b67148c2a345af8b66152c2d75147a282045a8a2c5990b61450e2b785d30bea1ba28a0c0f701ea067289fc5d107dd44f629485d107e50d261958348a21706ec135910aa27717ac11647698a520fba392c7250ed144a6894876ea2731b2c2f08849226f212c40a513590721ed23d6c32b069d1c5e38b87aca26703e408e51238656448a898c8390edd1ede38c87b6a25f0c5c16247d38b3607da3d7c71d0fa51c6638c87aea25b0cac1a647678ece20ec3be512b87561c863908770a25320e440551278dde1782892c83b0ecd448e2bf834e8f7b03e408f47218e421ef23b2c8390ec9448607d811ea23f1ffc39ec81d0e7944760d68170a23704b4098802aa23304bc095802aa22f02d406f511580d20792889c52507620fba18ac2fd062918ce13180f9048918b6319855d0c5944468889113054229c2889caa922230aac14e8a82a21f125c2448aeea21b4434219844720514436815843b2089442e07c85f9048944260a081450795441e14182c0a20b331420389baa20710041fb8cfea203440424b848d1ac944066b684891acd43fe21a84471ee543f6019803d0072388a87dc1ab0625) (ReplayFast.packedGroup 6 0xf761ee87c50ffd4be607c8240a5ef1e2c8bb52f58266120a979c53323f747ec35252f18c7a09fa977c3b9029a136a975c3b125d51f0e30a810d1f0911b623687c2a5db05240ce522da45a037a975c6cd0da2136c974c18f0ed11e3e3a8878e8e9b13c43a652e785fe1e2c39182cd0246088c14a52e5827612f2971c18f09b54b8601d833925bf029c96ec7390f554b6e3dc871aa5b3010c08e52d7808646ac01552d5a3560212969c04506914976346925ca5a344541d152cf80864b368a0811ca597156c2b3862ea5931f7c3fe52c786ca0fc2962c36107394b0e2828544a5831f943fd52bf835e141c94d52bd862a057495dc7510f354ae6946833a8a131c1428452b7874e44fa09fc13f028200aa95ac5f723c11d0603a8740a56715fc31752b18b624abe39c8810a55b4a7c8dc52ab8c8e1ba2954c5bf07b917f62fe86e8a54f1e6c4008536a54b00ec05552a380be021a950c6df041d4a7e3ff881b23014a7609c8681059d4a6e3868544a53315fc89652978de64a5618a86a78d4e4a4e41287948f671ecc3ff446d8fbe11b2921c1ab248548e691c85dea5230e9c1ee527d8dfa49f2947c7050a0a48ea946c7630f554a2e88f8536a513446414b5287834613c494052858d321372941c63d025211b2940c407248549062dd9240a4ff0c5491b80dca4fb493491e85de8e971f8c3a5527b8ea6211a93cc13d0d0e0b3a93bc13d097d49d602e9188a30b46140ae52738b8e1792938c6f3062949be0a284daa4db16ec1ee526b80ea037a934c33307ad499e2c88376a4cb063c0735263827613ac930c67f097d497e3c88844a4bb0ec426d525b8aee457492cd1670b61495e1da809ea4ab0ec489f5253835e141c2a25251829e1a6426d524f86c20fb22f1c36107e21b7c24145dd8bc61af42ee524d8346492e37e8314a49313f42a252378e7e1e6a284c509246d491e37f8314a48b46540ae52438dfe0c548bd8534a48302dc1ee523f9036178291ec79d104148ee0d98544a47348bc29b5237835e151291ac13b0cfe48ce20884bca46316ec2f0522f9002207a916c7c10e75484610d808ca41f16fc102474181be1d042f0520b8f5e1e9a900c67f097947ee41287faa3e346e48f6d11f01bd46f60d785b2a3770f5c1e883b10a2146ae02c805b033946860c087568e831d0441051918b8a0fc28c3c5c50bc9460e1b08482a2fb02dc06f5175820a180c123516b801e006c08f51658d4a15cc353420d861608328afc4e9241d455e1919156a0cb0c248324d69a41235a28a6c1b923d944ae1539190a22f00cc8b551019f5247ea42ac51d23e1048601b812090a715cc8af48518ae64592427c2fd22f92136292921090971474905468b8d1645d2420c09922550d3e197834e8e4b0c0c392483fa402440241cc523237920ce17e91ba90570c8c8d0481d8b3e46aa401c51d23051fde01e914c8fd70cbc8c342038606080a1d7c327075d1e7e0d391168a6b146c29a4357864a0d5a1aec32506b90a061808280840b0c0c10243ab864e0eaa100c30304010c4e17e831286230bf4188430f85fa0c3a19cc32306710cd61918334867b0c8c19e441b8652106a1acc32506b10d6e192835a86bf0c941af44198652106220fc329083d12ee28e84ba897f147425f43dd8a420f7225cc51d09711e763cf879c8e831e7c3a04181900606023a8c8030ea11f1e40187c68f23200c3f5473f90061cfa006c79100191d8e3c887628e731e4439c472d8f221cb23bfc7910efd1c7e3fb871e8fe71fdc3f947e18fee1f823e4c7f70f911cde3fb87368fab1fdc3ea481b903a206a3e2c81d0f891ece40e87b28eef20743bb476d903a1db23ecc8330fb11e0641987808fbf20cc3ef47b190661ec2412c841107d1f9642087e48f1b21043c6472790961c9a391c84b0e451f8e42587e28fb7212c3ed47c190961f023c5c84b0f151e1642587849027204c412478990261e223f8c82b0fe11ee641587b88e6720ac39945579072155a38ac8390e291f3641c87cc8d972144365484990aa1b2a403c84d0d951d5e42986ca8eab213c365472790921b2a2abc8070aad06063ab81808e471d540c040578e4e015a006c72300191c7e38f800c8e371c6c00647158e2a00323a6c1a50a3614d43fd88410e9a04e40ad883f0d021a943fc884b0f16095c166522b87ae0f2a914c0470f590b3617f82cc859f0bfc16744bd8a3a12f2233c51f08cd11ae28f846a88d3147c234446d8a3e11b21f0c52107c10f7e29083de875b0c9c1d643a9864e0ea220ec329083914ce28d85328a5f146c29745318a3614c287fc44f21fd44de0d59136869b0cac1a6411b8a4a046a2a3c5230a8d479e0dc91e6a3df0cc48f7519d8b2246728dcc1a9237143ee37f90faa34b180c8d2403f864600fa8aec57722b945de17f9176a2db0c948b6420f8616083a1f9c52907e50d2e195834a89ab149426a434786560d1a1e6c32f07990f1e19783c6878b0cbc1e24633837618ca1f6c52907d90fae29483ea87e314a41f8429386120a4a14bc309052d0a66184829888530cc421442d9860e0b620f2c1b903c907860dc81e083cf06e40f3424183760902122c1bb048910c6198843088570cc421541df8372077a1bbc32d06ed121629384848907149c24144818a4e1202148c30905210a561848294849306ec12442438376)) (q (ReplayFast.packedGroup 6 0x1d260228047005a004c008800f0afe0d141a187491eba11147b1514f81ae02b27b1c0ef0aba15c42ac832921f23c2c753914f1ec54f7e04b80a69ec745743ac80ef005a0ca47b18fc3009e1c5404a90009ec7003c8c481fb236640027aec55d0ab615c42ac8f871f12391475b93df22ba1d643b0872b0e6e4f8c7b183cb09623d740f58f1d231207ec8d98f2a9ebb3adc3e685e90ab23d747b553eb895e4f8438386e89ebb035c8b18005001201e420f838508be0ddc7ae53e3812e4f8a9f4c50d028a145a9f3c50d0a2e4f960a284dca7c312bc32184a6a73b095479a51c5812e16641d54853850607923eac28304891d262ae85710ab200b4009800f06524f9407787490faa43e47858ea710a6453e016801304a609649f0902520ba0a0c7e181eb009e40049ce81c490a703bc01691c48fab03bc2b8802d0bd24f9c878825d0faa1fdc20e87610ebe12c43a38813229e186c42981530d3a145487553e78ae218662f480ef04ba1fdc3ac875f0f9a204c20d861908be194425553e59f0e3e247228eb727be4f9422f83771eba3dac1c28cbea7bf092c12a825b27be3cec7a4824705060b1c78e8f2b03d6166c0e291b123ad4f962f4915d0eb21d843e68737083600249f1d1631ed54f7e1258255048a3cea3a4c487081e4f7c1bb845f22964f949f1874921f14f963a48f0aa7c703bc3a493e1238b47148ae53e18496094c12290248e9303bc2f4841b0fae1d2412e8110a7bf4f7c8e390a8a7bf03bc2308cbf070e3a9c2f4841b0fab1f543fb53118c9e4c429eec37106f2017c1d253db807200cc71353d98afa01040e253d78ec21ea49dec0410afa0cf23b3c57d008207222a6c57b0bd6071c2a4c22d0ef61d620ead3bd0eb2071c2a68549045a1d9c0ea53bd8eca1dec9de53d58cd64f4e137862ca7a349c43918792a79f09bc3358ea2a57b068c95e53cd8afa4d2e020934aa797166c2d853c98cd618b29e3c79d106d4f1637c93c38cb220dc3ce8312a7831be418953bf8ab6159c31453bd83aa15441164d9b860e0c246cd4d959bc636526d1c33d22a216b26cdc5f904d2090a6cad3b91b2a368c6cc8db5008207a412c81c70ec21d1c9b58d9b01de110c0884da39b324ee46ca804126d6366c6cb93bd1b464eee12e93bb0fed4ef618383090bf2099412153bb888a03bc8e253b9860e0c2413392f8a76f110430c5371838a4dc43b053b586160c1411048518b3621429d9d1670b594ec604b83aa8f6f1edc1d54db59b6a4d0c9d7c6e70daa4eb61858305232e4eae2f28220a7531dc439b9360a74f0c2c182919704414e962fb91dea28b1a848a253a38036003c139811ca74302546dd4de38afa378a635c2a318d54d1e9a38b6ca65b00f40f7932ca73301049cc539f8ca247441608dc8a73b02549c1539b801e006c08e5397860e0c24185939703bd4e660e387610f520ce29cbc01b0492158c0f0407b80a201ea9cac307061237b49b18dc0a727166c6de5391823e4e3e17b8630a71b0254053533fa67e0ce29c3d38715854e2e007834aa7130c24182883ea70f2b2c2488ac6a70b15ec70e47d58faa1d829c1c71f0ec14d2e19e934b0f554e063ac87610eba44d439b880d0756029c1ff85aca6ff4aec0ad537d88de4dee02f8376a6f302642cf83aca6ef025c8b15375812e02aa9b9c66b05854dc63d4833ca6df0c94028871ea6db17dc314536b860e0c249b4c1050c0609229b3c7610e6e029a9b2c4c10a29209e08888270c314d8e2fc8242a6c30254055535f8b36475a9aec7330eb94d6e18483050cd60b021aec05106b94d662bf834ca3c311bc8f0535781f604729aac57f26a70e6c1a6535190261d7a9a7c5eb0c314d3630c882926971d8c0e4534996f20a8c60b5347944a0a8c52c534586120c1415e534386120c2c93fc05d03bd33be17f86810e4d334e37e81a724fd27164e28cd319a20ffc4e14cd3880e0fec4de49c5938a334c1fe8ceea683010419a933fa51a071299ec425090917f630085fca6773d0412e9042a67318e42498654a66f16f420285e0a66b06cc2a35333831a1372954c0bb25514cc60be80dea65f026c1e843dd835202dc1ee8536a65b01ec39481c6a657053c34c84d8a5e71bc497953298e1219ca993c0bd017e00aa992c709263d4b0e38292c2a46f48dc189532382721a041664839836a20e2990c64d05314c7e0d78542a63b06cc2d9531b8dfe06a42018536850318f40948280a63313c45e95317a23200ac11982948e9f206c3a7531589d613a46af5245a48a14ca989d05b0ca643e2987cafd156e124c5754cf599ea2b9424a8abaa61b4c34987531182661212510c4e314414c3e559849115754c3624d848f15dd4b1e31c865881ff040c07f819c9a9f2b342788a1099eb126c24b8ab093fb19fc27391cc93c3032c2e292c6938f271c4f08cf507fe33524f0c3f9080a353a4e3c9fd13c20fdc4e34d75828a0edc26d49f993f235d44fe83fd1a9d27e64fc840707fe352a4fcc9f907f62782985c5d1019a0fc292bc0c724ad4bc609492f0a61305a48a05307808e0472982c2cf26071e343ca5301a336080a923c1ab248d49de343927699e34c044fc8d4b07f233c2980d30113c20fd44e3530188060ff466a52ff93aa348c2038d26a5fb04ec27491c0a5f71bbc20384ed255946160d0873f0ea246123e2d11f01b9) (q (ReplayFast.packedGroup 6 0x2eec1fe8bbe8fa702543e9545989820f2a2b5c56d0ad6446c01583690905515e1da80c707d94bd602f839920d5277632792f484ff18ec13f49db93b633a44e083fd199d27164ee89c4a8ab051426c5453835e15024edc9db08060fe46a049db93de0fd44ed509ba1360e1474a49df8d22277a6a4c06706e527de0c6818502e1277e0a284210a0213624eec9df13ba0fe42028d4893bb277c4ee83f713ed51462d083cc93bf100c20083f513bd513e2c48374a89b018c0ce544ba89627441fc8cfea897100c1fa89caa8935124201840113a551264e884051a41511e64a83f919015116187919b0e49510608e8170a87b06b405f819ca73b114c22c8f80a03f407ca1e8e76a03f407c9ce543f856e07829ced43f20e1407e1c59440a02b42a41be90d69ca7394c71491b31d1d3d867b0825304ba407a7b0d39d1edd3cce799825504a63d82799cf3304ba4052a21d443204a097479d544384aa094c7c4544187024252a1fc38520c550f6746837d1cfd50ee6da81e91b9d50e62fe82468a5314a4061819c9123223c448856ea86f068c0d3893a8fe31fc43e85435941a2a7c0868a58a86710442748f72a21f443c57e54318b7648faa17cf6904ba434aa16c5c90add50ae27c83b125d615140c1818709b61b643b4484f8dfe213aa14c0b707fe16ec1ef5427836a1c442a154258bf218a2a11c6d10db21ada976c7010cdd149629292eca84306b48d353f78b764fdaa0fc48910964b04298541d834a056aa0dc1a502b950661528afca82b138c566541384ca0912a08c8310cb1503e5e28bcd07f62f3aa06c66b281709bc89753499a6635741fe89e898134d2460451b18fee46c440e4031806201eaa04ca39146a1224519540387ea2f22429c283048a006c4295401808a371a9fec2b709514d469a881c6a52b0c5c15e51e594ce124453151ad81a24e3288bc04f222d46963d591a18e724e32710c31704410d6e1ed835a867b0cf470bd2dd0155383e02191e9023938160b78dff84da023a6fcc5f104f208b26f9c1ab0dfe0c4c8bd91369bcf4b7419c44b787fa02dc0d4928b01bd12d625b84b5234137460218dc780ba022a6d8c0f9048d368e2fc80f904d6091a6d0c65510621d521adc0550b0e0d6a6c9c6a11a6d35a60a980aa8e87004c21546e18ace10c236dc5f9048d1b4e35a8510831750040c58e050db61b9436985230a4a37fc2f294090822374457946db8a4a14a45698411159d062e6d0852523ca159c2948527085600841e68df9064e158c00d91ad1be6368c6d885f71c4210b46e3825701d2157429186db03161a7428881530dc2383c01b8097021e1d0c3a287150f4e014401f8d9326a6379a370ce17234a062ca0093fd1c2e181c29184870da61b846b48677053610445709295062e2a7a9fec5230a4a2bcc2448ade9c2f121c36986e1280619bc6d88d691b4638126e8c3fb15e9062e0c586db2802148c29385250a1e14345628ac1082238148f2842d1b4617dc6e38db11c42095c17a8a5c83370fec564418b8db6137ca0086e50da6148c2948dd11b62385c2858dff0bca50249fe8de7079e37e40c58a1315aa04342448a5f23e60bac54e418b8336148c0c583db1be6502c57d83ff07ee255455b839701cd502ea00848907f60fd47078395157150262918529280f2b8456783fb15c5385e6ff852315fe14a456d86e50da60fec2f28b029ba350042928da31c0a374457c841115cd37466d18e051ad21b6c285808f0c4a37426b4d4010a46149c29284a91c1e35a470b4dd19b46381436985230a4e1b84710826d1ba219c42548e0f086e194c57254039c42500436985230dc2383c33784511c2f2b942488ae08db71b6c70b85252806385c291852528162bcaa01c4e3281d1b6e70b85230a4a1b6c57c940715fd1b6e17b94091b621b6c70b940304a6371ca068e05087e148c2929412a81b149c2928a20a8131b6c9f7c2f7011d4dc602093708db74fbc36d86d304de1ada9f7d3ef0db61b4c35b8e170a46502470b85230a4a50429f7ce170a4614949f79403281a5054a0bc355262a2bcc2788af8a62b139498a54158a46149c29286250c4247942548e051c1e10cca09cadf15c2139450a540da7de500c70b85230a4a0bd4a06941195e62be4a07c4ed15bd50362919409a8122bfca05c4e715c15026271940789c22b9aa01ce170a4614945338a6509c229829f7cdd10496500c12c824d1b62371c2fc80f927dd50162fc8630a807092c6e88259011e36c2a00c6e50da617946ff85230a4e14a45688aeb07f62bb29ffc1a5245e14d29fec459088638848d2d1a51c094fee37e85bb034e0ffc9fcd23f06254fde37d8407237248be91785e08e371ccc38d53bb8dfa0c4291fd23f0f314a560d586ff0cfe138c4199267a5261a92932c2830579368e29385251b4546962fb91e49b4703ec2154a21866246923c6c05f06e517be379867f252910762ba8da2845f17bc340822e883701a493343559432288450d41d38e0e19da093c18324c902e6384923a80af155c04a913123ae07dc19487cd0e2a107420d81270172074c1aa91770f1a015a71ac25504ba38d29c0c0970b324e027aed3bb1eb94fd63a28734a7774fd401693baa7eb01140238e44a7e71c1c33793f18dbe17929f7c2e3048d4fb62528546a7c71a3426a4f638c9615ba7aec0451d4d) (ReplayFast.packedGroup 6 0x11047aa541d82761394a0e4cf599ea2adc570849915f94cfe2be933eab6756cc55255c187f632f2adfc483261956f61528a74ab771bf42ef55b981f20462adbc3811dd156d61c58fdcab67125c54f52398df648e2ad8d10f153d56be0d595ad8dfe14dc8bdd17b248d56ae3ef8468ab531bf42ed55a78c4a19c2ad2c3b107d9568e91e924aaa8b551457055a1830a065407344678c72119aacfd5610346286aacec67f027613ac25e559b8346287aa5ec58929791e3e8bb878f25f909fe13f817b059956664c783f51319565e24991d4ab2b14141eb4c7b87fa31eaac9d3c70cb556468ba931083af01540eb558f808603dc08c558da3ea15ba65bc6f9196d20ce30786ed034e0aac419958ba78e4b1aac4c4e31669561e082842eab0b13ec35b55839282251c1558958ab03512c4dd54d785c2535aa53d4a70b6555fe2038c90aafb0fe4598557b83061512abcd1710909278e1fa89e2a88f511c4da5577846a1812a75c6d90dbe53aa504ca0d054a282265bc6ed196d54d6abb9535156d55de20083f715a91b9637386e50dbe0a640ce947b0dce1b9407e94baaaeb1bf418947b38f660e42ab9c0fb023155c631786b6aadf11bc1cf556d8b120de2ab5c5f9048955a606183ecaacf1bdc37c8cb4a9071be4a415565817e01aa41dc0331075558e8648e99070a427aab0c1ab034a2832aafcab11566123455d449389262b942458aee995b13a4656555d93ba4c32aadc58906e155660d98542a61f2cec2728cb2a61b4c3498746bba9fe1aeaaabc2ab14b555562bb90f0981718e460555538c725492aa8c5a10791553e85183812105516ea2d8976aa9b003c00880ce92f325fc1fa8978aa9704041688240aa93018c1ba5547844a4bc2aa2c49115b9550e2b6842eaa83286c0868a66aa7f088c8bb553d826653f414c553b80420462a9cd46b0cb554de02d8134aa6b0fec5575533884213fc26c55318dbe04cca989311065a47640dc81bb053154c62e585cf0dbe0cc4a7e91d903720a629eed3dd073954be3e3879aaa5b00741ba412981760fd4094552b83460c4aa94c1a907fa14daa93c4ed1be554960d18833278e5422a91c5630ace174aa90c1850901547e2859422aa3b33bc3c9551b852a0a4c0979188aa331b6436f823d2a27544c14c527b89e649eaa8bc6ed034a53b28e0c13923815456252931caa27063416c5511837206ec149550fa40a196aa76c4f10c1e53b4299550d99de1a04a85c83d0d49201e28f92350cfe1f94403542d8b9a50b2a84c6ed0c1a1962a81c1332a064c42a83c5072475541637386e522820462a81c60305315406240847d02620dd2a7fc331065a11f2a7ec1bb0662180c2b754fb86660f42a7cc235052953de1bc8067053104f6343813d09791aee88d84828cbf17dc317465b8cbe1aec32d54f58c1a4b1aa79c68129e3183435254ef8c26183c5e954ed8ffa1fec41888250cb21b048ee541ba83614c2a64c483299211f267cd1df09b930be67c8ce30c2630ba695cd2b0c2630e2a75c4dd031a12121efc0bb025304a41ef54e98c1a183c530527b8d4a49ec0ad54e78c2a29aaa72c60f0c1a2de21efc3530c7a0f7a80ac13310992fde80a90888e371c6c0554bf597ee0ff45fa54e3893e151aa70c1330531537e0da92c2a8b714aca2d54dd825211aaa67c6d10dbe533a906d20d0a69536e15c8670a8374654a0d54d985b6535e1248274a9ab017c1f642eb85be0bac12354d38de213b4299446d830613621efc46d07bd53460d68528a99f129433754cd89e237caa65c49f13b95326096842ea98f00840a09440a98b136c26a814923bd20be412882ea9871bec29b54c189f6136aa5fd21d073d47568ea8e98a97b0d842e954bb82020672a5cc14f028e10baa5bc133052d52d62508676a9670e2c75254b18082071aa57c01b010d52b64cc94ab87f23102a54cea5210e0e04853533f80824cfaa53c185090552961c39094a9473c4412a8f20a0433df41299020a9430404a3d549f834620caa4ec7e50f2938d601c8e352719398601c80031c6b4d740e241619c6a39241298e6082bf057c0b98160a937097422c93cc8e9b1bc43a65499988226641fe8c56a92f137c1eb5495930225e4a49c3fb12fd524603281e48927124c24c8adca91f45d414c548d80b61212a45c4ff0d6d51fea3f8b00a913053c16c548780d24622a42c66b058951be032946e8f47013c3d1548386264f1c32e5481993e37cc6ae547f95f6125c571547d80ce11dc1bb547b85a2091aa3bc6d90da251daa3ccf57273a3e22a3bc5050d6d51d60088019011551ce3358580a8e3017402d8298a8df0a240f240ad835602b23d9c7b30a6d51b607c8244815b1bfc054d2a721f5000e056800301511e8e01a80790f4620aaa35c831103151a607e82448227017c1ba400982260024055546781da44eaa32c82d0cb1518e00d8248a8631014a1854458b4248aa8abc57522ad15ae323856aa83f069ca22532d89c2507a2a6c2550a99453e017914e87bb0ff41ee520984b24cb23e1c4f30f8545369a1914ca21f4824887546180720712a2fc27126894a060d49280a46b13a491a485589d22152a2ec57d28b94f6e02093daa67b191c99e535b84e24d6a924c1af249135d62808d74a4e3068c938525d89fe49728e4c323239151760208338a69715f422a934aa8b7)))) (q (q (ReplayFast.packedGroup 6 0xcee220833b2416106628e851f0bd210623f8c51d0a3e17a421e96f30fe21062b7ad66102315bce28e851b0d4210f427a56f18d4213d21d4c5210a3a16641d456ef872e022aac6c32b067e5632b76c70d0a7d5bae38691868be317c411656e98b320eb203cc02f00f15b9e37d85348ef302ec3bc56e5880e0ffc61f5581ab0233141fe8cbcadc71874311942cadc30c2432286e8adbf1bf4b5456d980d25b62b6ec6430ce15b6e12e82551e615b662c88374adaf01d44a056d58c96120a670c5fd048530be61794e7184e183c670534d8af64d32a73c60d29cd5b4e2ff85fb0dd15b4632386e90bfe1212b67cd111866183c6874353997e33ec1a98d06ad9b08943c756cb8342252ab64c82f23b95b1e2fa85f30dd1562e0d386f92b160c4a351c67f09ce1a8a935c1a707f249aa8fdc6f109da185434091fb0a5d483e05d920ead8b16fc0e68724ad87464c3ca830e81531bf40d5840101515b06320863f0add48de0d39236ad7f190cb5ec36123065aee0ca83f0ad734f7c3da91c4a46f48dc06f46898d1a1a2436b84a325da188ca64836723195abe37d96aead6f1c0435b56b586c24c2ab59c6f5080e5abc3fe87ff1062206c32a96b18d8e1782b57c1a9080e14dab56c61d25d9414e803825520a501fe321848280fb109c26e400180fe000403e56ab8e12129429f56a98b7a02d43a056a78ab21574a8094c9085e006c1ba56a586e2556cb51c58d0dd153bea7796a297e316ec2de8bf0ad4729ac5e8861517bd5a860dc820ea95b52b4b4f898d07ee263ab4fc40507fe3092a56d4ad18595a760d395baaa7354e4b4a48c9a5420a62419c8d11172216c46788bd10662322b4dc50728a55a662ac912c80c7018c1b95697834e0c52a35c55d22594ce62de946b26711dce0d386fd28620c522efc5bd0bbe1dcc10256958dea17823bcc5bf25521de41025149807a071c8a4810ead27069cac9568bad160faab48c5f708515906b209088aa5b1594a96568f999a26fc66f93fb18f95a36044805900be0fc2669c3ff19a551aea3585e0ad170ddc0318768ad130abcac95687808e0d22b42c5a307895a0e2dd83f70bc15a0636c86cd0bc9523e09989dd2296521ca47567f858a454a953c6f9035643ec24d92a68ef31f1c3bc567d8e1216cab3dc1eb009e4e0e9c181c0a7ff1bec9ff5667865a599ab3cc2a314fd59de37d86f1197159d627784e1166959ce5eb8bdd09d62c42b38c459257159be81f902f06fa40d265bc6f7196d559e37a9566a9831a34a6054f98c9253e2a81c64f2a0559b62bb9460aa2b1c24a8a54b78c9e52daa43c591290d4cf6096933c9aeb1a546ba44b58a3a12d230cc4450c314e4613993908e8310143a0548d80be5232aebd5d7298559ae0f48fbaacd30abc57256678b1215bab32ca2f15960abc54d51a5a34a0ce2b31c1e91f695986009801b0115597e887954515c9597644c889509222242b2dc1f10ed61e5aa9ed53d22955936838837f2129440eb26910307ea3402b2cc015003a022ab2bc37f07124252b2ac3fb159d594e8808fa9089e10d47bc562bac563572b28cc9d1666139464d564f8892111c839564da2063482b25c0432a0959262c483e30225591e02e95faac8b02742678150a73315f49cc5643888a3b8ab1fd63f2c83439c2218f88ac7f110422c8f74ac7b3d5c909908883b301540ec55e5a07e0e241c78e62abc75794af1563b86920d1c009855d0e92477cb1cd09b218158de1578afcac6b0a945c556338366469ab18ce9f03d63efab17c49715b158b62c581e0ac2b5854aba562b95c658a62448aecac4f443c5195625a62212a25ddcbbb17813f3e2cc859b1f9d587eb0e961f2bbd588e15191f314fd3936b1081ef03d23932b10ce6b03d63e92b0fc1eb23663b025ddcbbf07f62eeab0ece59236638b2b0dd1b523a61f4ab0ccfc103d63a92b0bcbab17660fec5da5615a47a56a2b09c0c101cd56eeadd924aac231894257560faa6a2ae2b06c38121515706ae08cc6ab7748f4add50e38872112c8714f7388a2112421b8f72ac1707ac76056098586392ab03cd0d1a160fec67d52b98ece15f402092b8ac0b3cfc7a684411e854a363b3928d28b9580e01980770e520722725d5ff1cd207a472555ff83de57fab00d51b03c157fe0f58fa2abfb15dc2be9086abf7162c8c455f98b1608248c4504baae609d27c9c47b09b93a5e74b84590886412a74bd033088a40a2739d4671f2539267398e391c7e11047244e739ce611642218e969ce739ec2228e72abef32741fd8c92abeb0a5c41f461b8bd2186a3adc1eb0eb5506e0d2941aabe70fdc5e355f1918e232c46784972bd957be4878401122157b646388cb117a486c44e55eb85860984a7055e9abba3a32af3cbc107ee2eeaaf2ca39093628f2af1cbb7175a125c5d955e19eae0e2c72255df83d63e42aeec1eb1f6956d672c95b51fd91d6e027857700661d6c0e355db87c6462aac3c6032b0d576601e8e38ab3f15dc0e3555f8afa38d2958c59b012a4ac405344938926557aab0d59f2ac1575e37d922eabab3244647840118f148fe37e923f2499574e2728d08aba304e495e4a099412287aad9d5b315515586ab08aa4ab9f15dc71a55938df2564c18955cd81fe10aaae5c577222d572636f85892a02556aae3c1ab11295066a0c8a7eab8b068c50755c39ee6) (q (ReplayFast.packedGroup 6 0x5c3e68b8d190c1a341a3d3c3431c3e127c3d396ff1c3e0d0c24f84a10f4e5c3cb8e84f92e3e147457b571f9c3e14743068af89a8b148428e8d44ae3b1414b7f571b8a4255ee28e8ad2a98313ecabd94c0ae334634374571787d61da4237836b031e5c2c26e4cc9999218346655715a9d60faab89c9e5080a3562b88c9cd080a3432b85c6910d2a15ba3d3c7a70a422b04a158ace85eb17143b4403f85ea5c2c01f970f8942387c5608acb0c1a184c566970d85e6297201fc2f5007e387c28d8e152e1a37942298d0aae1b00fc70a82f50686387c28d8d0b0f5a115c0238daeae171eec17ad70b07620bd46a5c51f0a422b4217ac2f52e160ec401f83431c3e148428d970f2e1a128c6a5570f8a42127c25096ff1a690bd6b8583b1007e0d0c70f852105ea127cb7f8ace85eb0bd4b86c5210a365bfc69842f59c2a148428d8d310c1a184c229843d08ae353417a8c3eae1700fc6a396d1093e0d0c70f851d2dfe2b7a17acde51c0636bc1a082f52ae55c266f8837d1bc95c1e06183f0ae07147428d970189422bcab7fce1508a6115cac7cde51b5e5526023912c9a8f147428f8ae8807f147428f803f1a8e2ba469cc5210a3e146c27c83b11a713d8e6968d3d0c1a34fa19dc37b072a0e646c88de51c0600d42bc833a9a27147428f8d129a8f00fc3ddc51f158500fe1a18d47007e1eec7b183cb002255241a58de4aa93147428d95489ec75c0c3ddc03f1a8e387c28e87bb1ec602741e596ff093e1284282937d06fa37c428e8e1f007e5bfc24f84a11a8e1eec7b1809d079614149be838b0a0e11bc3d38d8b88b211046d3958f1b155bfe01f96d18a3a146c57947bb807e0cbc1a18e1f0a42147428c851b030a061c0c4853b125a3504b6896ef07e211d43dd836b1aae11642208da702d614448d784aeaddf1b7c1f18484ada300fc28e851b0a7611bc70f96d1094633a41be8df0ada3147428d853b1aae35b430686131ade0bcc6284f63807e351c70f85210a3a146428d8f6308e65b441e68d41078a34bc008809b0a0e1164ab98d7b03395b467b1846f2da2066437383f0ada300fc7b184731a8e387c28e85190a360674294809b07ce032ca2c8af308de147428c849f0a72128428296d3085e004c043937d06fa0e2c6c4537d99b633b43068cea9ec700fc70f937d0f4d1ebe23b83e503391e9e28e8ade807f351c70f84c109925bfcb7783bf2e0214ec29c84fd1c06110420c87af0f4e00fc7018d85065e0d0c28c97052e0e446c0ce83e507ce1214b688f62ae0f387c2bc802d00860cec1c58d90807f00fc6d757019c3e5bfc260937d1c3e5bfcb839700addf387cb7f96ef2e0f1304290851b09f20ec49be8d30adff5bfcb81c3cf1bc95bfe26083431c3e5bfcb818de4ae0b00540138118aa770044a9d55efabde240ab81d2291c0611146d756ffadfe5c0628d8d0aadff0d0c24f83471bc9351e70f8d47076e0ef4b77c5210a3633fc27d84a119f64d96682860d1a05351e70f8d470b42168c1a1851d0a364d941a39549893e346a6a3c5210a3a146c1d98d41094214146978d459a8a18346a353659c3e147428c93650a7236146f286e908e234249bec4411c054d9628e851b1a35482e1099486a28b011cab94dab8e1214fa6cfc0450f591fd66d584511c111fce22484571b511fc61cc937c8f77148428e851f0a3635941b08d408a9f1c1498e43439c3e16041a18e1b06f615c42ac851d0a36153c706838f070636446f8804502261fc43dd83cf0762385435084491ab61ef46ab47f19c1a0e3c6c8837b25a51ef6382853e8a9f0dec2ae854f0f7a380c3a483488f7b0dec1a492d3002636448ef838508de37c22a7c55d0ae2148428f83450f760f3c6cf8e1500721fc43508e030f7a1d643b0875d0e2e1cdc3f9880d241616c42d784570a9e10146d780a723c200141af8df08f7b1fdc8ae8daf04964d5a3ddcdf707521efc3dd91350ec61ebc40593651c061ef48a28e148f7b367c3fa87bca6cb147428f85e90fe2106420f8e15088a03a40798daf1b8a05bc133811ea5471c1c2f2514f8e0e4486321866e9b7f1714b4647ef80be5bba3e6c01b023113de1cd808c89eb01141cb92a286b30f94aa443438b02387c6cf87ef06b2385427b8e1b09ea011c1a18daf08ae32fa27ac7f11c061a84290851d0a360d243de87610f921fcc20484f501ae11246c8839b1c191ef68ae87f7049644846d7435989ee386c1ac915d0fee092c12a8daf1b8a154602387bc86b300e470d85710a42146c3ac87610eba4e0438b87cd0f9220346fb840901ae364402283491c3615c4290851d0a3e0e5c6f8835706b2153c2a880070b62107c34e93651c0513de01c8e1b0a42147c0a984f71c2a1fd43ac87610e2e1cdc055914f000a36441ac80451be20e5c1a447f58fee05bc6d744f782a600e428e851b0d4213dc3fa873926c236fa3f7cd9f0072386c2b885210a3a147c28d833f068a5bfc0a997011c2a1a8427b87ef0fea1c5c39c80ab229e000c0028d9101a20d649518df0ae03147428d85010a0e33a2b7fcd9f0072386cb7f83cf1bee4e048ae87f70496023c6d756ff9b3e386c290851d1c2a0f4c3f88e032dfe2cfc1d88b42adff0564ab98daeadfb004404256fb8b364962b7cc51f1a0d5bde24f91a8ade713046fb882b0f4244d4b78c3a91c35482e28e851b2de1) (ReplayFast.packedGroup 6 0xd5e1a5890d007e0d0c70f85210a3e0d5c20c860d0f9e14fc2d984fb030e34fc38c87688f9f387c20c860d06962434290851f0e0a346238cc7f319cd1066290851f1a5a24341a5942b2df10d5e328834b121a00fc70f851f0da214fc27c84fb2e1d0d2e70f803f06ae3344b8e834b0a3e146c20c87192e3a00fc28f851b0f9d1c66b8e890d007e0d0c28f851b06621c64b8e834b0a3e146c20c4357ae3a0d2c486803f0686147c28d87f506ae1064195851f0a361c666aa842112424df21abc03f2e3a0d2c3fa8e1f06ae1c623e7cce51aa91c6628f851b074610661b08d5486af0dec290851f072e4c2c6f88e0308321f3c38c835722da160c93a8db68feb1fd470f8343007e2434b8e8d8d0696240c495ce0d08a236ba481c7f30656147c28d804701f61eb448192e306c20d94495802b2e164bba481c04712051fd670f8ddd007e38323f9c3b10f5a011c3f987f50982369c22884451c01369e6d484371b4d3636195971d0696243401f83430a3e146c2b1856506c617349be8d8d07d5377621b8e029b17052401543c388461084260856f078600ac02387f30fe9339e673844d089210dc6f084c11bb9339e6ef844108a638042608e0899a3362c70649038a0255ca1a5c51b0a420d2c9998cd08697243401f83430a360d2c1988ce708424ccc481942d26fa0dacb85856f077a16929bed42d07d60fc41de81952daa15ba6f7d37d1bbe0df46f7537d87060e246ec5333807e0d0c57a834d1b220e3c7064ce78a3e146c6738af5007e383428f851b19ce0e3c1a1834d1b2136361d88d148f4f1e9c6ef838b1b191e9e1c783891b0d0d2e28f851b06960d0c70f87a71aa90d2e486803f19ca0d2c36f8d458db20f8c999848086970d2c48681950ed20ec4689c51b158d0d2e01f8ce506d60cb448683430a36120436b864719fa1da41de83b10ade00541a58af5120533f60c783e509b9339623f847d032a1b7c1f8490dada2351c67e890d007e0d0c70f8d1319ca4aec6a283610f4d4aeeb3e86432a41344e68992bb26f91a9e3538312a6fb147468452bb807e243424081850b661b44b3e8541032a11f467e8e1f0a3a5bfc1b0876926fa0f3c57a4d13807e148428e86cf0dbe16cc0c38d130ed234ba689c03f121a1b3c2d9818508fe0cb429f91bd0c96190c3238cfd0686344c70f5109a5760c4a689c51d2dfe145448f893299fb00fc1a18e1f0e0a14fc2828d1319ca5c6c1b0834715ea3472486cd47007e5b444868e1f0a421474672836115a53396290851d19ca06140c384830dbe0fc45694ce5acfa16cc36786d10e0a120cb5d96fe95eb00fc6b9490dada25c8c01f8e1f0a3a2bd48848ce5237a243428a853e921b147457a8e1f007e5b44b919109139e33942d9818906862434290851d19f92436198851d0a321714b6983f1085211e41b5890d2e31347628e8ab4939f330c4e784051a39442628c931d03661b4436a87090e0a150407f96ff0a2a10ac21783ef07e2159c23d910903392bd6b68803f1c3e147457a931d251e06cc36887090a824df4b7f83ef079e35ce70683891bc92bd6b68803f1c3e147457a853f19cb1c24386870526fa5bccb8984051ae52bd6b689723007e0d0c290851d0a32563c2d9818915ea2b4c2e2972695eb5c7c01f958f0a3a3394b948af499cb147428f912119c95ca628e840512a55c4eb898cdaae3f5b4401f958f0b66062428297230686387c28e851926fa5bfcb7984052e4e1714b8f572786625b4c1f88769085210bc1b583b3004e15baac7d6d10a0a5c8c01f83431c3e147436887090e1a4df4b7f96f30ed21014ac78d58ae4700fc70f851d030e59f42d9870d0e0a4df4b7f80c32de61014b8fcd591ae735c43068d72adff148428e8d451a5d5bce4f289f30c1a27d2ac7d6ff1c1a0f3c6c5c44d1bc924ce1d9856e8f4f380c22084452b1d00fe01f87a72da1248e1f583ed0dbe0cee0ca8484807f00fc70f971f1b16248c19d83eb07da1b640c784dc92475c7c01f892307d600fcb8f892325c60cc43d383430a3624cc27f97230842243ca1649239b160dec4918e1f072a0e646f28d910af2114cb798e14ae47147c28d972325c524ce6c5971f12461e9c1a18e1f0a3624ccb92c51b126b147c575493386621084251942d1266183449a572389fe34526c5c7a7094e00fcb9183430f4e5c7c28d9715065a362c44a97169b171e9c28d8ab706861e9c491971f1c3e00fcb9186d927ca5c9c26e84052e4a060c8d3806d069a362c6f257278b8a146c57d57258a362552b91c343007e1e9cb8f851b0662129c237842107d655a42e2942d120621ac2028930a5c70fac1f686d925c54ba626a84d70db24ba2b90d38122b94a160a79284ae3f1e9cb8ec51b0a422b52a75c51d0a36355a491c7a70a3a146c6ab87a70a42146c6988343007e1e9cb8e851b12460fac19689212e2d248e2e286d9068600fc3d3971d29d6146c4908cdd12463574a1684050842342c4f384dd0306469c1a683d0a9d7148428e851b1a6224846ab892306c25c5ca75842128595c763d38f638a3e146c6aa4d199a7e50ac68c47a7ae3a1e9c01f85210a3e3d8c0c181870a76136c36c876915a13d8eb8e8f630e121e9c28f854509f22b0ab8ec7a71a8d3d8e3d3851d0a3e2ba43d3803f1c3e147ca608f6328565c3a7b1c5210a3e3d8aa60c7052981))) (q (ReplayFast.packedGroup 6 0x4f0429f8797090e5042417c2a52a490d5e2fa85f728a90d0e1ab851b068624d23dcc8470f3a0c52362c51f28562b0a1abc35728560d0c3dd43a9831215121abcd47068714741a18187032a030c1ab83a90d8a16cc24f84a119d627cc20291871ae11b1628e851b13de35b42f98ce9080a461c6b545f38c86128c8c143e9873a367c1d143a986ae5b443288343030e00fc2d9849f0a8a0ea41f4857f07860f3c282936d12450fa61d48343030e16cc24f8357018634741f485f306fa02346c445f3811a361a1f4c38b070a37621d4c343030e16cc2a2849f0ca20d5c0618199007e147428c83e907ca11d4b6386e90d5218a42bf85e507a2273a1abc343030e00fc30386c90d8a1afc1ab83a90be616cc250854509f6121c26f85e50f722b2a3e8c3130f4f4f1c32b45f38752344a23cc6d708f233f220cc0c30332065428c86e908320d8428d85e5083f51246624419890a13341f543e7901645621d4c35707620fac1b08343031e4974a1581990a3200fcb6383e719ea18a4257857f1bbe0ea470843e786ae0ec41f583430332146401f96c70c861ba434a836b065a0d843d383b107a10d5e1a18195007e146c36f85cd0b920fa42418485066217dc1ab84a309421e9cb848ab686af1b7c1a1819507d2121401f85f707ce063c1ab925d0c5215fc1e843578dbe0d0c0ca83e9090a00fc2fb8331090617242e68d13093e1e9cb848aac8687146c1ab841906860d841f683b1158d0d0e20c8357068600fc2f9846f08ea1f443b483b10786379428c8e031b0a10ec20f47d18686106425783570db20d0c20c85f308de0f8c97493e50b920cb4310803f0a361f441e8834b0f4d1f4648796e30a2d17ce01f851b07da0fc41d88cc5078617ca3d7c55f0ada18a220cc343007e1f4420c83572856121c30386c90d8a1afc3d7876907da171423792e909be1ee65668ac9239a20bc32a47af86861f4420c83572856127c92484870d9214643dc83f108ea21945668a11153613cca9295bd06121eba432c3051072131c37447d784d2454a3dcc03f28560f0c3dc47d1807e0d5ca158343093e0f0c27d94c10a8a060c08d846f07e21ee62f98aac88330d0c20c83568f5f146420fc6e9098e385220cd42b09422b2a1e1c57f068d0d5e3108343007e10641ab876907da1724196846f06c20f0c20f87a78afe44b400a856e883f347428e8de51c060e2c221843b1b2236bc70a80430a762b1492995048787172401f851d0a3624b4b33857f07a2346a1abc3430a3a146c1e184190c420d0c01f851d06ae107c23797091569107e01f84190c420d5c28e841f156918862e6836b07e1107e2f98de506860fc420f8519071636147018d91088610ec6d78e15008614ec3d7914102ca046220fc3432e0612ba20cc3430a3a146c1a583c32e02147457b851d007e2ad42fb8519083212bc20f96c707c65bbc0c28545158a0f3cb84441f8bee17e42f3851d0a3e0c141848db51b0635f46bd80f3083e4d6c3eb8d7f0efe44446fc44198a3a00fc55a85f9090e12bc20c8ac5007e1b2428e851924a628640868a650c422be4a928aa3060a20e4b6383cf0be70f8cb8444198536454c53e82a7146d0f0e24f8af2869700fc2fb85f90bce147428f8df71b8a380c079841f0fa21ee4b784343807e147428d834308321b7c1a585f7090206142d98af286971b7c2e4803f29920d841f1834b0afe44b400a966686970f0c1a54419868600fc28c876907e210641b0836b06ae35cc68e4357865e15fc8968347002a24ca1a5cdeb1c22113c21a8db323de381a1a1c34b0ed20fc41d8836106ae0d1c1a14419ad8e17dc2f9434387e20db41b583610ed20ef41d8832f007e146428d8419068615bc49585f38be6065c24043438a3600541a1890f11fe4cd404387a688330cbc2fb84c10ade14fc4874357807e15fc6f2851b0832331429f8e0d098210d4701434b807e146c1ab834b0afe21941d884c107c614fc6f7839d19890d2e01f83570bee1b7ca7f85c90b9a0d2c2b74865807e15fc70d83c39bca0ea620c83c3075237da20cc3891c190f0e89a87a128b90d5e36f8d4519c90d2e36c851b069606340c285b3121e0ec47c983ec8697171436f851b23060d0c28d942b11290d0e487891111fe4c742028864807f387c1a1803f121a0d2c1e1853f09f20d5c20c8cd086af240c1a5803f078616cc0c48187030a243429f84f906ae0d0c28c890b12121f3c49586df285a1084240492bae161ba43b48647077a15ba481c34b007e0f0c486853f0feb13e438cc521157d0f0e1ab834b121a00fc1a18e1f0a421b3c36694ff0e321fd448194530a82060c0c284db09b247d4241842106d22bd467383c32e0a24aa57ac9130ade0edc67d4903921a0d2c38c852109f233ec486834b09f21c6438287091c3e14849b247f5807e24341a587191c3e14843fa890309f2334467d49038fea00fc486834b0e321c343668e1f0a4215040c181b309b6339c6668d33080a27623fac03f0e320d0c70f8521225a011c999892b19991c661ab834b121a00fc1a1942b0fe60d1c01f83570e321fce36886cf2d791f3e2b1856506d64df238cc34306962434a158e1f007e0d5c368871915ea32fa38cc71907d60d841a38cd086af0d2c48685210a3e0d5c3e787091a7a50ac68b47cf869600fc486853f09f21eea20cd2291255) (q (ReplayFast.packedGroup 6 0x413a0e8c9dd290e52da078c1852cfa03c4b37847b1f522b02078ccc9197d015e184812b2976014e3228294801708cc1484007860a0c2417d8db51b0220bc12582f105e636ec6cc8de9274200e42cd915d23661d643b081ff22621dec0fc80531bda002c0038dc904da3694076913b04fa07440e6871f113e22fc4698157061e1a7ca8e40078b3645743ac913103f21d74406875f0f121d8439b877b236607f40ff8577007207a4003400b80a637b46cc882f049637a48ae87590aee36ec2cd8039274236d418383091b824da413387f51bb6369419485e9088a59ec02b40078b360b2416585eb04f208b4005800701e21614159855503460ac22aac0a5034e2caa029cdbb1bd2166c6cc93a1105e092c8ae8759226207e43ae880d0ebe1e243bd8db5236607f40ff857700720bcc6c082fb06120c14134827304de37046d28dc905920b2c07681e904f208b42aa85ed0e2a014c159815722910ace0c0879b0eae0acc630924b0b550ace37986ed056520be417883704a609541268da51bda517c6e44837905e36d418493451b9207a413c8b6c905f0c1c18483051b824e549b48d9525f2090c6ed80391b4a179c222825d273e4d323fac0e9060e0c249b4824104ce376c0778da48fcb15dc9d9966c8fbb0c1c184826304811f5e0d3895487bf16fc1ef47d1969634442788d0a8f9f4abc9b047bb812a1c52088d3f502211c6638c87a48e970064b7e4719901a4562364c407178d186e96f882a84ff15ec9a8861a844b0a84112863b0d021bb4307827f105a195a13fc7850f1609fa35fc4f1034a4bca28dc4e71095146627492e4883f13a497e874b10950d5e321847c86871f943ee43318616173c3744179834a491201fc5210fa214641a183310a42147c28d83430e3213e441c83310a422a741a185190f76128438c84f9007e05e428483570c5215fc1eb4179868614643dd84a1066214840bc8ad90662148450983430a3212842438331007e1484567862d0d92148456d9525105e0a6c3eb8a7682f30d0c28c87bb09421c64198803f0d9214840bc86bf0e0a1a3496181832a66107c23782f30c5e15fcb848cd52aae211a3ddc3311a95146e24f8ad08a330d0c01f87cf0fea1eec28d857f0a8214fc0c1870926da146238cc3310e311f3e3e787f58a421f46198957a8f9f0cc429087cf07ae2afa3e7c3430f770cc43fa451d89fa514a28dc70509f614fa28cc4d90d9a14fa20fc4fb02350d2e0a68d8a86875c74198c34b0686243419887d10fe6147428c851b083e0ec4662441f86960d0c486851d06621f443f9851b007e15fc1e88cc486870d2c19886cf0fa253fc3f9851d0a320d0c368851b0f9e20dc3dd95ef0ade0ef43b480c3083d1eee19883430f7600fa41bc3310a320d0c368803f07621da43dd80c30a3614741a583310fa21fcc41b486596ca10144b44837956e2bec20289548fa31474b9247bb8e0e1c0c314434b8a3a146419886d10d9a00fc33387bb07620fac1a5846f09511eee28d851d158d0cee25784a906c20cea362c57f0c51147628c83310a3a14e4a1587050e120d0c01f86290afe1b1424f8aad2e1211bc5608de51c2a10ec701451d8a3250ac3dd803f06860cc438287090a3218a4486942b0fe62ab228cc3312da21c4438285190536242c328803f0a3a18b46a387d710c9146628e851b15e6242c28f83310a3a146438887d1194914661988711121600fc30386c90a3a1afc28c84870cb220dc3ce8aa302f21afc189451986621c44485851d0fe6146463f87d1807e181c36481790d7e1f4228cc3310e0a242c32883430a3200fa485c33112460cc448583430da200fc28e851b125e24b46b686670e0e5afc6b58ce9121a101468d89ef018618844998768924714743848af69217147428f851b1aca1c246b34519921a18a223cc1b30a810d0e198851d068611e43848af708f200fc19885f906861c446a3851d0a320a6c8a9886595460a9453e4519866211e401f851906861c44243851d10ca2a8a28cc3430a32351a481c6a525264f02432c6070d9205e435f93c28a330cc423c8343007e17dc36886cf06760d842408185032a15043b48d1d1ae60f3c1e14479ada20d0e23c83310d9a1b4401f85f706960ec41a184d9031a063c1f886cf0a3e146c68a848106c2199c257447986621b34368803f0bee0d2c1d8834328aa13640c187090e1a1c143888541142200fc3dd85f908f2454c14d8acb090e00fc30386c902f21afc32c88370f3a2b24aba8a9a88f32a6c5668a751596121c364882f158110661ca83c286870cc401f86cd0da217dc1a583b106850d2e1f58cfd0ed10d0e3dd8331007e17dc36886cd0d9e0cec1b08cfd0ed20ec41a1803f078635cc55643438cce14e41a1433b86760fc21a1c361095d0cc6198834b10ca0d0c28e851b1206355a198c90b10ca0d0c28d8923066211e44908519285a5c5c1de83b10ade192c20c86208a33146c4328343124614641d88d0a8a3300fc2bf851b07a2342a23cc90b10ca0d0c01f851b08f215fc48692c519b911e64858923066221941a185190a36248423c433186620cbc196971488f350b43e7937d2e1615bc1de8769033211e4374492390ca0d0ca75490d807e15fc6b949038762240a485c86506863d8a484c36119c9240e1a18ac090cb0d0c28e8adf28562b02423c6070d6a) (ReplayFast.packedGroup 6 0x2f4a9cfd437061d4e5637e93f8a6ff50c4aba537d890a129a9b8c1e52bd104a62df8128a6cb1c1c337535b870240d2982c63d26094d4627791c0a68b4c442535341ab4200a298dc7012b4d45ee8bd931a86570bf409d93d08053191414b40258de214ca00fc6130556562a00bc029003e009400b832b0fe94ce6208846b88d605ec900533580a201da32cc63b054a1962999d3050686146a991c6cd0a894c1620894dca45f0fec91752e9870241a2796c6f526713c8e79182551e5947b60d491eca5cb0abca665077887241da413c5bb104d4b7e2198f50a5bb1bf42f052cfa6fe5a5a339c6450ce54b160d1813b02b5449633f86f30d4920a698193228327064c374477f8afa52c22bcc5790bd60bec3bf8829276d427e32282928efb09e417d877d224a075a1f3d13107cd0ebe864837d213d003600687bf075d4b062be9370a55700cc2bb93b303893eee0f58fba83af161c0eb52919efe110c86f527b890e594a3e2c1a901b90cbe0d487c50a690cae195832f07a1491625393e1090948e614581e4a45f16ec91c4413821a185493d4125824a104c235522d894a362a8f7d0e108863e028dbc5c507d544f6066913ca30708c4029514fa60645da8a4c6db22ea040408d513b8cfe48d4376860d0fc6542a888c5ff08514116251914e97872f0c5df502b89e62d3a808c2af15553e4e2648e969ec740cc12c8f589e8b13fc17c4e97802600440b381509c3f1ba42668d449c373d24817844320913856313867497872c2ca668bc29c23052c04f4e0da0da433422c8f669c130694272920c9c0f3dbc22190c48f67126c3d94e03813a0f32700c58d0c864dea6fcc3f518ad37de0d9967c9be353344ae4def8afa4d026f6c3670c9e54f26f5c5f70c6137a67bf82551e71379e24b8a329bcb28740868a689ac72d8464f8d5d299a358a6f0c7010ced377e26085109bbb189c2c042b3a27e0aca5e4cbc907fa2f6a6edcd73020a452a6ecc709237937260968d909b8b17dc2174dc1813616926ddc6df0da219da1e0c0c7078136de30e86230add36ce203874c925f1c2c4974daf9eb211247aa4da982de047a6d3c58d0c860de26d2c03b0671367e8e4803b25bd36661bc85610799365632282989b23190c2404d8d9eae114484444258982144a196c32d06ce04b424084250add362e38285050a7d2a7e49a8a9e87830f043b44d8987fa2b5a6c3d17522a5360ea8a80849b031714ab6474986921d241a34d7d8802530c3fe87b11af935fe38484a1263935f620083909af71e444014d738c9e53826b6c4c12b0d359e24c84052a7135969d4935e9aab0d84b834d4b8d2e0b62159c2b32439351e2d184c707953516b69842e9a7f131cb424d3d8afe18c2695c5f71a3b13042174d19849653ba68bd59122a534562ad85670c612c7e1fd8b1e9a27159c2174cfd8f361f1c1ff85bb016e4a441e94ceb83165b1a293c5272555339e2fe8248904f0ffcadd45e98bd203bc4134177840e4622070c0c32b42178a06dc0db02ee038266ac6f50f2e1e64418881b2d621972669cac70337066c55f4cd18de604ec27592bc994b02dc6694c61834e02dc916942895eb192414b8299046a0b12573c535258212fa4e7d24d02724c1249ac9cf146624d410d894f194a2b8457a8ae505da28540d082ef15ce1bbcb548c60999312948d44ca58436253c20382ed142a0bbc17482dd15ce29843a68a8e98c346a42528ab096570edca624af594660bbc17482dd15ce298454794e9055a1a0457a8ae1055a2cac8ee88431062196c24391a89657137c41c4af5844a29e4376865105da285410d894f034214aca76874d15ea121caa283fd0c9e04cc8c18ace95f30d84ab44af595ca2b8467a9516939f087457149698ab2158c318493584222922499c6250ce924be15c86450ced24ae2de89238df65abc203922e921b130c21443ef8aee0fba485ce972c09234ea728b82917f5b3ca738d2a9113561c988483787364b4a3fac889110e00aa3abd153095517c656582ab14b9147632784aa85f703cc2f8427d8dbe591c14b40f18a3a514c28381af0b661b3c078827d0eae1b548d4967d0a12148c3fa82fb02660bc415f883f0c5a3b4c76c88371dc10beea7f84810906017c17d81032a8604fa3fad4530a1206bcb3e87f5049618b428e85070b661b3c078827d0eae1b5429188d3117e059c8d580d102a6022c1bd800325ba5172469c0e3259d22fe12588472b0e12048a5812d113f0b8c1204847adb640441298f58906f1134b67482f8afa40ba3fac0390a3a514c28381af0b661b3c078827d0eae03440a995fd03921d8439b80028f1315d42bc90f88eaf4b4c3d683970aba532238ac03b236d029601c81c926ba02922d5cde700051616815904508863d122aac2af154d09f60d794530a0e59f419481af28a6141cb3e91a904f90fbe01c972086532b04565848d15850bee071819c85930bc431642b3a2964452078c1af2cfa020c0218045002600442d986d10d9e514c28391a90a3a142415982c907de0f2c2ad8567085e18a4178848122960af441f80f0859306bc284967d0a3a46a4a2985070b661b3c041804500860acc16480132d4e044c2b1842f0c5212048a59665058603c6078905c8593277441f82c32cde2ab2159c1af2cfa020ca2985072352124c13ec27d05630bc4162427dacca))))) (q (q (q (ReplayFast.packedGroup 6 0x23feaef8e5891fb0a44a8d818d0dae0b62455c8ab07a123ee6b982c291f3190c25181d2832706440c948f7837606e46ca48f389520e8a478c1a526a123ae15793d091d316f496e48e787fe3182472cdb519d52386a25958091b7069cb6f48d1816e49aa467c4a32d7d04a62478128919b051c9fa48cb856e460a462c273244917fe2ff890c8faf06ac3eb400b8256002a45ec4a1257501f60a4807c917318fcb5648b78dfe59da1e0c5c907811f7607c87dc916700fc6fe40c9802e07ec01180c88c3315ec30c48b1834a4832457c45121c522b60d192fc91570f5c28083cc914f030c3b448a5843a0b0a44ed2472336081243bc57722c1200e272880290b31bccb4b927110b11c8e0ff872683fb07f43914871ab8e2202436c03b26c121ae09c841290cf0a6c187485bacd6413a10ccd73095103662b681bb0abe15a40dc85651ae6036415b965c81b306ec0dc8d730ada157c2b48565213e5972011c87700460364433821910da0ff442d4219a962086446283fb1199219e011887710ce084c42d486790ce008c43b82111179219e06c81a901a2008c43b94b110e2219c92395ad090e21ac4624871842a2332436d4b1118921ae3cd87c70e7e137c3b98cfd22fa50a40368351074623fa06cc02301b2232a011c877042a008a434c49729a5148e38185e48047008c29180d910ee52c4487890707f62442291c8770426148a42fd03f0372598a419c0b7246d148e00e81b9002a0214af4402390ee084444e80d910ee52c4011852310da246449888f911660ff492184ef1249148e011889d01b221dca58852310d6217c42c886709de21a2291c89d0046036443b94b1037220cc47888a711ee0ff49db887123721ffc39e852290e313bc4794833804621dca5886fd2d2e21c4455883309be33f2438c89d01b221dca588871122e219c277891290e31bf4b4b879910360ffc9184023913a036443b94b10ada157c011856905ee0bc443883cd07a6137c0b78631114a21b448c893111f20ff492148a590ee52c40dd88a510ce217c46b84071ec1229606c8877296206ec48b88db282221aa438c89d05e20bdc06c887729621404452887111ee245c43586fd19fa5a5a438c55f0ada18c445788b110e223f4456891c916313b4433885f11ae101c30a90d2915f23cc4348913115b33f49234867a502490c1fd8866914b036443b94b110da246449888f9126e0ff492184ed12492276109887690df13c49214863ab5248f49dd485d804e0054a20483381b221dca5888ab116222cc1fd92428a4317644968521116117662ec88af09c222b22ecc4e509de247a290c4e91241036643b821301b10cae9a983d08603069c37e937e85b7069caba40d981b206e443b86d1041e517c16d850726650b6e0dd80d90d9a06e443b86d1041e063c16c94dd0e121c4438286eb042a52c43d782db0a420cac492891311ce24a44708301124d148645588b3116e229c45288b5114614842dd83ff05fa1762195c877042a52c40d0832b126e247447e88d1127216ec1ff87c3855e4e52195c87728be52c427988eb065623c447d88df11ca0c0629085bb07fe0c042ecc63b0d0244e2195c4f3034206e4926879b0f2a1cfc412832b1236233c1ff8523abba45f2195d4f30c1a43dc89284f911d10b6e436885f10b221c4434886f10ba4934279929329e50366a2f887710c615b42af94c1120a129406c85052586061cb5082f30db255c206cc87728be218ca608905094a494cb8281bb03721ebc06c88390a8a06140c388c90586392c13a889d118e23443e188b881b321dc10880d9032a21dca2f8863298252c448284df094a121c92981bb037221d4af48e4b297600fc14d82c3058a0a64170863511d6175c2ec82db10be0ffc47842dba86e0c54a418793127233bc47640d990ee517c43194c1120a14eca58849f09f2137c25287af090e494cb8282150a4606ec0dc96a10db20b6c091818d05b2084447588752bd253b442b803f01b20ffc06a88f111562474195891485b752c418581bb004e008c0dc819d11920544419831705b6392c45c88cd118a216ca08c3ff1ec120ce0dc82c305c2392c4194905a96215b4013801d0aca14fc2d983a309f206140c38379085e5a8436f848091d721dc10a88f9116624dca0888ea920313e41e648c1802a157c8964863a96254b410a855f0372005489694c1203e24044608863120a0ffcaf454ed837253aeb058e2ca9cb3afc0f58e24a9c31c242a254dd837606e436786d1053253260ca820ea983007400a8084904f069c41354bb83725862a58c0cd0ba25a82a2fc023004e007400a87f4a667061c0c78027002a05c4178811c86870d0c425463d8c7a4ccaa2ec403254d504634081390de6068c93895d1252e1e4c3ca878b104a0b3c8b283e787ce1f4a2cec59d0b4e176a2e5c5cb041d4fe69b286750c8a0af29fac23b05b14f96237841aa7a306ac1fd93c38b764e5283ac0170e0e41d2948c6610cce1ba2933cc47080e26428eac6df0da219ba880c187031e0d3c0b84fa98c82164a73ecfa9220249ec9484089808a0222737c6f324ce0c421c3d1d51cde0e1c1c4837f1cf9418612a934c9cdf0e1c73783831ce10e1e1c3838f071a41826b7c4e909e613bc6b753b7834a068c0d089b4a753137426b868d0a2d4e863f9918697a72f345878b9d299a) (q (ReplayFast.packedGroup 6 0x298a78dc5630c5d36a607c8da89e2b25544a8849112b13c4e4a1829d128d3c4690f81e49e1f09e417d4ec3956a2adc2718abc9d7b28b41548a989d530b6417c46e18dc20f32230c46122d939ce06b861a9bfb4f5c3bf4c6b855e31aa5afcb5f07f62d52498c9311a61379e4d78d9587fa324a4fad14f061d16fe05d85bf113927964f284ed13e917c62f88a9a96a72d4c6ca8d1a9b6f468c5614d959a4a139c6854b53a82a2b125a6cd9516a6138c5a64d9589ca13c468f4d5d9aba13bcae94d5d969a13845a54c6186920d1c007855906e92116283932489f713ec91d4843908a1e4442187df267124e624a8ac6926f121c49b83fb15c651fc2448d9115d924de2438acf0912125c5688d9115b124c61fe83ff1ab924b6313861f0a9124a6524849714a1249e51c8de714792496a4389dc84d703e4135811c9137226c096847e924345c4942491f84ba3cba48ec68d2915246e397936092335becb3649178e12494a48acf7b21fe3d52489c6fb0bc1244627588d4918f00fc463490f8a0a0f4a486c2ef044121d601f8874920b1c4492948fd8b7a4e52476c501028a4472033c0672899238e42e817091bf04fc0b848dd874e49da46bc0cb005521ae340886a91ab04ec900949d293d22d6a43913f2db1228e20381a923e122861ff9492913711f44ee86470489226616a82f8912f345cb6c94b6912b1b7c36886709127011c9ab48918b125a8a1a1c3432609005e00b8db6911f005cb85434b802e0d2a09fc017027d1a2600b8688911b005cb60488b802e4a22440c0172dc521fe00b942c90fb005c9934879802e4c5a439c01723b1217600b92d69027005c9034723802e46ba34fc01722dd185e00b918c8bd7005c8a1456f802e44622afc017223500ae00b802a8a93005c2b74543a3ca29aa06cc095014900fe39180d904ee00fc290c26f252900fe06c82770e460c5c01f82c2823f00f4165403f81b209dc391803f0a42047c94a831705360bcc170888110e60424011856d0abe15a40dc8565002a068c18787970f361e4c3c3879123320a049078891111a21fc44d888b0d0213cc7378451088a37cc28c889511261284a1587ad1e29047e29086510e460c5c14d803f037606e42a1811f04da3c7c7908f111d523c3c8ae85730bd61d643af875d2262204c406935f0c2e214434f88810e460a6c188879b0ea24864439411f8a86009c0dc8015023e235c4508f1f1e423aa478781a322ba0c3c3ac875d0f3644c4406875126be214490c4543804e0054125811f10b9148639180d904ee0bc494a42cb8bd6418206cc0d90e4600fc16592950ada157c2a488790cd219ac42c938f0ada157c31888f7030a06340dc81bb1ae615b401386ab0d6a477c26c85430a423e5c1298f1a90f300fc013801510f2047442e4879837606e412e82531f3921760dd81b92945216601380150239152606c82cb10f1036644c8723062e00fc06c82bf049609b4137888f10ba152206cc723062e00fc01181fb01b208842ea8859049609b4137888f10fa15260dd81b91d7a3aa42a48ec2911f06ec0dc8f9b1e3e3f142a4c0ed0a921fda442d1b5255e16b243ec1bb037215dc8ae87590eba1dec40691591f1a39cc78745498bd6152242cd12f0e4503663918317053600fc01182c505e60bc444080d90df20c443cb87930ed64664907888b2c6601b40f84723920a00fc0dd81b901a21c8c7608f991f223f0401c824d0aee07249ae938c8e4703440dc8ebf1f4a2164391485f85d2088242ec577007223548ae82f305e20ba417087610eba238c45188df11ba1cdc40692710f261e2c94e91ad004607ec11085d522b121660dc81bb1f2a15b4013855f002a1cdc3b0915d04a6095478993911f4d1c8e0dc8039271a3e3a2ecc3b1114d07f601b96b8807f176417085d9007e0bcc44d403f807e08742ec8023039a0b2c44088990bb200fc10f82f110b21e4c0dd81b9121a35cc43986f30f16008c181856d0abe15a42b2889110fe147c31c86810e464a7201fc5d905e60bc417482e1007e008c0e682cb05360b0c44d88b3037206ec6b988810de60c443c9885d0c6a0a6409181fd0c72223a0fec78b00460c0c47688b52b3604e40fe929c90bb1bcc44b80230b7a33bc43f40d981b2220444c889b10e64b9444a403f8046176417482e1039a00fc165c85710f900fe42f803f0046073443e802303f606ec2b2951b0c6a226444082af0595215e0dd81b9056e427a2ecc02303f606ec00e855f0372159400a88fd062e243c6b985d910ae0884a6082c511ee06149f68377225a407c44248578bb2243c47e8317058a23dca8a96592b41176647e8317110223f42ec885d10ae0c5c01181fb044222541fe82c5111621c62e292a290bb23f418b85d90536008c438830f0f361cfc42b81eb0f3d176648788fd062e0a6c162887111ee0c3c3cd880112221764ad788948bb306140c6821f112e22541fd91371116137c44383d310ba0ec42ec4911921e06e40dd8d730ada157c2b4856511222254244888c921f4a5447e490d8046073443e48fd8046073447e887c920f34ac1eb48fd804607ec0dd85652a3623f431a8905043e086c42f803f120e0b2e01183030376220443f88970dfa4eec2de87930e4e3f54165900a920f22041548878920b06e400a801d010a392a47ec02303f606ec0dc856511f9) (ReplayFast.packedGroup 6 0x19c49aa8676913b02ec44e56fb85120b0ab7cc56f05855bce2ac85630c515bc61e696e389920f5ab70c09d06960f32853d0d5214e0e1475255eb870a3ba281dd5eb05891e8e1c587a2a06f0b0cb2995a68f4715f40f587a28f6f3e9481b903b06b7167c04c83db0f6e0d6ab6fc06b06955b6e23794eeada720fcb68d4b70955318e0e68c62ad9f30d46f98c12ad8f193c2545637ac6e2a92b61ca99015a2adab60cc2b23e63042b5fcbbf2b5e2e62b5ecc132b5e30d2b5dd6d906e2352499056b19ae65b644ee56ad944a28ac9c5c2ab14792f7e0f081df0ab24e2a5c6cb8d174e0a945ef402589c600921efca7f15aa29341ef8aeaad4f342c4278c8a99a32af454c8a0f19a22ad2b52c25904b63dbab51d4c105294b7651c92dd14695a86a6082988ad716942a4432d8ad60cb499e568d8dea1972a82ca05021a2902349c2d90d265412b42ca4d25522b52637c13b18dd59ee130826d020d35ae6b5891119695106a208e6aacef1a4c16c56538dae594ab38c88d0cdd0b5616a84cb1d2d599e37181972b7e382aac4c4f12b1104a65388aa1148a04a454e565da44219c432281e6aca71694a6054898d325222b26c3d107ae0edc288560b828e067407e82d8826b006409a560580ce0de2af7d1530835577e8b691deaba70ed43b455cd9bca2b8a6c3cd872295478e38591e2ab8f019c1bb55c3a40e077aadec6d705a60a62359c6ad0d655316a628428ab6f1b5c1698294ab5b3b94adb8e2cab53019c1b95591ab220e7aad3c2970532566e13082c4ab332e5c0568bb2a01b47546dd892d05793d2e8068f4aab230e94251956cab1f191415b931aab031c048a6555d890e5572abdd12103c955c614586e8aaaf06dc16182890339226e8b8889aaa8b115421d5543887611648fc553d820e00aa293c5270c961522a9cc4af2dba129aa99cfa7153d54b64b289af13ce53344f6552186ce164aa8ec3fd1911545e27084ed196527964f284e109c627b2a85c0171129541634b8548a9ff0c2c448919ea9e727641fd89e6a6274c4c87854f18886116477e54ef81fe477a75dceaf1d76110475846b38d661ba2a76c16d0a7606daa6ec5171bbe0f4276dcee11d5a115c76d54dba9b6115422b9032a9b740b422c905888a7114c7a35085889e11442259084a9ab22441ba54c18c9a19242a454bb8b461ba2a58c41b2ac5528e8918674a01b094c80654938cc619a43744135804204d2a3fd11904e918ce12a8ecc8bfb17f431954678cca19b4374544d88ea1ba2a20d031071641027efcfdd1fbe0e0472c543d911a19c230bc5930c2d50e61cf8477074950b63228670a473163c91c53a9a752143aa0ad05f20ae115c7a55411a88e0fd44d653f58dae1b343385267a4ce31224eac9d5139a18344eb53ed826a06729f5c403183911a689081e682f704fc0ce40258cfe00943fe87f90fbe1f8c234817b09794f5e02c94d49bd715fc6f553b7929e2504086893aa72315dc78451dba3b64e329c7c6170d6d4dfe44784d0801300243b05367813a06723a3c34b09b106460c8818902e1002601b87470e6e00229aecedb1f2e415a9a8c1590aee398299cd3812cd94cce9ae93089f1715dc2bd8f8aa64f1a8413f53178abe11fa984c03927bd4c168668255202d4b762478a2c9bf34e343dd872e98a756644cb42458bfa09125e3cbc718a60fdc6fc4c53978e31042008c3e987b314c62883fb1879134e26984d18b460f320c9c4d103254b5e1db85a4a5ab596c18952cd92ea0ff45d54c7b98f626a24f1c9e31a9a0fe44fd49e38806278a95dc88f09b54ad604b8f96822300dc08893dea5270f6cb5c502386960ee404f4de99bd2097412990229e6b4a4c12c824d1e694a4e7a082532009401e1298259200d4a467b38253202d2f1e6168c2507f630aa5a1c4f109c62d0a4bcc97907f2100c5e35289813a0f2a935d64d219148f620180ac8f6721f407346f78dee06a403a87b2a43f5c1cb46510989e64422906c0c9041d3c3e1288f0ea40f0194030819ca3e30fec4aa47d5820a180c3ea4e73806a39ca8f2c0e50339095e12b94669f0b008408e4f79a56a17dc251862e9eb31204096811c9ea3010c8a3443b9f0a10ec7bc84531ea110ee21d843d1eb13e16ae18f84a3c71914a6d46bf8d021afa3a0c0b70b761d028ecc25d2ce146d61e483c70b4613628d7c19d027e451a8d6c643094619da0c5c64f0266523c6ed802b10fa052c0ce40678316019a8d5c18b25a922460c5889091c7062c47151a383164a42670c18b19c1387e0c58e1e9a8b062c6a2518d83164b32673c18b19cd0cc60c5833080af062c02b5183831657328b7c18b287145b60c596d2a29f062cb52514d83165b828a3c18b228d450e0c5943ca283062c9f545fd831617f289cc18b261103fe0c580fe90bb062c42e5137831646aa106c18b04191a2e0c5868aa243062c8f1511b83164532391c18b0e4517ae0c585eaa233062c8a046e983161ba20cec18b0339442637694f0a1c7068c8849218a0c3068cb6188ac9f8b0abc24b8df29f4f2a942448aa09f3b062c03383749f371c2425091208bf7158c2fd92750531348e0e687789a07340c4ea83fd1a453e666f98b9a91c3087c4704f97a2ba00e49b34f95843e26327c7c2f10a21382609d8e089f1b0c5c1614f55956e3cbe2448ab29e430ff45cd4f1f8912))) (q (ReplayFast.packedGroup 6 0x37146c84695aaa21a5256bc4d128a245321fad60f2a6a2b5c1fa8afaaf3f0f3c891579dac8e5c1abcdc87f2e0d5b966238df3182d168e2d085a328cd579e260842aa3b7166c8ed4d99873a36649ee84c711215706af38ba8a2ff13e42155103a2fe274c1fe8d00986f440cae04c31986230dc1fd8c34a9335264b72898f07f6265abcccb7f16ee0fec5c05797997e342c64580a91a195e5675e8a5aaf275e0ca074c499876311c1fd8c48af231e349bd85cd114d0cc6198946f04195ab6b8796acaf1f1aacbb5578d8d525daabc5d14d2af5062e0c581bb1ae547c64ab91f112995e26a3882bcaf0f533c38486752ed65e168a682bcaf070aa454f5781854e2952bbfc94b1592101c563577d8dbe1b44b844d21808234829ced479273a115487b52978d864a5a3f5c2a315091a563f586e8878f55441e483c70d2a524a6a3cd470dd15dee3228878aef312a4bbbd1531ada4c422aaca3b0aaa2c02bbad4751b8e222a797cab71e5e2ac253dd533281259e4151848914f558a6b148afaaee737dcbb44eafa0fe3df422c90f2969313bc2768b489a4300e401e8eae99ff403c165908893a3274467f83ff1a415dc624483fb15a15dbe4118a2aaedb114408f537fa8ce3ea4b83937eaed71b5c366866e96cb1b7c5b25769a9ba0f5abb3c4c107ad5706ae08cc4a92b131c1988f52a60324041eb4823815a28e2094c0ad02511cce3998822972b28cc5ca8a9ea0db4c045174bc99a1627342038d0c96cb1b643024b5996b225ac1fe8b6491434a3483646c9a92a2f24a4a88a10d915d9643f83f0aec72f044bb8407177d469601d91a4aec35c9c51648078c72201aba5c23305315a96844845721052d465a88c911a425334694568389f214e4a8ed1c32109523e8a59587124947a600991e8a8b71b7c14c5413a51a36ba9bcc6f310654b3e95c907ea4833f241298f2a903b207439093789ce70e2c739401f891a007a421c4e710851676377859c8def100c37b45fb8c0617ea918c5772795196637c8658a27702f407351218dfa5a0a300c6012e9542d62fc941289f71c1427d433780820cda858c3ff24810926300824880fb1a4403e50a189820f3c2ad83cb004242762ae842ea10b072c89043278b1e1ba2006c3270019186e0d092ce806b00d430d45e9888a17a2840c6f5246141f6274913a9bdb37b44ee50298c9e523a43cd51110f13fe689f94869bcf47cc6f34c8f935654746474fb9a8b62efa1adcff5213a3ee4863835b21613ef66858cfb07fa27327a9d4dd0a2e1814b2685489b5f3d4c8428dae9ea741f484084571ea53d0e7de90b52142432c1ad8ff899433d0c79f84392051240648083d08ad721d42b54c6b98d6317c1538ca09e8710d42278f42a6775a9499d575fa04e3d0422c9042ade35bc41e8575da8e2380265dccbb15495d6e24a8f2e9977299c1548a388de332dc3788cbaaeb30a54a88856eac6f58dc51c5757a9120be2b51d6a303720a42aa2cac71a9e37cc54d507b887e551483d5755acca2f0aba9c01923115d461578ad89bdf37bc81352a98c0652e48ba49038dda240a445d51111151f0605685310ff21f0452292a915395066a0c8aa4ab7f121cadf563594b60a745394bd197a258d45ce4101820206728add3df255e456a980ca9b054629d249cc93915812e561518a78970b4c041894af38e0e19c2152cb8f170a0a945ca46a783461bcc35348d595fe286c579941711a9550e2af84808ad7204c2b55215892a2a7a8fcd1f92a86485421d574f81fe35128fdcac1151647ec52e41298a5604a2ba6c6431bc13cce2578e0a8a4f149c37448478b8e58b21bfcf3306fe211aba5c2d304855d2604e83c6ae8f481c8c4574585a609848b75743807e005aba0d487073d5cfe15482af14d55cf6a438e4a82f706b40718081010605ea7ddcfbb1d315cee0d680e6ae731be4188418b8612062ab9bc0951f2d5cd609a884cae6717042e1900c9f3f3e7c73156f580865bd2b98c5c10b8624b444a572fa65610b4a44572d83960784890cdb522415cae9f9862320e95ca66a49728ab8f2244ae35729a90e4c841b84fb18bca461ca284925924a35ca5d8c1eb1f612ebe04e802a9713047488e434397222e245d88baf06862eb2b93ca99055e2aea11bc237047a0af2b92cbb9176613c458457238366039ab90c34b09ad4c66b3a9650961f4c64587571fa57e12a2b8ec18d013e15bab02d4890a214a266628c791996533459e42d7885a39f2124c2d702020922700c3090ade00ac0ce8101053134b6700867098cf0d2c9444bfd89e22d02094ca9902522a925f2c79323321e5c3c38bfd0502319c9078be497fb2ff49078d2ca34f049c88e5197824e465c8d39604ae3737cc57057199a16322c6db8df2ae2f446408c53eda26e4fb2b2bcc8b2b5e342a6aec1cd241d346e27784ed16252d3e6ae8d1b1a1613a45a7526b890e0e8caae4c6380320de21d7d26b18c60ebc83f4c63acae0e0c8314bef9752318c5f7570fae1e0aa41568aa8ae1f5c3c53547ef808a1fbab8ac389209d54863259520ae2707a47e1570f855e2962213c42702354b962e3964697872f0c5cc4d0f9a222f4c6458b4b1a1e4b94685570b8a220f5ab84c66f04de36ea7cec0672b223e72b82c6d50dce1792b81cf2b2002115c7fd5701a07e5bfe734838b205d4fc636793f0adfb) (q (ReplayFast.packedGroup 6 0xaf433486630fde0a6c14c812b08f60f5c9d288872e3a16843e8978f1122005a3e8c2f929125c645a78daf122a420c22190da88f71ad416bd60505f1062e137814d85660e643f7805f27e6053415e97870c8a062c8fe822105ae0b8c23d83610266452c8ba8299040e059c1eb89d10fe911ee1cc82b327e6062c11082d705c6017c8fe91d5029a0af432297870fde11ec1448283040e059c1eb939d0fa11fd67b08a5c8fa329845e48f6088f708848f494c90532091c2b1919f041d0b5e02f818b07320acc9f9822123fa4754bb5814d057a453437595810c8a5e1c3f7829b00da0be416b828329122d5c1b0914b081e11ec7b088a313fd11ee3e8847b09be0f5c5a6447ba9321fd423d884f016e30525abc2f92912081c2c881b710ea16048c18f531cfa0f5cb8c47d1964a314460e891118b10b5e11083990fde01b41079513015e03342c0835105ae452c6f685a51bbe59343e88a5d13a2593ca1749ff96b227fc5ab8c9507fa35aa64acd431222325a5abc9f1122226da451d1f107fe101c6a68b57192a24446a047f5a93211ec91b8c1d1146307a23dc98b109e265a16bc2d708f5062e04180e501c60acc1cc976b23aa053415e95810c8a1fbc02f8213290e062c3fa88e705f2379c771c1bb050a05ea6f3c08301ca038c3228299025627dc6f38e7d29de579c2b6971c9bcf191414c89f70256020c07280e301a209dc1bd88c72fa25c7404895e719ff510cafe82fa91cf544c419c28505a206723fac0e5029a020c071918c829b0e6415991d527e61fbc02f835106f60a6c12582b7222a05348fe822105e60bc410780af030e0654066967d0fea41cc110820f019a1fbca6e83d70fa11fd69f9806d1cfa364423dcac110660f5c26f894f114632744738d30829b0acca8a808301ca038c12583992ed61fbc2c093f300be0dec14d82f304da09841788cff0c860d9c1b0814d033a11ec73e8605118e1524b2687d0829b06346c880ff2ee653743fa814d169e504c6f34cff8fde0acc07180e505e20984136839905e6545404182b70496194402f837b1dc64fb407f8e7d1a424a3467f4ee384da092c14d8ee31cfa41cea6e94129dc7231cb8c834b2e151f463e88de69d970084bd9819c9bcf581cb534daf9b6e2b1a6b1c6fb0dde357a419d6291ac50ace8398399056611e441984f9263a1b3c10994870106039407180d10fde57f4162824b058609dc02f837b281609b4130903b230639f44638e01139b024417dcd212fd24a343ac87610ef61cdc0538ee305f63b2a419d07307320acc98e86cf0426521c23c808301c60dec162824b05861fbca05826d2076569c0958329145e00fcb8e95e71cfa4b3a159d0731bce0e641bd82b28a7b20cc67d89cd07fe3432159c05f010a47f48f482210fde57f4162824b058609dca0582f104c20bcc17097e724720a240f1820705660f441eb84f91d2e067429e8e1f2fd24a343ac877b2fd50ace2c08875251a0acc6d78d112112420c35090868567164428a888f0dd214f40ce84c509920aca834d08920d23f748d88f56afd7403c17d907881e703cc01c854cafd334840e45073858a0bcc6f3907304261c4c16282c307321fbc02f82f104c22494bed83d107ae14446ccc3b907623662839cde720e60b14161805f04425f9e1308d732f86083c0ca9321233d5f768e18890af871744ab65073858a1fbc02f81b92472521c2c881e30426081c3a591e928160bc417982e10b02555c38997c302a1379e1cc87ef043e1d2c8398de72dda1c34bf34de79bce0e6410a948727e2432481d965ea0e70b0c1cc97dd0a8e061410a948720cf4fc4ad34fdba0e6419c7ed91b11e9d593eb278e0cafcf13e4bf0cfb107a1379e6f383990a8e061416282c304c20854a4393f10531379e16297dd04de0b14b4082f30fde160402f821f07ae137c9f88215290e47f443a839905360bc4130903b2cbe53747a98e7d06c6379cbf057e5827612eabf1c36307661522bb3d14b2b0e5d9c1e857e1ae363272befc94707fa2a72beec21507325f6e16282c305360bc41798261124a597caa257d9a27e48720b3c16d02ce0672bebc34b09b936268f884071b115f5614d802917295f4e98e965eafa3191470057cf911e1362b8cc7d12e315f3651c8a3b07f628c2159c2b3290d594e36f96528c571564315578194d65e045124d77911212a26a8c2472a4645ba4ffc9ff1aee0ff46a857cba47249d4b2391c30dd1040607e8100af9311ec239839caf8f452c1cc9310aa435484be2cd452f87223c37457c18b86164a8fcc6e30daa19da83dd05d04aa402a21dd1f90876115c83d57bf8c8a19bab15d62b14715ef6513829d14555eee37186d50ce15ee6168816705f158aeb158a0286ff0dfc6f457b79e92094c805562b944a28a43a68a3eac5358a4b1557b583b63ea2bd3d7a714b95ece14c814b0db55ec62d083c49a17322c5de8d0d197e342c154893901515166a2c85671a395d3e0c9974eaf5f16841e54a83853e2a0abd6d45505f120ce4e68d0d191633ec37e883294e30aa414f8a70ad4b1c04338547989f202e29ced479273a5a92bd5ca9d154e0fec55257a98a2e10b426c57a785522a6abd2c6312977548c67545a18b4252eabd1d56d2925440e16b8de89a27344c1e649d1a2062742bd0cbad179e10045e64bc197522f042008bbeac1f) (ReplayFast.packedGroup 6 0xe9c041808101ca038c10f829b028e1db40ce93ed026a03fc8da84df19a62a6c187884f0f361f1cb42476d86965d220a3d515004e0394071821f029a0a6c3b6883527da03fc24383a7073a5dac1e784d9028d20d6a8a8875090e009c1d3808301020394071821f029a0a6c04e834b005603fc1ce83cf028f58a4a998f6b0dfa0c44457879b0f22051ca0b884e8edb545443a80270106020407280e3043e053414d8835031a54dc07f8487073a5dac1e784d92c525024a9986fd0622228cbb8876c91472f9453c81cd149120d624383a70536067404e834b005603fc1ce83cf2c5254cc49b86fd06221e6c3c881470edb3dcc50d8d6f21ed051e50a8d5f24c6355a013c027058a0af443a81468b4b128c4ee41478c8a5454041808101ca038cb8e8147235e05ec0ce834b25da0e6ca3984a306562d320a3c08301020394071971d02f6067417c81470a273844015402785e2009c161826d04c2038c0a683ed01060204072821f0536084c17082f3106a144c243839b07a2228c2c0945f033a1db41a581cb24ea5f2c2b186eb0e2614e45ac4513829a038c0728261004e0b0c179883505c2084c289824b07da03442d28fe921965cdc77845a58586020c04080e501c6087c14d88752e3a06741a58b63039657e4be586eb0e2611e42d28a9b16d60c422d2c4df0586038c04188752e3a16925b5c79910361e4c8cc8abf159242049078bf896c70b0c14c86cf2fa52d5eb7c819c8a27009c161826d04c2092c071814d07da020c04080e50536084c17082f3106a144c26f83d328be5c740ce834b16ae121c1cd85810eda072c93a97cb0ac61bac5acc42916d610ec645476d8eda0b0a5abc3d3029a020410f80d106f611e438993872f962d8a41ac081043e277424f864f02665f1c6b98713033a57e4ba7451385e60b8410980270586098407180830102039414d806d0a260e6c1e8858128be28bc451819d06962d64be5876da8b640da289c14d004e084c17082f316ae092c07183ed01060204072821f01a20dec14d8b630372072cb7d819d0696144c37597ca8a271db45718aa706221e5c3c988312332144c5808b030c7254223b6c06d16d62e2455486390eda2e9c5838b9d20fa2e823b6c1f10eda20d4b464b8999563264654860d21e52dae03683110f2e1e4c3b5883123322dac5c481f1258e28fc3068a3297132b649078a5096d71e4c8cc87970ed601b40f88a31241e2daa5b1cf431e023e5c1f780951fc12d6637586cf0532072c54d965b06212d5e16180e301060204072848713ba597c98e86eb0da221d4b8e819d069611e4161848713ba21d4b8e965f0a2a169614d8b1310ea0f4419f84f9206e072c2d24b1395422aa42468a9e8b4b01b418887970f361dac2d28b13091a07c45194b138f222b9457b884b152d16963cb876b00da07c451a45139a76483c601402785e2009a26bca9d07f62a9a1add5f72901009e07180830a26063404f802710ea157a013c513031a545415b826d01c6053407293ed004e03fc2d28b1309ae020c1bd8ac108760e6c3d6835b0ab2479a589d51505e6145a2d2c3d107a60e6c19f91d52ed6169426e96710e021442289c14d0a26128c03f4513856e144c109927e8a270534071808101065454072819d162609b4289837b28be0d2c01580ff1582143c1ad839b0875144e07180e5033a2134071808101065454589826d01ca144c1cd8b4d9582143c8c1843a8a27053404080832a2a2c4c1bd82f30a260d6e5a78daf06b52c4e1e988ad85e6144443a834a903b58a43c1ca6707f6297a34ccf97014a11ee2bd90f8878f0f5c8118510856715848f385ca831758a4b0a9532829b0a6c036805f0fde0e64159814d0cd2062c3a591e923fa1a646ec82e305e21b6c15e847b06c240a4099914b1ae607ec93981e3040e059c1eb83c713a229749488d450a7a12c43c1844708963d3a3c1cfeb103a42b223dc2b3029a19a40c5869905e20af48f482e30db60e646ec805f23fa198c3f787d104425f0ca498ceb237e4f7489f85a108f636bc8108a5c8d33062c159814d115a09bc15e91e90c0e0e641a8806d06c2452c2fb8b130d325e3c311953129251a663349273229617dc13786630c0e0a6c17c842f291245cc34c82230506082c47381b71b5613e429e8a5d13fe097c3c187810f8e1e5c9cf89ab192250a46444b13857a0e643f7829b124a088cbb38ac114ba27fc12f87810f2e4e7c54d49ff821a2842456c14d04de0af402f818b23fa47a43a582b30cd2198c30387ef07320a6c3e882212f86524c675867b2f1e2264ba282f9237e45cc6a5919f27ba10c4107913f03960e9c91584df13fe2d34456943520423dd421a8f56915b01b49cf8e6f0f2e1e6c3b5875103e22c4c4568bd8969b2a7c9cf8e6f0f362d8c6bd8d5a93ff29647378a6c8fa336042f2447b87ae11ecbc6869a88f70f446cc83d683170acc0a6839900be038c072808303160af423d8133229623dc0ce80ff0696583a23dc21300be053407180e508f6062c15e8ee30566020c33183990fde521c14c818d02561f445c448a3a8be5c723e8c18d043e0bdc17194872a2a21d4be8971d0fa214341df84c72f451f4633186690b42366492b956d29761a6ca49447b8426062c15e82b32a2a020c07280e3029a198c1cc805f290e11ec0dd82851d965f4223dd4871ea2)))) (q (q (ReplayFast.packedGroup 6 0x2b2c54d8ac31422554c566476dafbe2a9229ed63f2c7904d60138221023e0b0c8f4874b10ea04d402280850ade032402e82c30a7a088230bc61721ce10e47c44617886e11447ba453d84c2232209ac14d004e0884985811f049647a43a5837b053601b409a86170eda0f242b391df0f8214f23b6c027023e04d411081fb04960dec94690688c2f009c08f81350c2e092c1e8814d073a009c110930b058609dc3a5837b07ae240429c85a1050e4a34afe97e90eb21dec7ab908904ae403a30bc027023e05343b6861707360884985965f13a2432209ac221026a0b0a3b6c0270442047c16191e90e9621d430b8045067e02142b780c900ba2bd434cc873041d185e08f814d077f12a41ce4135a3d21d2c43a804323fe098c2b780c91191047e08f84a527e6009c15b811f04421294b3e81870e12533cbb5911b041d047e1798135023e0a6c1df452d97ea26221dfc2f127e6121caa24135829a009c110930b023e04d41cd89d11b5e432209ac14d004e1d2c08f822126160acc0fd837b04da092c09a42b38792156c2d183e8826b27441df411f856e009c3a58875029a047c252967d0e1236ac0c3813504424c2c1598901067e59c209ac1350739047e1798261023d0efe9468fda823f009c08f83bf026a0f5a1e2c9af1b2a32721dfd1e904420f5c16cc0450736021406491d500ba083a0a3d28d20dd047e43a814d023e1c1c09a839d0cca0bc4b4085e50b02170c7a9413587364fca08fc14d004e0adc43a822105e24c2c0db811f008a0f441ce94730cda1994a4a970a823f47a43a58085019246ac02e82b3041e5bc41cd977c804f053408f82c5057a169410f80e301ca02040418027023e0b1415e951510ea19140a6814705b20e6ca39918d0b46319c0ce8289050a15bc09a83c505ee0efcb5b83c7a846185a1dfc3bf0a1d0f161e388df05f104d6a448135078a1b64b8343c78a1a0efe1df8cd30fe90b6608f82c5057a191497680e301ca02040418027023e0b1415e829b2a2a21d416c814705f23b8c1e3852d11be37a426f96ce8a5b047c15e82c510ea038c07280810106009c16c82f902f604ac08e43c7823e0b14a8a8daf028f038c07280810106009c08f82c5057a21d4322827701a20dec8c68147073619b41eb83c7123a1acc8c195f92fa2024404e819d050a33fa1e3c14707360f5c08f82c501c6039415e951510ea0f1c212c2852f7206721e3c3d705ae0f5c07180e50106463413b80d106f605ec280856f2306024467f414781c603940408083004e047c16282bd2a2a21d4322814d05b24bb407180e501064634040829b05f2051c771817b11be37a409584df079e5b94af38e7c85b320cc16c414781c60394041918d074e020410f82f902f6237c280812b0ade137c1e796292bce54cc93d93bb0f361e4417d9457028e0fec42742fb98ee49dc6ab42d9aed604d616c88cd175d047e013808301020394071811f058604d409997c710ea067407f8bae826b09b4013813505f60f1c07280e301fe0e6caf3939d15810f1e17d839b0b0204d408f826d04c2092c01380830102039407180d1029a0deca2f83c72e0e2d94bb243c7abfa0b0c13b945f0eda06744e6856e85f7047c0a680e301ca020c013824b058604d417d931d0da20fc404080d1078e517c3b6819d0ade02447808f9721e10f1e08f813506510bee09a8213023e5f6a09ac11f058609dc13682610496039407180d106f604d41cd95fd07ae0f1c27c9183251a0bea1e3c135023e12a217dc2fb1fba02547724135804e053409a8479079e0e7209ac11f04da092c01380830102039407180d110ea04d4b2f84d71fee3c047be809502b21a6209ac3cf05e20bcc1e388ad16ad047ea8a865104da098412580270106087c068814d05e60bc409a852d0946190c1ab88750d76231c21284d7023e334c1df9416823f3d9c866901708ae047a463c52d029a128c041813500fe0d5c17882f32a2a092c01380d11bbe135ca0b83b90abe228e01f95ec8a5b0bc417982e1056e5454130802701ca038c0a688a30a5a5c1c36f86d90c0a5df41cd9473118e517cbb248c7ab4a5c2a296c0e301ca009c15b82e105e2228c29688c70cda19942d197b12e6a0f22463c0e301ca009c15b82e105e2228c29681352a2a087c66990c8914703fcb2293ec8a5b04d4a8a82f12ac2084c136824b004e0e9c10f837b053614b41cd83d709be0d6c3e0d28d2c790d6eb8d835b0f823272296c13505e20bcca8a826d0496009c041808101a205341ce83cf2ed6135c451852d09b2505a451c4d7114610f421f8f7e91473fc477b973721b914b6463834b282d135e77f8ff52e6e43b209ac14d090e04d432184d72e0e1fccb8444d7829a121c09a835705e20bcc10982b72a2a19441368261004e0e9c26b8a95084a14b44518d4f10692a56a8a88d5843e334a26bc21f004e121cbbe814d026a0394071835701fe103c321951505e20bcc170865104da0984041829b1bbe387c37584d70a5a228c46386bb0772505a451c44b08923dba41acbcd18d230046918d308a5b434c7b4976d2031135e24383a710ea1aec1dc883515f614b426b90f715c6114454a90e3143920d6ab097ab061e1e6c3c888d507f62b6c509926315a5051e63a92771a5d04d6243814d026a5df4b834135aa2a21d41789561056e084c179826d004e) (q (ReplayFast.packedGroup 6 0x524c6d78881186e43221dfc027057a2494046821f05360be41df8145223a137c6d790c92baa37cc56343bfa8e25f2c28689f705310366046835b04262494a3895fd07ae1ad417c815311da0dfc1d78ab11eaa408406c437fafba0dda06cc08d01a23fdc06c8f0086b702341098925043e0b8ca4486d307ae29746d78b4f1a1627fc7bd435784de02e20c5c265216a20cc36d40b9804e023407280e32cc251d4b2c80b903163d440b1885c85b332e42718cae85ab321c64084e318fd062e05c82bd0c8a0b6497682d9004e0234109870101720af4322835b06ae0394071821f0536121c16a84a1031611bc29e979685ab009c05c82bd0c8a0d6c16c808d06ae039407184a709f6460c16a42d981720af4013808d04260394071837f05b2452c09990290bf652e40ce42d9804e02341bf8df701720af4322835b06ae0a6c16c8daf2e32440c52e42d9804e02341bf8df701720af4322835b06ae0394071821f05360efc88e81451b5e460c16c43bf857a009c04680e501c610946d78de914b90dfe01380b9057a19141ad8357011a084c07280e3043e0a6c243866d06fe04cc250818b033a11bc1df437f857a009c04680e501c6129c91d837f0a2a1094bab437f804e023491d82bd06b6039407184fd23061094a21853d14c10d6e04680e501c65984a3a9659008a0d340158dc72eba1574a3d913686af02e415e8645004e023407280e307a20d5c1ad92ed1bee0f5cbb98511229639f426483b1156206743c68a61050a0dfa1adc027011a0f441eb80b9057a191410980e501c651d4b2c866d28e60d6c27f928f15ae129c310813303161c8c3f896ee86b7009c04680e301ca02e415e835707a20f5c1ad813309420674264851086b7009c04683d101c6039405c82bd07ae09dc32896612bce1094a218a612c82484c79d8f570af23dd21abc3d70a0e142c476842502ce04cc25391831cfa04a6a218a6081730bcc01380b905e25bd40468df70496087c14d812925a6145c1ab89392f2e2d447068401158d0d5ea098cbe8253009c04680b91bee0adc17896f50426087ca3a9659053604a41ab87ef07ae0f44bb984df0a220e9c1d88e7d07ea20d44278a9e86af190c1ab86bb008a5dca094c08d04260394071966128ea4fb4170815102521fbcb71979082535584b7a808d01c6087cb3094752b4a04a4b149533061e1e6440d8f2f22420d6c1a6855d23be185c567435bac9a5bc2094c35b07ea04a41ef435b87ea5b0a05cc26d05e602e415b82f10cda121c013829b06b64b4c046821f24764e74bcb435b804e4b4c04680e501c6598428b851509424fb426282d58a7a2b0205cc2b7004e023407280e32cc202e402f87ef01160f441eb964928ce131c178851109420b549f640b98cca009c046821301ca038c10f966128ea59641ad8045069a00ac2ac855b0aba016c89b85eb07da0ec41e7842f01724df22f5c5d328ce134c1e982e109961a6a1adc6650cda009c0468213056e49fc07280e32cc251d4b2c829b1bba0f441eb85a326fe0d6cb25816510b90d6e36c808d07ae0f446ee80e501c65984a3a965906b60ec443f8f8f0942541c9f695e702a20b44302435b811a0f5c26f83d1074e121c109821f28ea240408f88ab2ac214f41ad44d7956e14f46f98c7c877f4fa416cc43b2f2d0ace2088910831719140999311033a4aa4ba796470531053627084ed19d9047e4559768804f009c0a6811f2816087c43a866b0cc619a41ce80450afe02142f290752e6617e4a38411f804e047ca05417ba19243c478083ef2165047e013814d0cd60e742bf8663023e020c04080e501c609bc15e887502f638040c594570f59062e01386690cc6047c159826f057a0a6ca8a88750106038c072817b01023804765971d0b420a140a685a50cd60e742bf85eb29763ea42da839d004215fc041808101c6034408e83e90c620d3c17b90230d3a558416c9629281254cc9ca881d031649040de81bf25623adc1298ece85b3432481084d7189230f427484e1164905ee13786690102039407195f92f160a24355817b11320672159c213023f009c0a68221281619ac331839d008a15fc042811f0c3e17e4bc4411f810a01748f480c910ea1a62013c14d004e047c16282bd0b4a0acc38393f9073651cc43a85e51026170497291870e96546416c87c11f620f5c4558f4485b3383c1e88a5d158214f421694428567047c16282b3094a5e1a159c0270442047c16282d9056605341ce42b3829a009c110930b023e0b1415e86450e9621d41cd866d28e6383c3fa85a305662b5c1eb88ab09fe0efc26394ed05f2453410588e68feb121c1e88ac114ba27447b589ff05ee0b8c56391fb15990b668f482d8877f017410481db111e5e2a08fc027029a0a6c08f83bf05862774a6581332f8e121c1cd87f523d2085417985fb085e22b426082f107ae5512456c3d105e255123fac2c313ba0e6c2c097c7299647a443a82210fea0bcc38947f58266193c3fa82990412076cbe247f58c9e0a0c11a95312a410efe08f80270e9621d40a684a30c860d5c35d807f008a5f2209aca8f24ee2b7a08fc135023e009c0a682c3077e0114042805d0e9621d42b790668f8317948c39550877f0e7424385812d020bcc16193f123d221d414d83bf0e1a17949728813046a181457a842b030a0bc42a284f91582) (ReplayFast.packedGroup 6 0x10144b247898f12422a66bc9c919ee0ffc66b4f4daa3a46227a3c4a509420dca7a2cbc50ee625ea7a1cc4b09c6311262ac4e109da3152587cb0f17993cfe2718cda9e47452cb2f421984320b0a124d397049102b65e680ad17393c4e00795fa84930784ae1824921093bfe214952317c93b9e90880269dc702549c14ecb8576009a293c6d70dbe1b8c2934ebba61644544194e9d856a009a68cc40709122542635c40714cd1c661578a1e8b5b1c642d64bd19d4e58348444bbf911e1372469cd1911a629aa5decebb29e2590c773484398d62f42351c4f316211a6642186a286ff0dfc00c801b0d312e66964928296172e645df8b0b24362ef2744d271173539063298f0a9c0326e427889609aeb353c8158d249ad735d44ef8548973f4a0c5cf41f98b36456489481f89a9b03e48b74c3d8c8652d2572c4a507490aae5728a9f055629824bbc0132bbd07b60f689770e1a30f46a684a11c0212943868875043a35acbca4d4d987a07b44bb870d1a9a390410e883f296e3802720c21d2ec13536386849f073e17948c3821d0fa259942e08d4c9c3f3c4c4a04e0186f65a048c39705229e407a631cf011c5a0e3477243c18782318a651cb33193613ac65141ed83da37a67258a2e931340bc9ad8e6883db1754b808de903da26226f4c9770e1a17942e09187074a0e7c24f8d811a9b00649804bd997b224f2685c4711c3d25de6a689771c02342c3838de89c6f4fac4c54e118036033c0804e01843a2e826f8d635153137a684f80290c8a52dc097812b0cee19c436d82d3229a1714ac884a69bcf472c3184d99a3be242a648c6ab234525de648821d12ed365643a85c10b86542a6bdc1670a2d35aeb9885e49abf335c4e483fd19e5356e54382a314dd35366858d4b90ea5cc49514d4988de556a6a1c59b1801350672084591d3925fe4b9897f1be2260a69dc18d031e5b7a229d4db1e7e114c7a6441d80761072655c59b083931ee63d8c809313087cb808975195640fa4bcc97913111c668a8833883db58840f68f9f1faa15d438c8da49a17087469d96ad192225de7258977292e342a4bbce4b043e40fc65589769a77392c10e8c9105e60bc4baa83d709be342cb1b8d23a3e628aa685c21f207e32ac67fc9731be625fa676c1952e3932ae73480d71db932a682c825d1e8d32665178a5d055a2b2a64ac1a112a90c2e0d481a512750a86150830b2f0132462438c3c99132a64552848f1541321e5788aff09222c1263acac1158e125c5654c3d990e30f410a8c75290e0efc10e83a52b2e5d82643d04f187a085463a83bf074a124a63ac7071b76473c8a6972c98cf0854a434c3d94e20e9461e83a5043a085441f976103a2124c41a4c3da09e579460ace4b1459300e84f8ba0980315dc9d981c897f339b412e8e3697eb28ccb348a9e97cb45b42144bd9928e0abc4ac4bc9aea22a72150c2a12f012ede007837691cf239c5cb8b7305562eda5c2c59717092ebe51c967915492e9e125928c9743135cbde9346910b166c4424b8b8aee45625c4ca6b092e299a5b5c3fd188d2d9606791188feb006c3fa4b6384e63a8a20fc1a1083d1fae55587eb147d2d66564894b07fe2afa413c975172e2eac4138bb496af0a9c53a4b51a10a5d1a5a6c1b32c25213eb6c884e95bf28cc51a848d14792b4e386927289f713ec8024a9597162e7414e8b78950709cc3164a778e1e461a538cdbb254527362bf936c93134b345d949158b361f92480c36900d5239eb9f8c85055a3042464d28d205d231e90e94ff0b9522b6744875b1f651c8e3918f3f08a240ca44cd4c1052d213ea5b83711a92163414b48338ba220ca41ad0c91d320e2c83f450d8a1a413a419c0cd041d07b6a728e2d03da3b0240ece4b124d2026240965e8feb00640a892068f9b003c3e647f18aea416a391c44d089e3d32369d48707451a660a880668bf755cc08c80f709b917ae1a080488af3122c570451d9ff24872286c1ef1d310a8651e82a1144d142e2768a3289f7095482144d794e229641518a54899721fc453447f87f629da212ca5b145a0a7c53943dfa296445423e847f0b1e52421dfc1d103be521c0f081312da90d6e080824686170ab4541427190fe0faa013c02704e203440138309057a092c6ce8e192e6e36f2138c6e70daa0c2c9d5418b9e46094c12e8fca82f743fc0bd844b25bd05ee87f90771229036699597ac81730f5c1e884c709a1009e05c940b01720b1413680b906b60b0c013808d043e039407194752cb203643f780451b8e5d746b986cf0dbe1474249931d243e0fd486440d981720b141ad824b0586009c046966101b235cc2558493031611e413895e702f509c673e93cd20fd062e04682c5058635cc255849305e60bc4109829b2fb60f5c1e884df29ba14441d884d72e520eba06cc0b9058a0bcc17882c305c2092c013808d04260394071966128ea0a2ca4396fb2c8e49d40ce97070ac20544b7883c901b20efc9ce818b19f6344413893cd0d4220221dfc4cb0dd214e41d78aac86b702e4acd4271a79a421a0c5d0f51e0a42dc1f790ce81b312bc67a817a8173009c04680e501c65984a3a96590172198c0c580d9008609c46e8975d05790d5e129901a81b302e40139359004e598404680e301ca02e40c5866b1bee19a43318213043e59641ab82bd124a0d6c06c83bf0d56))) (q (ReplayFast.packedGroup 6 0x49c29b5c87f20e523a6ad188e8a6672b1c0d58a9aa0974dac825510d800e365caaf8db8a09b087c1fa454d84f21532823d3332cd92c3e886902d208e10d482646a38d462c3a695c0ff1a554c7e27e931e99c31834a8794d2998f1ba41438ce0997b331c4dd83ff197926fe66683ff137d2e7e02c80ce89b7060c26d4b87973e2e1aa76d20724712e965d28df317b5536e2578e98a043521c81044698dd20a2c23454c9aca60a628cad19525f952ee7b5825d21ad01e60278078a97342a492854b586ea127c1bc4cadacea32b2854c5892bb5428e85183851d3d3dbe85483851d4d3da67b78f68a04f43c48138f00a95f190c97654ab895255bc2574c3388e653ba1e3c6b723ee0f1a609cc35186611269218c12886710cc22490c4a9331b0432b4ca18a22408c28b458599421612a07c57724b259b298ac6751bc218c2902c89106ed40ce6b9932106f1409e95a90b29f330fec7cc5003ac622eea7dbd027200640cc12a8c309adf4814b464d59a0823e5c76a4c5f83de39da604cc0905520a7c62f4d2f86e60dc400796989947025cb744c9f885a09d264ec1e92cdd2ffe78e8fb708863eaa444c88922a5227664f8c9c815b503c056435586aa4c546b78bff1ab234bc6ab8ca30b7a2272a4bcb7123e62dfaa4ac57f2a91327e64983fb193d487e90f9054a2534f2c89487d2a9233b7482d92b520713c6e2ac8f1aa90313bc458547bac3251cea7591db11fd51c61049570995b32b459b4c1f983e47cc62b545f8a4e1212a2dc1e91f55515e4c4825b17a150de20d820f1066556aa17c0d91c051b86081809d099e1b82a09c1591e913efe7df905488f7071cacf847aa7db3a9c12e8e44a7d710048644fbf83d23efa9bec7d726f94fa62c6837892071b0448153b38fae4df455253ab936626d427189b8a61f5624987539798ce0e7a44dc9dd11354dfe271951719354df60d48946a6b74664122d20f0e4a272a120c24104894d264b88b7707fa2dfa61dc12b05312dae61d8b6b1321045e0b181169b031b7c6b98299025e3602790cdf31e414d1e007801b1e0d40f61718da29e8350dc5064defa07a409c6f784431e8127bebac86d72fad1a8e4f786a317b94cae77c807ea653171cafd531785da0ac296fd08503cd3ebe3678faea59f077443c52cd827e54f2964d14b29ed46d68da8c1c977f5bcc9b68bbe864f0784b1691c3064d4aa616181eca523353c56351ff8dd2164c4474c39823a4d5c8ff4c33986a30cc2768c389c2f385c6d252838db2136a93dc709094a19da92bd03f248307bc746521f83de3a7a909c4a52651474e10a8d6086c70d8cbb24d61873e521c0f64c55959e2b8c1ff894e93d734d44f583ff1ac12d96a9d8b65023127e64fc8c5518b2139c6284fe3a67e40b27cec095012e3f8a0bdc48702f5173e2e797b48c970adcbbd44278292109a1b3c64b06cd30f63848c3c89a702742694f438dce3e72196c55d065924662bb891893f716dc2dc855693f33d0c623493193f227ec9a4893129e53d4e78390729cdb33b444c4e659cda10f47324f0786ca42d277cc18d032a3d4a75aceb51e0e111477c41f7812a4d848e981f69263101c49846c99c961b228ffc0f5090947ee6768294a3e3561c214842f1ae6081c07f4b89971229828e5c5630c92546a8dfd33f2065149e36785269c2f00ec70b51b58352262a8d8d7411c9546beb9e83a09ebb0e741d2805f23f93c0e8648653a07e194c86b4ef7807209fa759ceb31e06111477b4bb1808a3a0c5d88f5c86cf0d9c23e519f894a37628b9d19f243a083a8a8cd2907fe3412882c207053143be1b185cd07d505060a0809e935755fc4d550ad8ed20fb42e683769ecf42b47b38c2c9c63388c12e8e309edf3dbc22b843d1ec9022602e8088819744fca4380ca93d327a4b4f94aaa1b721fc3b449e9931e0fdc4cc49d993d20fdc4ec4f7b92c62d1c1ff8b3e9223103c4884f699ede42fc2228f689edf3dbc862843f21a5347e2748d1e93cf3dec877844521b527964f289e69eb3191c7ac510381f64c5a866d0c7219a10f485e50ff85a20be287bc16902c644da876c013295d43760c783f12dc142de14382d30dd142d606383f0a15b42b44cc840318ad42b62028401132d09061838240a1170d2c5df5077958e126c56550738056031cae9506f8b124dea834c1870b65419e29495a8a06f1c1491d431986321c4a815c0671e8d302e31d8c0aa0531fd48c450219ae65ca280bd0d721120e2c7534d3b89f234ec26c4d539af20ffc6a94d1b84c2292e11b82f8892329342488a509243248412149fb892e235a4f7cd1b161d279e4f389fb09ce27ba248c4911495401659e8cbf09d2330a7fbc6151771351e29c8d469feb5f641cf4f3f9e7e338a0b2c1650f993fc6a5d862e81970fb41f580cb2bf53fae7aa811d0ade03e414c4fe9a90e0a6241ac8351ec241c41c68e8c9f873a9c0f58fc29fc325d45da84071765260620184011301235e8f88ad507fe2bea2e9c5d30dd1031e06388d69fb751248828cc69f974c347dd4fb3a70e3eea7d7c6d10b253e1610d82c496d316f42dd8b689eff086c15e4f67931a101c615407d80fa09027b0c38f071239da0b5c4a1058905960b5816503393d560088f848ba742142e94f53813e157a741ce8303d63eba7a8c56f05313d3e2378be499ef1a348884b6196c2) (q (ReplayFast.packedGroup 6 0xdec1cd8d5905f60bc48c689691b32312217dcca107ae4a448164137a636378409b96a48473158c1099274828f084c04181b901020394071927f00ae00aca4385a524ea15642b183630c8a092c0a38d832bf24d0c09a931523be04741cd824b0ab2158c98a84870372038c10f81372cba242cb52933b0dd62b0444e831106560f5c811879b074e137c650879123e60b8c17d4147810257e49a181cb042e1c2c93a965d2b5223942ac8c910c6104de6488968826b086c11c821f026a155409b8aa911661bd444180830102038c072814706ce0bfc0e588752d5a20fc9c4829b0426576c5229275290e16f42ac85830b1e0d8c43c8bc90776483c55091990eee18e440a86cb0bb61a04342868310ed04de09a8239055e04dc50f813f85e25ab209bc239055e04d4041808101c6039414d9389107e087c2aa96ad10ea051c1b3813715de147c37e82ff249a1e6c3c98791027e00ac2b788790a4a18d4367864d15ee49d434387270b762b64985913f07320e9c2d988032c6d04fe10f81350aaa020c04080e301ca051c1b3924d0f361e443c98239055e0a6c9c4883f2d5a21d409b8aef0dfa04fc21c8af6827f1e2c28f82ff107e1a1c8bb8223027e33b41d3885517e904fe41f93890536067414a809d0c6a032c39385bb179104de3279153026621e4111819d109a04dc09f8af70fd6287a11cc0830102038c072813506ce21d4b56821f0aaa20fc9c4829b145608e451a864f22a604cc43c8223033a213409b813f146e280c3f5c687249a4c0c1664239842604d451e86390a3e087c2aa86f51456038c0a381cb10ea5ab441f829b2bb6288c93a855906c628c411c920f05ee4664501879324990eee80a888886cf0eec1b38a2887770eec1b3c2e12d59051e09a96ad05c20d9c0a383bb952e0abc543414786ce0a6c09a883f028e52dc10f855505fe0eec37a82af202222cc55086810c721fac5fa8b130c1a36823f5c2af0b7616f45e4883314890eee0a38135160a04d41dd8aa88873408cb3243bb843e04d42aa8083053620fcb56800b010221d401580e32cca2fd41dd924d05e2287a1ddd4b715de1e6c3c8851b20462bda1b3c135147a28ac10f81350aaa1bd414d883f028e52dc51a851f0c7208e651f96ad043e155410982e1144628a42de8cef0f2649341788a02828f04d417996ac826b21d409a4141843e5eaa09ac14705e204d414d81410cea051c30f82f323f2473c07280830102360c071837b0a22145c11c87ef079e5f5c99594ee84730a6c8fc82f30a220d2c0ce85171b76444c26f91cf194200ac2af864b172a582c53d82f30fd60a6cab0824b0cea181c10f8d5b2f9a228209ac141028e0a6c8fc80e50426020c0408d8301c60bc4b8b8135073a0f5ca43951d2cd62c2a09ac08302820a6c0a38dbb01c61fbc1f880e501020bc417991f9239e084c6c1813501fe015c6e4874703be087c11c966b2f9a432211cc29b2812052ea0b8fbe826b020c0a0829b028e38543d683d3074e36ec07187ef07e202046c182f12ac219d430f82f30426087c01582e107720eec217888d0a920d9c33b8faf0dd6072c1aa90eb2a660c543cd8791026a438421c8f80828f0a6c0a080e5010602040718ba100ae00ac0a3811d11be0a6c6dd82390cea15fc8e78ba12b020be40a58de6828f0a6c0a091cf1b762e84041808101ca038c02b95810426191433a8d83005634e41718ca08283039404180811b06038c24383990736128c0a3823909be0a6c5d08057005604743228213171e328417181412bce34e444a83f10a7a0a6c9508ddd9726305a69cc9690db6546a5c7c6b52d4908e61eb950e828f128c1cd8399090e039410980830102360c14d80e306f60bcc17082f11bba051c26f8517194214441e8802b0c960edc69c81df0fd62e3c2a4892d04725eeca3f4b8faac20a6c10f8faf1f5250f42da86071ab628e451d91f30df64bcc5c786c12a19356e6ad96230d024bcc552414784960a6c1eb906d2bb65d9446a9291028d576e11a91caabab199425546738e160ae433955d38fe60ca2ae3c4051d1956a68e78dbb2f1525de4bb87ac8e5333b4b29829680031ca400047a381ae1e8aacfc38b1b49565e108802691e730e447955898c8a5a92abfc2b700a555c639b9162a3cb038c8f250f39d4e42241c690f2aadb45d46b9469f8dd2468c965869e9fc7487c7f14d17a96e521c68b510da8764432996c2c52ad93026009834881bb4ecc06e47d78fae0c4a54acc09152946d660e8c0d236a306c9968c18aadf1be432b435f8e2e0d7aab6d6ad2abf597c254904e976f0d1c1a48559176d556e23a95c6aa8b15842ad92cb271d513689e88330ba2513420d4c3398660672a9ed3f50d6d54de4279310a55f4d8495793caaa6305f406a815c822b045402448538aba156442954a787d20d1a3f9d4a70fe5548675d8220a46704ec9195069843e02323f9c49f06c21fcc83483f0a94f0d84756c6d10dbe127ca53418b8f561ce49e6818b271a3ab412e8ee085971144165551d853641b40e88dae9ab33f4476a80951ab154666cc8ac0aa1f5e9c517550b862e009aa7fc2751d5140b6946902c9807300cb5652a1843e5e4c99d447d87be4a8423e54f7918a0f5aa79c875125953c643a802a97bb086c0134b93a3e6299a549ca1b15fe20a45494b1197ba2e4c58888299052) (ReplayFast.packedGroup 6 0xc8c2cd815702aa00bc8ab85ad105600d437787a101a644c43e985bd0bc2207c0c080eb009a1eea5cad0a10f5a00440099458971f15dc0e447dd84d21b6a281c5032b0d0cb62b3832c8bfb1f742fe4b3b89d248ca450c6e329d919263249576803b00744504b1b80aa5e42070c05501c11fae38287ea82ef01840bb4b0b8a564df2577c1a519292a1e02a973a94f7015489d411fa602047a49bc52b126d27a62c48f4293030c248f84921aa2247ea472c8591fd5232668595de8b5b15d42d6456dafaa2fd2196c56d065922860078f0691370dec4f4487783de41523b6c1410ed92156282968289c719fc27184b8909b4cfc7694815802e5ada401c549076e15aa3f5c68d2b091f466158c25178e0ff47ca47b78342068c4a347779ede435a1c2d035070a39a2389ceb50e263e2421f8efc8e2710f422b8eb08d0b10f471f4543aa1e5994ac7906c8a3f147caf9821f17b5147e10f84012805144e02a904c810f01141cd8086856728d45198a37147e280c1598a2a86df00cc01e8e3c86d7150c2e68769030e0fac1b5859121de144c28f967d0d0a0dbcaf4829b25ba0c5cacc436f8d0a17343b481870a3e59f42a183eb06d60dbc2c888a721de176c389475785760882389cf2f1f763f82365cab71292101c55c46858a861a14365838f1c8a00f41c78e8507b23a942bb838f1c5a16648e296b9226a10148aa46cb8d0a17341f5836b0a8643bc3b481870a3e59f42c895e925b91a1634290c88d3f0aeca9046859efa55542e683eb0a8642cc01e85911f7607143b087371e024c24341c0d71d3103760d4928b01b9159664084071905147e2a185cd0ed2061c1f5836b0b22229c877913f0aca3eec28f930c8acb144c14d85cd0ed2061c45390ef227e147c7108565145a28f451c92a7043a28aa2b2ca2d127a100c51c45138a8617343b48187032a0fac1b5858d0b22229c877913f0aca15842ac88990d06144c28f930d2191144e72585130d0a28b41c78e688d0b392c8278513907e08748d4851314711a0e0e986770c9b1c2c110464b8afa41c22edc7070fa1157e12e90888a87173445390ef011914a638687d08a3f151c8d482208a2726047f044f78d424aba230c8af13cd112610e802688730934812407d8a2e14441e7917112424a1403e407f894201fa0c4c1890b66599a01bcf49006e3b7221acc5307f2100c61f43bb831e061c0b84063883620cc031943686cf157ca2f4355a0821edc7eb412f825e0a421a5c6cf0dae1b7c34f433da726386219ac64b0ead04b627b839b035a4d4c2ac804326b2058c19e93e1095e129c096826d2f760cd2096c163035a010c96c8c39025a044c294950b2f750cf60b7923b0daa06b40218163066b44dc045432b9dae10f477042fb85f6308417b8b1a85f70bcc17882e9167508e601d833c844f226c216418b889230d20a3c1e917fd04de12c824d1e6210d479b413592d2488208bc0f7022d01565ee805481e30d2c217408380724e32040c37b267d015609a905b01061fbc04080f1026a402c76e80d1206a3f547d18095064a015401c8f971bf2089c8ed4083826a3b7409a837b01a2051c04a8fd4810304d407280e30102020c068837b037604dc3f7818a828f57f40a341378106020407180e5026a03c409b824b01a20dec11c82fb1faa3b74ae7905a85f7226c21681bb01a250ec76e8101007200ac04880a70e5e1c5c7d190352092118482742398106020407180e5026a06ec068837b0736062eafe910d020200ac04881479dba00e405387390f563694817413781a204d404181bb0102038c0728dcf020200ac048905b1f2e3b72078c13501ca038c040808301a24d0c109927f01e2092c09b8147292104de07882f101ca038c9a18083026e5c5c13a413781e20bcc1099275026e5bca078c0e5042649d42c785630ac2521c93f8137010257e49a181b901c6020c11c91fb21ba03c431586ab0d622d42078c0e5042649fc93a85590ac2020c04080e32686158c11c96a30256521cafc81b90b1e47ec86e9153026a0bec0c580f107360cac1eb918d2a3103c610d80e501c64c7407886cd228e53fa195c0e5042649fc93a80830102038c9a18563047204d41bd839b0655062e17d80e5042649fc93a858f0106020407193430ac608e40dc91fb2bf2521c1f8821b026e04d410f837b0e2642140c58d3f079e0cae91297b71191062e072821324fe49d42c780830102038c9a1856304725d6404885590ac25a8c09591532bf2521c1f88135043e0dec195839b07ae57f40c58fb7228e054c6698e171da90cae072821324fe49d42c780830102038c9a1856304725d640489153026e04d4195965f20a50cae06885431dba3e5c82842fb81ca084c93f92750b1e020c04080e32686158c11c9759012215642b096a30256454cafc948707e204dc09a80d106f60bdc3599147206e062c1cd82fb1db241448298f9685f75edc2a1418b843e03441eb95fd1b323edc690818b066908e60dc8101028e144c1ad4147837204041469367005504de10d8083042649d42ac81b901020394071927f00ae00ac048823906c61914a4381471b0657e49a181cb026a087c068813705f64c541f482f1204632841aa935c85f74d0c04080e52bf2084c93f864524ea04dc04185590372038c02b802b290e169411c8363028e360c09a821f01a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae7ce9631038a1d8439b80ab014e043403888bb27050dd67c48f75087a3e020aece931f121a1472140898a0a15fc17987050d6e5a0476c91f7068a0cfca6f928f044207ec0ae808920c9057638285052a7a1adcb40868f23ee1424a6f928f25865ab40c2829522ea05747b49415179e3044389415da07e3b740ae941320a90db61798ed90a0a1c142bf86b70d1e508c8fb891d068a0cfc2ae8559251e21d428494df0a7e15141e996810456060c0c2818706ea3e6c1b688e7044645d412390ed13ea1c4c7b48221058a07eca0a8bcf1823586cb8149f598fa336c4fa8c7286eb12ac9fa8221041e214c775436d86ea0fc46e4836d020e41ca1bac4d1003200841ba8d45090926364c68c2518224fec6164eeba886296a4f3c46113ce3e2421e8f709db31424179808e9ccb3f5482d91b31db92f3e7328e66973b2f3c5ce8f4517593b5e9e5970293274edc4c989952866257a760c2830c0132965e28bcf173a32944bd4eb58ee62dda758d663207d327664e8fac9c7f38fc76e4e99a8b640ba739c1e91f8138fe0f48ec08697537c3164007800e0d2a70ec00729a1386e00397169c33001c87b4977800e25da709c0072ab53846003902a9c17001c8f24dfb800e56a26fcc0072899331e0038cc69beb001c9024d2b800e34aa234c00708d1379e0038ff09bc7001c77f4dd7800e51c26e9c007216d3746003974696cb001c5b24dcf800e47fa193c007064d373600390669b97001c8144165800e05922e9c0070ba5351e0038d469b93001c7a74d7b800e35ea464c007119135360038d4c9923001c6484be5800e2f921bfc00706fd2d460038b509b87001caef435b800e0d6a3fac0070fe936f600397ae8203001c0804167800e059a2d1c0070b451a5600386948b43001c2d04db9800e5e2a359c0070d6536d600395569b5b001ca6a4da5800e55ea6cec0072925366e00394669b33001cae14d97800e481a033c00700cd363e00391aa9123001c44848e3800e238a6c2c007234535160038d449b07001c8c64ce7800e339a6adc00723053566003916e99d7001c6754d51800e453a292c0070a4934ce003914299bf001c8a04ccd800e44e207fc00701fd2176003885c98f7001c89b468b800e1a2a61bc00722311ba600386e8833b001c0ce4aeb8412591a2bccf2f0af22baa619c4072b5d0e161c2903e97d7001c6194b95972a504463d4b9598f6100ca234b61a3be272e003952322d9246e12682591e75109e01092cb0c5e109c1e648e184b63e2245fc0071aa20084708486da90e57ecb83481f8b1e4b3a3ddc0072736033c8c647b791c230da3d1c31f05891dfe664951504550a7652e829d14e91b9e20283f713951b8e99d93631e691b760a9808f0daa22fc3168f888dab054c56089ff14b917b63dd891a8b63004c11d975889ef001cbd244bda0ee2ab21d4c00721063e049ce91ef089e17dcb6d90ea867b5f8c86d4309889a113c7c443078d424f2a088c1111a661014666411187fe0442182cc7d07f2324a0aecb61168104461fc8cde81df13ac33f813b03461e6c3ca87510f222094962815d24c212f48ee80ef022108be17e830317d508b601c8577255d066602a95a0832f4acc1cf4191926a280c0c4c10d1449001e36a86e7275a08b4003834d0ab20664373819125a60f3c3b4811326b208bc37186d52dfa011419e8197060e0c1418481890a0a12ac242904b05f10cf611780070dce1b54371833d2dfa4eb219ec191045e08b400383090a0e13f41a483470e92004c2ae842f2712372a184c22d09ed064619e8191045e50ec11686d506121b8c1828e130b6219dcbdd83a90d4658445d08dce8b6308b41d484f799ea3cca19ece13067a001c11694950daa1b7435b822f28761a8c1d4c6d507510cf6003822d2a9215c411794952f760c24182815305e247446cb8dcd1bae374c6dc803909ed08be19e822f000e08b49ac8d8e867b01b49d7422f9c3a4e141178d590bda363c0198e19067a07149c2822d000e0d243ae880d0ec21cdc00385b10d42384c1e78d9d1bf64ddc6fa4767aa9215748f0422fae0a08ba2f6cdb503d6363a117c007008a4e9a116c6e70daa4eb4b828055276908ae3db8f4083ab0f3c5ca40079b3a1e8c6c78de3000e0c1401d81d51b5a4ee40138dc32876373c126877f0eb21d843ae91310e6e203470c9399279a36f471a886d26c10756003803b1b0a36d470c833d293638746cd8dc304a603b43b393cd18024d2c92d8759103e384c377877b279e08bca1d8dcf239a09e441e81d5045a08ac2de85ed19dd1e8e6ce80071b6a1e8c6fd4d59860a009a436c1a122b21f4c9af886d279613cc37792170e9e4cda69fc26d252934e62cd85ac9a1706e440985c72396211a417cedd00aa5984068882f207e40bc01d8fd5012a4e3497087392cde5c543d592f5277a3d2422c8e1b20ba11bc9d24ca18dfa54aa64ad4872f39320602e8dd100aa47f2629c70724e530e67af81591dd530d62fc8d3c8a4f149caa14c219c060f4a5ffc1591d412f6e5568075129522be28883d290572b8c5678a9f27a22b82230c461115e115c21f90de903f001c2278e0a8f0b0dec773472d8aea08e2191c0550109055eaf08f6a80ef035c017872d0e7201dc002916282ab46643c2912a81d716f410240d3856e00a2026c6b9293100d604a85751ce6) (q (ReplayFast.packedGroup 6 0x87c61c85f904d206ec17282472292004c010801b1816065c10986b50d6212a4aa2864f297a27ca605c6b50d621aac8a68881181656441e991228317595c5a7818b13fe3e02612d18b24a10f2e31184ae820309a4080866b05de0b12080c5f904d20b9412391e90bf209a4172824718e6040417b82ef036e306435a8c25004245248ba8da30d6206eca878c89094a127c63e95451c9646c41e58ff499131ad4b8090051fc531f61bd84a5129617c4347884d01ae37ba639c6b1030e17e413482e5048e03f461c94a10d5631cc36f89e7052d31ce35886b5030e151461c86ab229a5b1c4f94c3984d230b61729362984b306435a83d6884f09a435a86b10bf2091c8a484268c5f17e4134862e983309a435a85f9037615fc17282470486452400980210c5e448c60583d2982342148c44c0b8d621aac8a6888115ad109e01083cd15ae156c2134bff8bf206eca2294510afe21fa5fec4871e452fae147858f03ca006c6734bcfa23e5aba5cec87510252e0689180132749008e0fd802310e522ce00894c6806b22cc01a4b77916636825abc8b32a192d264598cee93eb22cc973475591661d520c0c8b30301212645988488e4f22cc39349f38d621aac37449e7841a2d424ecd05904aa40224d3c4870cea33d24ccd3f51b71264e4c98cf3168a13cc66e499396922ff4671498f85065cb24b8c3952531247e4488548921f13f40a281af02e1226e3da9374801305643fb825d00111d9e1ca876690f713145f5409f824e027a429cba100a65ab238fcdaf11f231d226bc2ed044110865ab8aca86eb086c1ba841b85e2543a1bac42106ea015410f829b08361554b9384d7296e1c7cb1b84ad261a4faa38fc05509565a6a26bc37500aa106cb93821f0aaa371c02283d70a0e58dc2578cf527d5106e1ba829b00aa10843229775008a135c1eb82f1083652dc25388532cd5106e02a979505361914bba804501c6059c099841b094e0eba26bc7092a0d0dd61ba821b08430bc426b437584361c7c109948705360bc4b87842100a606540cc972306e9108614d871f05e25c3c322842128420b8c0d6887b06b636c40bb91a724ae156498a84df0a0e121c65d91f3028121ee0d6856302ee039a210c2e305e25c3c322871f0426521c14d973b032a030c14a925722ea2354a8a83712f290dd62108cbb2f2a0a6c0e883750a19214e65d83752f291d0e04a80971fc910860d684a711124c44210814517d51c7e178829b26825c3a1bac49506ea3222247c48f15b91a4e10f8aa7043e0a8c540468fa67e398a342d68122d10dce80f83710e860d221b8d01f0e9258e20a1c37306e235440a191c28b0b0b6ca979428826f161409b824d200e3ce21b9c06706e5122e6458c7909163232309c5c5119d17ae45c972a88c3084c5244375855229821b6c0550bd50b0601584230e8d042e6cb8da4811303ac8cd8ca080e30bcc038808910ea1414382810b245a44b40088013058230f49d28d8b000e243c2d085450306046c1e6888119210d3661c90a4858301c4085866b1b150aae2bb92590389042e03880890cbe21d428287050a7e151400381850c5e33ac085929909560f4c00784852dde513a085c50500e21c14044853f0a8a06140c185090cbe046c94794df04560b9443a869d093e001c162862f0bf2121c303829523a2042c5358c0b278a305c17d8c0d183250d48af8c1a821718bc2fc808f2f6d01c617980708157279c2308f731f1101c6282870500e214fc24f80ab19ee1ada055c5090156023c03885051ed24b0c0c1811b01121c1429f935302ba127c916928f29be08ac17287130556035c4c9407185ca01c47cd85050a1202ac0478089069a44b400987eb06da05743898705251e508c6ac8f6901ae510c4c940718a0a1424055808f011244b400987eb06da0d340ae8713005a4a3c34e82c114b65b5c0e08a070ec21d744068375276e042c43d807101421c7a1bacf891f163b5c7bb843d1f050db638294771a890b060558089225a004c1a68509251e537c11585050e0a15140c182ab123a508c6a242ab811e1c4c0ae811b1ed2035c9db8f890c2609544b689a70f1e27ca055c2f30a0a537c38286b706da18041ba80ab245a0aac1608a610b27164c7c482532049164e12a891e86eb1424047436d8a0a1c14044928f10ea4e3ca1191f70d6e537cb4080ab0a7e0e541b6859281572ac4044928f10ea1414a6f870506f602ac89680130d6e508c9c7868f1ab25a04961818526420db60ed8220859b08f434941619c8e2ffc717412982720b32062c37b02222762055ca610a0a1c1435b86010a12023ca2140898a0a1c142ae857f0d6e1a3c76c82f30112090c09485050afe0bcc2ae87050d6e1a3c044824306da3b6419f85710a0a0bcc38294df251e4a5434e953d23a250540628edb007202aa062cfd31fb2115c79240ab8b364ac4a07925b00ea02340b040898afe0bcc1b68ed9068a0cfc0448ee70536141438286b72d02508c2ae855b0ae2156428494df251e08840fd80ab10a605dc06283f10a7e05ac03140c5a886226c0628e5300ea262c4af8999131e068c9e140c596ee2dc45c0877312e102ae94794df0a0a1c1435b9681044207ec87e9423123a142434e820f106648340c380c5079a03a44c08685173a1c4c0ae8375015622ee0ac8a028d0b53acb0c912911fd) (ReplayFast.packedGroup 6 0x26647258b7529b25afa63cc487198a32fca9c87010e16332c9118c7899b70d2400983470aba0f0c38486710c8a2254b438cc729ae2972663c24b0482510a661d7071fb533061e1867487d31fbc1f44cbd8af615dc86c4cb5a09e113c7a44c839906100c65a4ca1862a492c2394c9d89e613ac684429d853a2a6a646d5ef213d322eb32906d0c8a484a644c709285931f62508d8698e712849924c718f225672391c723209d1c863e98721238913ee21c84fa98c351543e6874696971c24a1e4769818e00ac5a587689873023c17b8d14985b15642b186412629309601e80391d6d3066b838512981715fc2fc8b9c97ff171c2e185c52ea655425fcd1231bd60f0c00884a52aa24f9a4ecc43913b12f6eafd85e4976f069c3dc4b71a65e2d2e04e819c9693128c16249d38c8a222a4e5d30d095a413a373c9cb085d182665e86e71a020fe44e945578c12155a3dcc6f30f72449259ed4872c5a0fc20cbc3a3073e065c891862d0bee01c4b124a218f6e3f6c10f8dbe938b144c4e24921aca624824ebc0450645275602e8322857f087415f4271876609c24ddc1650645243613488fb8bf202ec31843238646022a470c8e115f6100c4ab48e1880a10044aa48d780522e82464c08f1e92225e2318ab090e712bc67a904e8e4f023ca1a8f488cfb40fcb8a902e82270decb3781132e0118de31694e71f11182631b867d0c121bb439394648fa3568406947bf9b12235a37cc94f15c62a7c9fd8ace82c7058c0b4819c89b72f6c51744738df21bcc6bc4437adae28921e4c0f904c64c1a062c65113aa3ef43068d0507fa349203fc83700120dec1e1834906e20d1c3bb80130ab615748ef842f08e6031403f96810b8a5bac66f407fa89201fc3f583c92e2218344ea84051a4d0f264ea84051a51031600991df08e610bc008837b0f6e0f2403f87eb09b603144e3860d086d136e009842f2d022b4caa684db0a7621ea26dc4db2535161e7338e2502b2284220cc5872d590f8e98893fc85a71ba41698d58836306c487384571ee90dde0d890e908ae3dda004c39506ee00243a490e486ef0e542378bb6801310641ca87d10e9231841ec83470ab20d24007837708de431423a947d00225a1c77787bf21560d641f180091a8e21ca004ceef1ed2002485f48738d6635ea3dfd1c50f7e1d8c3fb8f7480133d9400490c48fa30e541a4800f068e15641bb846f2d0e20dc3a484191df63dd474a90e701ae09747cb80951fe51f3e133946c8873096c21c46959f42415c3ad8e66803f007c5654437a2a2275a219c433217e10dc86945db8e0e17942e193f12d02461c9f983a507465df4891857f244e37ac007801120ea1a542ed85f9117a36449f3818d030a05c4754437386e6407c1b88349068e428426280130aba33e23bec7cf22b11d7e4f9862a8e3b125c670410b8c02552c08546a98cc627cc30e862310e5193e0c58bf888c7118c507400581ae15dca30883b0ec20014ab845f1a02228fa2c3d589174112d635486af0dd1122e2768ac0824713cc560401f8df2194410f894b034e0c34386966527821e5c418801f142214240d791bd159a538c560848729ea2b0a00fc215148e087c4a580b5034e1944186966527821e4c8cc879b145e0bf438685e527e2461c2da8abf0e4a5b140e58a752b4e048c0998181158604e4560801f15160b8452e447196e237cc5bf4465885a52dc8b84463821a296a1bece991d620df464e412b885628845f2801b025657ec14c41d98b0e076221fd21d00d20b02106c5630bea08340f3411b89b2046c4b4888e82cb016402d8164859f1fe43ff878b0e7a4cc4167443581a21d0c05341899406062451944278ce24fd4322972c883f421c1c68ea487ab0dec67a43cb862e098447d435b877e392a1a9c87520e50b7e126877c832721d408294fd0b82064a123cb4923ad090e3af85530e3908be01995d8844f3a443508e8e832723246e18d45257611c40c941b1887a10fc7c4418b84b22382080cfcf255503f621a87d0817730642fc826905ca091c07e801b0202090c05d818b0dbe57e414b950b0749062e2fc826905ca091c0108101048645d48a586b522920bbc35886ab03764534663954524560f542f88329209d02ee08085f904d2528435a86b10d5606ec0d882f70c4630e48a685b5102621fc439818b044e046c8a595c905ca0bbc6d18247084e004c896817b045e29241ea8cfb091632fc5a58d0906a6341c68680bb07ee068c848908d2126118c23286fd0969089e0829175044e52e4217418b8d6a1aac0d8826905ee0b7c04781010d6255643118c39229a17e40dd887f05ca0bbc8a4842707a61edc0c542df8362188c35886ab187245342fc81bb10e6204c48641b184d230b413483cb036227cc143810105de124cb56904e83630f2c0d88c1905ee04042fc826929421ad435886ab085a046c17285f9048e008400d90ed17fe37d41c383d518e226ec6608b3d1846330c20f8cbe83630f2c35885f904d21aac0d882e50dbe091c00d80fd18220a5c18b95a68363040435886b52ab209a42fc80c1265a06c416f835a87970404134914b05ca45d2080c6b50d62040491d8c0b095e17e408086b10d6a48ec60583cb037630e435584a70c9e27cc439887f0266087c134866b005254dc44b9085020a30942174c0b8202015435886b52476))) (q (ReplayFast.packedGroup 6 0x2ab400a8ac9003e2b3437787c32aea2b2c3ce8709094a19bc98f8635158a19fc42444d584a22ab400f8acd0c1a0ea68cf8aca818b031400a8ac90b7a0c0c1288aad0e222b0400f8acd0dde467c8d496f724922b2c2438ac3158a183431c867f16ed0c06a3a885c84a300545648301145e084c52385bd0366094454d8ac106f6007c56684d5157e030cb199475004e4b4c64a882f06ea5994836837d14225bd46bf967d0c8a41bc58d84f31a8e0ea226ac3f7224248fc4108a110f3a0dd49dd430184a22a6c1bd80151592007c56686ef129610140d38301145e136c11096652a1e41b446d874105521c243228abf0ba21ba433d96970f361e6439f881b01b6177400a8ac905e20b845088a8b2366273a180c251129600545648a9b06022afc0d3837b003e2b343778a2f09b60884210c42125a90f0e0e5820e84a3086c176894b1422068412842e785d23262128c0151592007c56686ef042228bcb548a46803f0bcc00f82ef2cca0b14128401f85de0bcca87801f04a30bdc122ca11011e32fa00fc2f3003e2ab41778027048a0bdc33583c31422023c36a8f571efa0e34722424585de0bcca87801515922a6c37e82f705ca284454582452846137c36a90e2848b0bbc54d950f057a2974380914d0d1a2b148308ac0818b0844523401f803e142417380c5151508de11b9676803f091400f80c4848b0b9454540c585ee2b1c50881a50272005456486fb158213bc1798a5d0daa470445891932efe1e54923821b1535007e00f87eb158a2844a8a96cb094a5c345608a11049627fc3c796cd011e3e2453a82510ce6418454d401f8d6a5aaa00ac21d018a0a6c00f8015158e2a6c560871f048a488c56642458a86031654d8015158e1bfc10f894b21f61e6c40082452a522afc2e28523002a2b1c54d8245018a37ca122c01518ea121c00a8ac7153643ec3cd88011b6e007c54d8015158e1bfc10f894b034e221c08d80c50a6a0ff43098abe8237190c82287070d1222e431188130dd103162458acc803f046c10f894b002a2b1c5568a9b00ca0a6c49c923c802b087c4a58a9b034e00545658a2f2cca4f043cd873f003e2ab446880c4803f005400f41138c1a1ee200ac4f5155a135438696eb0bca09142e1801502250916b4080270a0620d4122901e8a071c342f29681078647547cd82452c7513d644384a50bd64fc40e980270bb5135614d801520da191493d811a890719ec352445ba93a49c2210c1cb1065046e10a8aad043e023480f883509b6521c0f6811b15961c1c33590172d02179412291871a92512c7438e7108822b02122c70709425bac6a8411ba03e0d44517821f12961bdc7468ac707f20316b758abe80cb28bc08d80c50e1a01942f292732c8e3ac208dc06524ad03160328a2f24ae28bc210821f002a011441b811a810b08541df407fa3663f42032c421043e00541998085106e4fc4b40807f09061b442e185c50b8e3ee47258c11108e003ca8d91230f5a157410f85b50b8a171c29681cb048a1dd43ec8bff108e3ef46819681090e12a46bb9311081e0194062845b09be49bc94840658b8e1b44b408c1100ca006c9f8821f2846140c17584c5036e279a241c07f010a20dc243821f002a179429186eb0e1e4cccb3284831f72340c64780c51c961f5c9e281cb042a1e4c363935b0a59120e04285e50e1e0054b328523084201fc25793f1106e21d44f091b723220cec0c78187032a07542418f4902e228bc94888770b0d120e02380fb0ed101fe0428837043e01fc3868ad30bca170c24183491752003c25ed1891c95120e00a821d003d0fa60238e1a803f007c54d4085a7e2108400a80850e1a46a42d99665030a413c2418328810b28bc10f8015010a0fa425e850c884328bc10f8c6709ea392a1f4c015043a5994827801507d20e5c633821f270e392c1b08fb887d3087c1d18085808a288402283e92ec63ee44f0808487d313d402280152efe046e9f888750e960c8c35d805b00ba4e1c14b8421209d005600a87b702361294b55927b0e1230f4b3e919f0cea473c6dd8e151266529c28a8875111a25dc0c1912309ba003c1de8da68237304c3db801504960dec08d8dbb1c2a24cca5392a3072e0fa4068821b05e2482c28b92910fa241b434a43e99b765d8c4e8850d119e36ba08dc7b70736002460980150236392c01f83e90afe448c30f800f002641d426a95a10426077c46587dd00a513564e8930b10bd0fa63db8009023600fc1cd8e4b182622549fa92a307d227449a3930b0c9a36e21f4c89518260024b8388d48237304c00a88c30236225495197632e0e2eea08dc57f0c3e41d4bb1979b177500563db8c1307d200241cd84a3094a135409388d52e0e55a4a1086df0da222542bf91231702004400a8dbd1102145c08d44d598261edc1f484a52efe1edc1f484a509460e6c60993f10e0e21c4951968115e636548918b8117f200443e084d516a6487c7dc43e98f6e19d42bf83e90cea1edc1d18999145e1434725806907be37ec3848dae997f1b547a44c138f6e304c1cd8c79808a528a609d257145d26666f5974d17011ede660883719820f0c44a8cdb2d0e002424383470e920d242ae800f002631e44cc87010e161c1c3db8cbf2676304a3dbccc30f6d32feb2b82f10a2e35d490f96be93334fd444a84872dba45348ef8cc72136) (q (ReplayFast.packedGroup 6 0x38d47794365a03e0decb2c96612e0e17242e68aeb01c659bc1d7821b06f22254496837d2a1e5c1c2e685c9112a24b427a86d108ca2e849a2923b2b4a0d921bcd66f0fa220fa1b2c4df112a005c303892d09ea1b6c17183791406068c1b247ddacde0ebc1bd84ab2cca0f441eb9777107d1f4610d901f0f8259bc3e8837b28ea2bacb83821324ea158498096648fa30ebc1bd96d08f830dec25783ae8a7f13e429f47b7a74a327a3d7c043064638648b540f1833a03fc07847a78aee43e23c7c213068e0d2441b8559001e46246f44781978258ccae0477591a646fa3b4c341065a56323aad65f209d1cfe0b1916a8e3f07bc71646f781f24c1a2c9c6811cdd0cf619e9764849f164c12d824e8c2f223433b456d8fea30422b4d5051491132e15787c306261b1c3d343218642009a1e0d271293a498a0ccc21f1476137c37d840107f60f042658a2d043606642b4848701c228c22b4d5610a6620143ce856d0ad22c322b6c5f305e63e14b5683130e4d15a65e2850fa4362e6a265d4090436348a1e0c4df0a220f045168a3107622be21e0c6fb04365584a0485330ffa20143ef879d09960ec41e044cb97963a2458643c184360ea4ab485d906a22c6c36f86d9024e568426e842d0532492c5c34379843628aa1b2ca3f146e1ee4515423f872a0cfcbe08548837720c43aa419f907e0b0c82740ad80aa0e8c0cc821b042602b40cf892505324c843679197263a06b4b2f8fbb2bda01541d18213033e24940cc9321232e061c10d80ad15ea0e9419f833d06f1067e0cc8055043602b457a819f058a0e941a0833f074606ec119837906ca4daa056c19900aa0e9419f819f056e191414c80ad11f65efa056c1990c8a0a6402a83a50682067c15b88e511ee37dc19f83a30cd21c0426583c1047e02b4061833c89971b44366914b1bda4b5cac343c1833223dc02a83a5068221f454386d11ea61c040cf8645056e239487e8df704360a6c10f80d105f20b1ca3d94090d4628e45d28f99219102b6111829b1bb6041411d821b043e034417c815311da0f047dd80ad1d66555473043c1a1fa5024b1495332bd251ec9dd89370f26185c3c591771aad0de602a821b03320e941a0819f058a0de498e81b30d9e5d2c3d94379833e502c0cc805504362bd40cf83a50426049c1a0833f05360e8c10f8379124a0a64819965f003634cc7dd811923be02b4055834f2ca50de610d959b033d0a4690583a2833f01541d283a3043e482c725819f06f256840148291052e28f40dd86cf29824c742bf833f17763c0a1bcc0550746482c0cf8e4b0426074410d8055074a5684b19802905220a5cb1381bb2982413c19f9664833f015410981d10746482c10d83a50ac2156c2b385690782067c0078013008e0d041bc95a123be58cca1084cb00520a445fe83bd209e143cb56856d04d202aa1e0c5610781067e2b4856100aa0e8c9058e4b0426074410d821f01a20dec4e9888b0ade1b3c148931d2c4e413cb5696370aaa092c119802b06ca465c0cf8a3107f622b491746f185f239347ea82c723b51b5646b96ac886710cc86646a5aca63d4234fc207290d1a5601091028ce72254951466f9e0628f232fc6ff0de10cc645083308c9b245c04743538b8a0d4a323c6cf17d5184e37a9180826304c448045038dae140a1b1c55906c50cb6323832c88e71bf4239422f808208ba2d8c0210b6117a62bf865e803b006c00e45db90ea200a2c3c7cd16c9150e15794828a6b1ebc5df433186622d42296ce7320b5140e3678e1289eb0a6c60144d5834254c2245c7012a790d8e2b18362886f5ab441f823105210b4e17382b108b23a62120c241051e0b4a20dce190f990ea61d880ca85cf5c4c82e42b19e9207a478e424f9f124094127859284bf2fdc7b5949b20e105960b2906a83374a5cadd412380e25652073c2ed2c55031621b8a5a803f284464e8d1f1a2100560628ac7003e039c6a7812315362b3450891f3002a2b24943894b2486066c2438401155a03846d740e784be048c54d80c5158e005456492812486252c0cd81ad0186039a12fc01f159a03142458ac684a331ec19140e7818a2b1c00a8ac90802039c02a8aac8247086c00f8acd018a2b1c00a894b1592084452392fb158103161288aad04be031466482e6818b007c56680c514222a6c9388795104a048c12f829b04a22ab400a8ac90dde322ca87860705621a92091c01f159a03140918a1084bf097c5604329814617a212fc01f159a031450884f304be0ea454d8251155a0ca4a8a894b094a005456486ef05c22a2c34090e31cde114482793fb056e1a7c55f425f803e2b340628a1107522a6c938879b0ea21e5c3c08251155a0ca4a8a96cb14ba0be456086d525fa185412f8ac5044652221d4c32904a233245564329818a284400f86dd05d20314508801f15821b745668acb0c1a13cc54d8e6f05631a041708a8a818b2b0426a80c515360944556801515920ea420d82b10b7616f455f8a470fe6084c8cf832912965a4c565441b89aa007c1d480c515360944556919f083613d417882c520b9106e5658251155a00544a58b592ba65a4a1d4c0c508350ac600f8015159213540628a9b145e094455682b109ea252c0d387c3075113d6a8a82c88563031454d8251155a13d40d3894b2a2a0ac482144f5818a2a6c17e8a2f04a2) (ReplayFast.packedGroup 6 0x10f477b401f806611ec3b0872b00f6425c84982792121001e83880f305120474003807104ce092c1ca839b008e0bc417082f3023203a400f826b219e045c65e81c30eba203465e8fed060e435208bce9121323bd47f7832500a200cc771401f808e046407a953b0f9a55cc1ca81b9003e065c19f892103ce144429d8855022e30da0f3c4f921165f5c2b093f506ce12a20cbc1b90f5a145c28a85590a7614944f78117840e079a00fc3d3219e5c8400f4071800e0e5403880470dee224c04793071eaa4e6c912816901ea333408b84a9107214242a286cf2eb247444699042822f4c4424286cf0dae081c96f40718dee001c2528047244a224c0dc93f518c25adc27d89f9219d001e0dc80470afe09cc486800700e2199c0479307022e3d549d1816905ee03d4bac820d0c6101c6139857f0372001c91383950736011c541807111e50476838828901e60474864406980ba01a41d1411d832e19442438047023a09cc5b1862d25664d5c3de8f592cbd047608e8653032d09fe1339132832f065c08ec04704da121c0dc8dff023a09fc666869f090e1a54a0441979902065c51e427f82de514a0cbc4870372065ca4a83a3239e09cc4499227008e023c4628c39260e31847aa83d3199a0f941e64197890e19d2079c28920e203cc0cb8fb484d70f3c00a41ff8cea19ba0ebc267008e36a20cbd0d5032e435c2bd81091fda3bcc2cd80392cda1d643b0875d22621cdc406935f0fa621440ff915901060aac9b0912703421d3c90b419784e6224c2bf8047090e023c4628c3910b23d54a298527281103ce838828901e63ed40cb949521ad065e8648395032e011c86b903f212a15fc1398f7904d6430416f901a832f432486b812daa160c5c1368047292a4dcc3358971032d03ce838828901e609b41e481d71c0a023c449812d2186434480e843d04aa2982096c893025a430213cc43d264d04b68678607087a1a8413c863304fe00cc0968e2884f31a8421e803904fe095480d41d7879209b4449860721964c1491290bd0c0e431c21986a104fe00e477840f3a0e203cc0e3c2670ded03ce8388289038e406c81f88931f6a3bcc860827901e5071e8388289038e00e477941c7a0364324125903f0af6071c3ac877b0eca3ed413c8f0f03ae43043b390948bbf1f3c27d4289a0e20a243004379857a568414c428986f2542c1bc826d252a0de4af4828906f257a44ea826d11260c5c0e58047022e0b148608dff02de058c17b90cf015e05dc2ac858b2546388470e922912d20f4c32690d7074e10f42308ae30ef2358c6c985de93ab0de4af4826d040e27541448b0d82c6023a4eacd3f06f30de492b4601a0e2180402289d5161a1804acb8eb08c03495c58690711ed657a410481fb1fda435459190d52bd2435c2bf8b1b0496094c80d82830c5e18046ce4b2384ba2c6e8d98ef2961b41c45868af72a163ac2586d5e91ed6495c588836f06ae3fb4779948716461d843ae8737101a2c340768b1a9647457486a4b1b812a3a349b79094961b40747e38ecd17164e342ea8b0c96230c5c1309264961b03447104af9a546302c9f94af7808a275257ac04306451966b9c879710621962566c555159758dc2009760959342748964ac5a4be4492561c259049a3cf2560c71f1db92afe65d8fa728120aa478f4a9b94c25e0c5194a8b80861f3419140ab9ab602aa0c8c08f03212a1e0b48d8290ef21dc55e4a75803200441914a4784e61eba510cdd9011d24ae511892b12792846bad85788de31bc4a7249ff9c4638ec1f78e4693cf55bc9e393c08d5f1abc31649e1a8be12a24e8c18f030e4c8c26c49c5816e16ec8c7926c875f0ebc64940dd816e0ff406e499980724ce24bbce6b222e3e924bac3d70029252e1bd906892735ab44e5493784da0b1218fc53b063d24ce8b381c89203141400a48fba4a6005246bc487284d233e253904e9187140445048b9811e57347a448ad893e11e2450c36107624b8a35cc6b90d86178204fc0bd013d222e11095fb0a4517f613789f305f117be6e985fc84c7098c6a644b38782567425985ee88c7118c6178f8889c32c9459084e1164518ce3198ef4910f0c24706487d8cda0c6243bca9910522a2242fc37b0956124cab1419191a606447c447f58fea3d32124c283049121767cd816b879605aa18fc31f036d212602f8df4906f5c9420096728c6f1a7431b4813811e4edc7a4480385c6345a3f5c70d094a352c2f282b72e65089e1138e8a8fbb2ac45198075129d1f465d5897507fe2ed23e0c1df00c22cf230bc70b0c2d099613293c8870339741c090128f0b0b847544719941a1c64501463d831e061c6c745cd97062dbc5b68b7b16fa18f45bc45c996e63fdc5d644d3843a28ea232d66d21a90ebe5e282af1a690df631f860486cb0f0457b4301a3e62c4212fc785203d085e1bd901f011a0596068901f06f62f741b282170f82087c4e2801507a20f5c0b280e5075e119401f8eb12cc251d41808aeb0172361412f4165875e407c1bd809d09a61324a288d8502ca097a1bccc811d61085e1bd901f17ba0d94a3a8379042e1c2400a83d128f202e456b911b06f9085e80f8bdd0fba1f441be821724fd0de6517901f07ae13e41d7853906f62f741b283d12cde5984a3a816501724c04a28856704360de456b8d8529ae2e82232c64b1fda)))) (q (q (ReplayFast.packedGroup 6 0x484289854f1bee11e498e82130d9e59841c4867d08f607441df854709f25bcc6e295008a8f2fbc7d1447b8002144c6fb8389209e0154249438984360154bb0883f109e0592090c57d17ba01541099211192a04841c48df72cca20ba1c4c00100aa087c5e0882f07122ab2090c0552cc215f4090814d920e15e2090c0552cb2084c90880c30afa2f74090814d03a2188423d8dbb114e0ecc4968ba10cfa151a0a6c00f0426325402a9211018615f45ee90ad076216b49bd814d0a9e37dcb79414d8afa2f744178bdd0c6601540a680652cd5053602a937b0b1a2f746f08001043e28ec96e865317662e5c0a691f28ca710045d78cbb04d2427a319c00100aa087c98689cb10b615342aa45ad80aa484407282172e0e1b446dd85b32ec2272a090ca750426325402a921101ca0c8c02f821719ca5c1c09086d11b7616cc4e5457d80aa4d622bcd35907a10e2674c83892cd5151e02a914b1e3220ba1a4c0e5008a0c8c02a96610dbe1b442a285b3069212ac27c8ac9291905360a68f3e891f258c2038b46806b02542ba80351c2d065e0d3819685bf0b7c178803d043e087417b8a711c1e18b48f496ad042a413cb2f8b8903a2227c1274471ad5a2e848e7914c85bf41a4178803d043e21d4243839b07324fc410e82f7042a47a43a582df0b8a21c41f891b7216a5ab40c781870086238c26f862d06765de48b887c1049e11c416996e485bf087c834874b042a2e7c8f482f7043a4fc412f839907360bc401e8875002a22ac1eb83d11c1e156c2b385c11a2a0edc83a8d1d05be5ab4bbc890b28d2093c5b5439798b2310c1fe899a81171c0c48e40658af228442478f2e807b1c342f285c1043e1d2cb75803d2602005201ec21d0e1a087c43a8065257e41a419f839b072e151cb7693f10bca49ec0c283cf0b822bac7568899107e413c8f58adf1e9200dc29685d51f9e3004125825d1d460b9a008c633007a023402e808b0022038cafc821324160fc48c48c190ac24c0201ec08d043600f425594b708f720fc417403d8c66086c01e857d159a11ea2bec47909f2561c73e8bf5105d1536af18acb209d00f62be8e99211240bc7ab8fab201e00f4076854c8afb09d41278a25049e0b4c9e64307860e381a12fc5d521aa3fb42cd857d04be3a3414492aa89f713ecab1425f9de600e42be82150baa0ccc32992572bd24354a43825f0b59194e199857d0baa3bcc86a87e5267e166cada45ad8b5a166c7f6464ba51a41c22bec94b0baa3bcc01c857d05123fb448a90d48afb15f419c87a5101a3fb48ac90d48c6700040464601808626ea2dfc3fb11da49a400344638c5a118a2d5c681221116460e582008af713e41e9427d8ba209f2294cf550f75149ebb0904e8a4b270c4de85bf130d1456aa78e9e89f7529474641c1a7b2070401c8ee489eb0e643748475109111ee25789a7209d11de5e68bc507fa25ea232c8e10d951166597957d12c1110e4f68ce307f234da21ec9e31abd10ce7fc83ea885f245c61143e5963230141e08c0686df258c4d489c9078227021b3c1c906af15ec3d34335a6161f02184c3571ed5060609c8180860f11642208f6485bf1acc0b38510838b071473d8e3908a239d213cceaf0612363212ac3a707a1094680b845902ad07161848d4080a3011412840018002192c838805100da03440e295dd2416407c12a41c580023bcc32580d11c6a3fb2000c0510002034413c8333000e3bcc036836f051207143b0873727be42bc0ea83cf0e92430213cc333000e014403691a705123bcc7b588bb219d095677991a51fd9014686a801500a241c414480d104aa0f3c7799047215d09560288289000e034477990cf26a23daa028ce8d066600040288ee704363ac4325920b042e095475e928c84ab034476a91a51fa10146746833300023b9cb2c8051002a095402f808b00864b04443858107a20f5c16f82792ebd0b7e3c684a709560ecc5a54279a416086ca5b84771742382c1708f9284ab0ccc10b933e82433c644e9976080a33a34199801529ee0394071833307ae0f447b58d2b2582110c860400180aa0dec068821304f20954199828900023db471e8577222e20ec78b8051290e3d6a000c25506660a2402a827906de03440008e8f1c5259b43b0873727be04847408e8b079e28ba000c37b01a200040e242ab879e07541a7800f002248e40ef95fb1a8e0f8a0e2c1c508ca4e4212ad07106f6095499f427980aa09e483882132e8257a404042798666001a135c57521a9095602a82890666084cba095e8844f52dc1308d72841b18344fe416b841a5b640d981272b4220d4708816b1b990836013963283ff06740b190ff0531079e5d086df2a36162c27a41e5811e3d240e1d54115c1065ead185dc80f7145c03d412d84963a9471692b51d0904769ed902f0b562b0208ccaff2b5e2aaa08bcc691a6235745e640f3acbe0d6c493407ba52258c2038c87b085d00ce6048b60803f127c2944007a0e20a240798007292a00cc00f81fe806755242ac801f008e05dc03895b90f9a023ca9d803280e3011c0b482f11b0500ce19a81e4803f09b40479549260e15640bb8ccc800f41c414480f3000e320400f83a30b2209b40bb946f1619007e096826d1c0a0f244498c8121ae007c31982552032407435089191f8d007e1ca837b003e3a1c1138e8b1c52) (q (ReplayFast.packedGroup 6 0x8c402880d2829b014c0618049002241b4a1091bb067e21d419e861f0cea22541ca970681a75e6cb8386271129014e02480112b42084c23a814d06ea01240698baf0052232c02981cb0446114a069c0490546232c029822301a50a8e151835b0001034e1ba800108a610dc0e583fb01a61a4a23ac04906910c06351830088a710dc5498001043e491c3c9919907f6483c527443794262b6c4148a8c86b711fc34942318426576a090c1512cca0124b1b82f10462048401f95f084630044109804900020f5c8d8819882430bc441f833f06820482070c0e105e65ab400895a110a61064311890c81c30bdc0a8823105e61c9c0708701086e46b41ad443785ee00440478f4903120384380804903ca121c6f984df07a6122c33085a12e86392c2c58c9086b7023c7a4821f1172000402481e507f6413ca04803f06b6297c509810d159d0d6e06186750c3a188c19e40e18092557c17b821f117201240f28437090e03841ad443785ee0044109808f043e22e402481e52b42413c6f984df07ae0f4c19f839505ca345c21b8d552dde17a4a11443780020fec10f8a5f086e1ac46f34437a3ee55e4127435b80020fecb17965484630bdc179824482a3087c0248ab9000200440a894212a6905460a88213043e012455c8231139612bc024800100220d6c2a64231802208c49058c1484630544024823105fd001600880d12bfa169c0028fd5234a3e7a17fc065119d08c611881510022084cad0804901a2190c24288c904960bcc516899305fe11d47268347ae6e3f5217fc0490022077c0f0800f243e156489694dc8463054400895a104620bcc464423180a6088c16888cb1191054600895a12ec23c64bca80531196088c17882f305a1018600080112966421a024c23104260bfc0d98011024e482c21b821b2c6601840a88385009215046cc84ab10062322118c06104260bfc0d98011024e482c21b821b2c6605441c28049206e5c8c0bb85610ab256846cc96a305e218bc1338f4920aa08c456081591682115c82e423197722c242798bac82a3000410f97610aaa0fdc08ecbc91461018602482ff00225c8c0bb85610ab256840d98213024e3664b5180bd2c66482ca65842d13a20f341e9801480930bfc008972302ee06cc10981271b32482c0249741074600542c781b9036600441a088550b621eca024c2ff00225c8c0bb85590436482c21b80492d5a3c6c1c2806102a20044068834711921e240a9811c80c3141c464404985fe0044b9181770ac21564ad081b30426049c6cc96a30b1e02f4030821b241610dc118887904ce012422983bf0926217c293445390aa1e3a21bc2ff0366004438482132e465684093806102ee3664b2e85590ac22434b5140ffaf2a2322002c00100221a3c002884c80e31c8c229890b01fe01c217fc58d0afa086c17f8437090354546bf827d02a24a3ca3c8917056510de2be858d05fe086c0088a3d107e568400a928f086e121c5158a3f144e183432c4437a51e413c23c931d2d362b7c27c86cf145628fc51b8a031222120217fca2f043e28ec17f8645147a1bd4367923b09be52dc31a821b00224a3c109950709f258ccad08a3f16d20acc51e860d086e2d5c51445a780220344a2089768b1b28cc2bec0111c950bfe00895a1052d060617f81808af309bc3178ea88aaf2b0c7a545478afe4db49df89e08a8b0984760408d80220232289d1f31735143ea3181de89eb0aa49c543818702403a25ac40f2fc911ee1d892830bb111d67128ebf0eb63b7a1d7c39526150e2600080112c3253ac1f78bb08693087cbe6800084fb087c51d800100223c641fb8401146258cc5d741518002004410f8780829b050400041218022000410f85552c6e0fecad0829b29f21c64090926b2f362f2428783ae8243000410f96650aaa58dc1fd829b241602b439483952fc60f5c5e4819881cb18bc014956a81c711d49f4405f995a594202ac5a70aad0146008920b2681004610f805502422f7402880e301ca059402f8323008605340088014829b1c2469640e580aa2f7402881212422038c417976119123c62071c05104262f7409080010a2632540a688950cea306497a815100020154072921101c65e541788051155a0f5c0cc8bb281c701545ee8051000204840a688951832484433a93f509ea1c04072851301c609f42008ac71976444c7c783d684fb2f7402880010242053444a8c190cea4bd41098513192a087c51d81519d320b9ca4d82b0829b039402a9211025f000410f8acc81cb01445ee882e80a301549088bdd01ca048400087ef00a20634097851318321b7c44a827d2b7e12bc41f904e825f053409783cf01ca014402a87ef008a0c8c53a847929c215141a486cf2e0e0542168c877141d0546022912d0956156ca4684cf079904be0a680e500a201545ee804506465004b308a7524220484000821f27ae0f4c289850709f22a2c0a882d1025e09d41278ba111723d2444b83f714bd053602a92d2824300541c48055242204845ee814d24165b4c02a81210af20534b24857d07ae29d433086671b0a12d42d08ceb098e02e434d82e3237612849bd82e112d10536090857d00aa4844b30814d0af20e24b2c8a750426038c5ee82172ec23c64bca86610cce4c44aed86270b42129cbb2930087132f742be882e824315f45ee800100aa) (ReplayFast.packedGroup 6 0x5402880e90112004487e80d1021e203c39b816b10221d8c00890fd171d043e00890fd02ca1cdc3b08b8f0e6219e439a8745002243f40688f87021e058499a834c82cb004487e80d102ca05ae7848f8700064e340ac8ffc82cb004487e80d10aee5c0c9c693cb1e0a1a847854089800a0a6c50a846101122a7a083c011169a58cc10f9021020e015602a8ab8820f0044b9180af21fa001414d821f214e2e3c3b0875d0e6e20340838a1508c22a7c0448ae2820f00443bb90a700020344b818107271a57aa0afc3f71461041eb8188511d3d02f600a81072a2a07f4002801104c20b0c0af853905c25c8c05e80bf2b422d34b19826d09f20db47a6903300220e7c1e7833f10ea1a920afc0112b422d3498e86cf0da60a62083c15f00220154b198b4d020e001400881b32cfa0b1416182612042249442f410780225c8c05f8127169a58cc0af800100aa0fdc0d980050a7238149e7801509f2041c6cc82831e9a510c1708a5e820f057c02a8011000a58cc09393cf002a05940b590a711820f3c27c8e0521fa14e45a6829b043e217425595d51bc6041c13082f9058e0acc0d1c01101a251ca083c0110366001409395a128860de4abf810709020e243d9416b8366001469796d91c22140c81d4165800a00440b5816482bf00540089723017e049cad08b4d2c6606cc002821f09f238140af951503fa0b0c51d803f00a259ec0d1948f00220e941d180ad079e14720d1c539093e378a0afc4f900222d34b1982310366001410f8ab902be0b14161826105c2408442f83cb124a21546e5415f800a087c55c80111c0a43f457184f92e4602fc5a6963309be0a6c06887091bee35fc3358f471bc6429c10b87772c7215cc1e78ca7088a068c187879b0ea2057c90c915b23b63c9a118c21f143907f6162800480ab07f402a8abc844f37fc002417f922e141cb9d89370775015600a817f000a0a6c02a8d7f28f2245c13e95c52aea1e6c3c88a0f156a2ac491a8ab280ab00440bf80152c66084c5f89723000a086c14d82c3058a0bc46ff82e104c208c4113892502ee215402a88631e1243d47c38159165d01562d48015000a05fc008821b058a0b0c1708261042608c449282272e4605dc42a83d3074e160c24381cb05e237fc87e824b015e58cc5f8852b053600040688b8f0eb21d843e48409054623bc6428be906060152151c5a905fa4eec3cd87930f8e46641f08205064a01545f94231800a005410d817f058a092c06884ab092611e4946907f079e409a0fec17f251e00520bfc001043e0fd455b821b15320044a10817f141d07361d384e282ff001414d817f04260734a6681fd090e001410d82bd124a3cba0fec0050536086c00894212ac205fc7c281cd299a121c34e83d9155a07f41d88231186a0f420fec69d000a0a6c87d879b0f221d4410d80d1156a33441e0941d03fa12ca118d1d50bb107360e68abd05ca2a220e6ca5b000a0a6c87d879b0ea223c4558417f8022084ca108005049609b417082f321fa08c432882b704fa2af45078005053643ec3ca88250f261e2c8cc87970f0e1bec06894cd09e20a8c5f38b9118ba16f40e6917902fe08040be86c1257a476c35342a3800a0a6c06895d121c620a43408593253a4594228934f0e664e3213ec21b153108c6002801105e60984109821b2842049c14d8f8d04624a2454c800505362af46f984df08f62d0a118c487124a4c320a8c00500220f2c2568fca825f000410f80e18f0629a2028ca7b06da00aa024c001043e0144b0b40299472280c51a8a270df62e6490140058022086c00280490002087c014920b1c96014a028c51f000100a6014801104360e14002402981c2004410995a1043600141bd8049025e054401480510462225478992988463000410f970707e9038610d800506f60124070812f02a2014410b415186f609f40008baf08021a4a070c21b000a000400896fe80f3000410f80539476100451c400582a2038402980112b42049c109800500f20124000821f048a5084669407980920004b568ba111aa214c36a85f30c8a014406980cb10da5c1c00c86d10db25ea46de40058022084cad0805301c2054402482a3000a5ab45d088530daa014454d85a5157e5d040088cbb024e000410f833f0dee501403c8375223a28ec26f83fb0a2501e665d8001043e0be416380790462062cbcc4231802243f4068871f1f0e476c79540799536000410f94352b9a0624154921b163d0016008821300a60384024821f01a20014ab082f9011e1c9c45c9575058e43f47a487930ad206248cc85bd0de2072c100801101a22b048ed905a800b05440298011000a0cfc1a08213024e56840a981ad1a665cec1718079241646246cc85610ac65a8c6d89101046101e600880d1068e000c39887370cf21d84725807886b71854415407980220344b368e6b00f23e921a3c01101a2389476f95cb1d7d0016008821302a25d0400294e510990cf624382cd8e4e37cc0f242a380a603840a880d30186004410981272b4201248dd808f067e43f417c82a32d5a2e8442988f7047a0cf2151c0d305f2023c061801101a23d240c4803f0de20d8c19e82cd0f81014e029824b01a2416c1a38edc846340e482d800101a23b7481a803725250536a0b9054824321d419e40d380225082029c0e102a20484029814d10ae))) (q (ReplayFast.packedGroup 6 0x1540249563290e3eec03c4049800200441c78e451d4e0b2c72e402b8066000410f802b00aa014c024802b0022084cad0800500ca0984006957f00a200cc04c8bdf00f502660288033043e001443e809f0a22026204fc033094e0044093809f017a55a42ec846f0db2137205ec033209a000204fc0330002087c1d883f481330014032857700220b8410995a104c20034abf826d21fa014419380e92c621a847e140498056015400882130066000410f90a7290e5864029402b80a200cc10f8005002221f4243806505c2084cad08261001a55fc13690fd062e0004251839500560124b0c8f091f0e077cb9687c103c20c9c00d86910ab212c48ef8099055643d41bb815916be2b8a04cc24b02ca10d42a587370ec20722024c033000a0a6c35190f5021e2f0a015c00d000a0044032821300a200cc024802b0ab20cfca1f812e8093003425180050022568403282612afe0c5c0288033043e21f4170821305360c9ca0b851102c100ae0198011000a0194ad08261001a55fc1ca821300a200acb16804901865694097404980220014ad0806504c20034abf8213005658b412580d10092012ea75973711fd01260198348805700cc0028317090e003445183950cca014410f887d2e0e373c00684a3000a0044ad0806504c255fc18b837b00a200cc10f84870426558414d80010396077c0f0800f0096006c2ac856323be00ac5718461113a358c187879b0f2620048cc8117241e14cc69b84f116a900ae002801104da0344015815d069e04b2015c24b0aee0344b01400d802200cc02480bd052200cc008800500ca012408380bd062e0b0c14581b900a2087c18c826d21fa0984000839507c612a4109815103aa145c288809f2ad20db425884c3084600ac2e9804b0b2a059475b8ee91dda3b1c76783db013203b400641658e8610d43979135075a42e412580d11f2d05460288033043e001418c804900ca0c5c161828b020e02f41ca83e30952084c0a88015043e22841e983b7099a174a0a8c00500ca0c5c1618049020e00cc05e837b05c2084c254839507c6103c24381cb00a2087c18c94171e9a006c05f8d450dce493c2da83d9074e0544002801104da43f401983172ac20a6c00080d11e0a05941878df30f2610248cc87cb234208020b2ca9f0066001418b956100a22a94002829b043e22dc29987f923321f8c102817d097632cc38e8cb082a301440198005053629146f983e4817b001418b82c3095e02f2083d20b011102f605e920b13b902f602a8011261a52c2024c0050022019418b82c304c20144ad080330002087c1e582990dbe02f402a8151261a12b40248a3b178220d445385d9079e20dc87540bd80220014032831704c200cc05e8219074502f6002806507960c5c1618033017a0e540568a2f00223eca05ec0050022019418b8261006608641d240658022001402881272b420c5c94a82f9058a23dc11b8213017a02242c094872b7a019443f8d9b01c70e9441a805480cb0144002831705f20b1c03282130112521c0b280330002087c5dd810707ad02f60028051062e0be4163929500ca089c05e8b1102ca038c03c8395015a28ba0b2c01103465862071c011000a4a5418b805105f20b1411380bd04762c440328127046e0b1cad088f701c65e6c0b28055214e068c03cc055006601e20b2c03300220cfc097c07b145d038e16380510066001414d8011025e038c1d18b492e5e505c0b0d6310565038e00880e2825f0044ad09565058e01440198517079e027c015836d01c7015402481a3214d02f6002831700a20be401994890a2201440088005062e0be4a4481271d520b14bb580330db24a54ad086450532482cb8380bd16924444a218160817b000410f9443178d019600880051bfe43f2028c0112b4200cc002821301c60bcc94a805100ca023c87e40518c8a02ec7f4805080cb04bc032801101c6001417992950c8a568447b87010066000410f94232d6e4bb4346808f017a0e5434491112e0e0584a218b11078e0cfc5a7900282c3000410f80d1186231241e9871309a202440d88f9721e902f617980050022038c94a8645011e0194a1195a10066000410f80bd0532510c9059707178d02f6002806528460044071870105ca0bcc6ac8013162200cc097869d0002087c8968571017a5e840749618817b0014032942301c61c0417282f31ab2004c097912d0ae245d4588808f0d3a03443899703256202f2097c97500cb0044002869d1c0a43f400a80651622043cb0c857701d1043e0198001020f066451c40e98022034447f92b129d5019600882f30d6a038c00292950c8a381403295a1053200541e780cb0066510c09740bd802258640c48f8680cb0044071800505e64a5432286b305ca084c09395a10066087c044948721520a641e891752751014600280110cd624941d1805500ca558a019c011169a58cc028928f0a9e1c1410f80bd0012038ca8a8d7f00aa00cc1b840bd817a0222071c00505e63e1205ec0112e4602fcb198051206e153ca5a80e30b121aca044c011042e0e7c02a40518436014202ac21f00a901460d98011169a02f4a70923b0d9e56840028f8d2b4e5c8c0e58f8504c2092ca0580bf015e11e411384870536087c08388ad00a22b8c5768a1d154e2c0caa98b0080a300147c29487039606e4125940b06f6) (q (ReplayFast.packedGroup 6 0x5992043c04314ee009c1d188712dd64e8412f965f18ce01de7dd8f010d06038a021c5c514ee5bac9f88523008621c400e83d904be17541bd83fb072a021c8c891b7261612a419d818703aa00541d883b30682561c1a9834f267a505c11f87c122a60b1412590fd0ca63c1406b80770f96102a329c5d51d42350c72b43fb94ee5bac9f885c50a4621c4254833b06c252ac8db802705be377c4ba40fb98ce0a5a021c0430ca6461c387870d0d9e21c42e2801d15ea474c07d83a318ce392c32c40fb872a0fec07d833a8cb321c49d09627033e413c14982672d59010e3298043008e474a329d1870e1e21c449b463d87a22dc4b7846338b760fdcb4a45478412087a247c8750a8d0006000848e872f00041cb4459800211621b7c00106dd119600084648a4b0004292462f800252b221ec0010879189e00086c8888700042214477800211da294c0010a511886000893081bb000406e461790ea5f3a304c0011c3d17fe000892a818b000406245eb800218f22ecc8750c2d174e43a87ea863f000418f45bf800238822d8c0010fa116b600088128b4f000444545a590ea1da2078c87501e108fe43a823e8b4721d46304593800233c208dc875023509c643a82708b1b0004470458980021be22c3c00118a9160643a86a88afb0004652443f90ea10fa07ec00101f915ce000898c8adf21d42f544d78002135a160c8750581153e0008b588a9b00043ee454b800222fa115c001045515260008b948a8321d440a452790ea5a8228fc0010c11021e00080868a3b00043ab4513800246d2284c8751ea1140e00087d689b700045cf44d190ea5322266c001137d131e00093b2898700049d544bb80022c2a259c00115dd12b60009348895700045b544a7800233fa242c0010b0d120643a8ef888ff21d4736447b90ea5f5a23cc8750e8d11d600089ea88d300047ae4461800226aa229c0011ecd114600089e4886f0004432443590ea34ea204c0011fb50fee43a90b487cb00047bd43e38002335a063c875018d0f8600087be87b7000468c43c7800225fa185c00106150f1643a8d6a8777000471b43ad800238021c4c00112f10de600084da86ef00045ec437580020f121b9c001104d0dc600091e886db21d4b98436390ea33b21adc00124cd0d3e43a88de869b00046da434990ea40321a3c0012a590c9e00093b6864b21d483a431980024e7a00bc875002d0b2e43a888e85570004b4742a390ea2232148c87511010a2e000958284fb21d435d423b90ea21fa11bc00113b508c600092fe844f00044e3422190ea15ba067c001019d087e0008220836f00040db421b8002253a109c00112ad08160008860840300044c841fd8002266a0dcc001131506ce0008996835b00044a041a3800225f20ccc00112b905fe000897282d700044ce4165800226920b0c0011289057643a854882a300044c24143800225320a0c001135904be000895a825b00044d441278002252208bc00112c9043e000897a820f00044d740eb80023c52074c001136d038e000893c81a700044cf40d1800224fa061c00112bd03060008954817f00044a840bd8002250a056c00112b102960008982813f00044d1409980022802044c00112c101ee000896a80f3000449d4065800225b2030c00113410156000894680a700044d8404b800226d2024c00112cd00fe000896e806700044dc402b800227c2008c001132900360008952800b26cc000c00d000a0044000802b120a05fa015c001005600cc0068509035a004438495151afe5384924805502860dcc2ff83708067003498b8004800300cc008800d0002087ca1083f48067001401f8f85002a00340089421035a29ec002803311560f442d1804a8067005400680112e7603040579421035a29ec002829b0092121c336805305720bdc01981cb00c20f4c56b806500f24eec3c9919901d6118452695270b7e2fea03cc00d00220004a10814080cb003400080112842087c5718141000a0a6c10f80652a4e2bea032c21f1605018600a800d0682001402481ad14f60044b9d80bf0946568402988f70cda030401982492bf211a40b780112b4200348d385ff259900ce00a8341002200340198053067e00fcb9d942100a230948808349001a054c00880d129d658643a1857701d23f0c052800d00225084002829b043e0d6a029c005007e3dfa028c64511c9012600a8005007e4a54008800d2e7603041d19487015900fe178800c80670044006973b01825084002821f05ee19ac334804b067e09bc27b402b81a60032014c933246100360088005062e0034137805105f200a409382371a7900a6006805100964f54002400d80a20044ad08033000a0a6c10f806504c20c5c006957f005602241a880490096014c251803f147600a45e9403f8056012c002801100ca098400680510066087c43e81070b02022401f807b07a20f5c2d1851129ba131c1be891e80a700ac008810700ca092c068805500c201e4a758f97012a56d2025c01101c501260008011090e3d841d2805480570044ad0800500ca0984006957f04960344015804925a2014c025961880a700440298049001a568401994090be60d22029c0112b4200140328261001a55fc015804925a200cc18b805105363eec5e1810f0d4643aa024c00500ca0044006802b0426194413690fd04c2) (ReplayFast.packedGroup 6 0x2ce2051c0170e02522a050d4bf03d900a6363939480472b8c6198ae08023247400a400185ee5584243869d05ca008c0008b2f01122cb4201801116725abc58387ff10361cf43fe87b100ea177406d83930d7215d401d92af059d004601182f700022cbc044840311520b9459695610022121c00b87010d3a085458b80b5160e01d406f873b0e7a46643c587ff0a6e14c435e84df04061c9435b848b03e6072c0e7868d004e2cd4b0c91770aee08a48b0400180460bdc24380172b5e47cc26f94230a4601ec000402385ee286a008c2f300460bdc00b870100222c94050802909be1adc3468c5109d2311a050c453230e03f2014c2f30022121c17780170e0200a4628891d2d7900a6179801116fe0b9460782ef183a06cc01182f7164a121c0709561002e1a1c050927700521ab405188d10e7a1e64433848a814730740d98c3f0146307c46d86fd032e273c39095d081471c048c340a1836601d43f487ed0e7a1e743cf924d17c6085462b402985e60b940088c0f24ee0e9c01182ef183a06cc24380e10e0200a461f877304be315a014cdf90cbd0046243802305e60bbc07082f72ac20b9400b869d02220044b5b84df23e60eec606853102721fec8c9802902b50046ab0867b0d1a0044272813b292e47cc46c81b90776303403a853128360b3c3fc87fb0ffe0284051878b0fc6464c39e8129097e056c06f917d01da167c1d580b325b5044617d917b01850046008917b1835038617b80170e025b0458e8c2b09be139435b868d1851017e03a821280470bcc17780228053070cad7943480470b9417b81b7011e121c02f811109be1ab4a4b802301c208546ca950b14ba1ab461280170e021a7448e856d2c3223fc2bb802881c3087c2e880e08223196417b808f0946005c38086b719ee5a0421d821f075e038202fc2f7011e128c24380170e02044448e811b09be017c27086b72b5e33dc62381c318a250cc626411b9bba2e4c2894111890e5af2011c487002e5adc6cd84df08320b3200bc2ef0d56122430e8623073a005c35a87bc802f048408d84890e021aac09b8891002e008cba688c7043d008e38086ab026e224400b811b0222122435a86630b420f4c66980231ed504de05d81210236044424481370c4a0e8c1fa84fb02f6160432f417b9e6a296a090c4890c3a188c330837513e5046e1488c910522122409b861d0c46189438086ab1b3a4534ba6811b074a0bfc41a8df08237367408d821f019a0484891800f1b7220ca08dc47105fd008e24480230c4a0bdc6f28327286a5504203811a826f04dc648862505ee1ad405d813726aa19ac33082ef15d60f5c149829d048904de09b950b1b7504de09b86ab1b3904de29186230c3a008c35a974d0c4a4c541518645185a479c8e780bb05ee0804047808d06f608ec587817b026e0d6c9cc907e8477479c02285eb0b9608ea1adcfbf1d32111cb35423b85de087a100c2a3298a4e94b4880132cc212541de912327b907962cb8004822318949f740238d561c040118625126a453454a8625126a1aac011870105ee044437486431b3a4534100872703ca43ec53c879715ba1e1caa382e5151d044635580231b0a24043de4023953e086c49a82f706b608ac311861d04762e740118a4915c60054916811111d10d6e311861d047624d40118b9d15c6292417b9561280e23a454f4201926a189460b82f716420804355861d0c461c040d58c4709122b8c1ad9281249a005426f84e50f32311440d84950cda1ba224ac64316560a8a244c61d0c462e7429141ab8246005208dc2f70dfe06ac38095af090e1254244831524861e64277881b142e283c321811b0dd22874336c5b5122502666a980988bdf0e3ca5242638bde098a333c1a71531197e12f821e8ab7199c35742718ab609c2323c6df0c8d176e12586e285970b2c2ed4305860a041a138c56704e1090e2bb915d0486496a32cc4ab00160d6a067c215019d194e0978075147d10de2fb898080f710dc200807a8bff101c5e787c48beb17fc51c404b880a100402545978822014a2b2c31b02d206da26dc209048112464c488c883b7076c10f44559d760fd220ec40723da5aba205cedd1c823c0203dc40300f50fee2b2812c866b445419a40a981522a7a1e3c39926150e766c283758046087a026c04d23b90d4e04783270c6d0d3e2fa869702b90d1e2e083488647320c074408781aa23e42ea837b010e2e9c31687750a5a38fc173803b089a32ac7ea40d584be002c10e904f03aa03541cd8e4a83ab1a8c0c3c3c7023f3c8451c40d5843a085447c800b04be17541bd81ed1516047c06a902e823f197c65b8afc81ab57f47a484c71a42035419c84550f560b343b1824b2fd103565e9834706ea292471f8e990a5a035420e8cab170901c607588f90016319c1cf839d15d62a2c53a84870bca1c3c0db821524ea49fc26d85610ac65bcc988811f00e2343a075c2df23a5021e2ea90311f9a3a6448a8ed280873eec7808683078d002e43885c5003a010cb758a772742021c07589d70746319cb2f8871209e067cb3296ad00160d041a940eb842a021c2e285e50dd6010c9d08a772dd6148c438801d0baa474c1ce82df0646319c0168187221e56c40758c872c4e124474c8e3f0a5a02d4655841d0b2e080c8cc87930a0649c438c4187add61714291904f2376))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc11192f68037171c2e085c30db221c400a8183031a063c31e801b05ee3654172854101460af474b8dcb28d61b9200dc8710b820054007801b05f2053c70188ae8037063c0c68015028a059c610400f8e1a461c0074013853657d2007c015001e021412f92bf02460874115801300361c6422c811701fe019408a803e81ff0fe45ae80ff16b5045e08b83f916a9006e0098015257e0874115808d0e1a17942da8ad3001e021412f81230baa006c5fa854d060a110c5248e69293e0b0c162879304964664136826121fa408442f90a70796350c2c8401b80360fe413e82f5153a28c415780ff8c1a5a4a00dc37704fa0bd408a80548027005495f8a0f043a003c00a92bf045602140918ab12ec22a6455e8abb2a4a18342798902801f00543868013001e00649f885e50b824c0494c8af300360aec15c401b802a004c00c870d0bca1704980801b03a61284007912d0aba477c07f857b27e24a64579829b257e048c159801504be023438681d30942004c00c85e50b824c0495f87cd0036003c896855d23be2b4c07f83d30a76170c1248dd105fe3a5415c824b13fe4a6430c8fc285ff005438685e50b86170456981d300260064980801b0942003c896855d23be03fc1e9853b049237442bd93f125322bcc14d8571257e1f34612808d04be048c2ea82b329d6586417f80d722b642ec30c8e8285ff02341a3825e857300540e9801300321c342f285c12602006c250800f225a15748ef80ff25325a046a892bf0f9a023412f812305723e2417f93ed0a9a18543298abc85ff023417f42b9811a005495f88970eee1864b1c424983a6005400980190e1a17942e0930100361284007912d0aba477c07f83d30a764fc494c8af3257e1f342e196811aa22b4c046818d031e01ac0e58847049250fc15c870d053617942da8ad32886023400a825f257e031452c89ff064e507c2b442ff818a27fa07fc0152d021c341e78fb108da4a6a009c1d30e1a2b4c5ed801305fe03fc335834881ff005495f821d01fd0d2600a92bf011e225c046825f02463e242e483478baa53acb0c88ff0aee221472242ff80261c345698bdb011a17541258d4b04da309451682fbac3207e66a188fe83cf09b4612824b0baa350c0fc900080271c345698bdb27e2074c7a3808d214e085c009929915e61ddc0f381f98496194400a85d504da30946008d430aa616649a69703079e3f920f3c70d002a074c7a38ad317b6004c10e93f1042e4a64579829b011a429c2bb968109424afc09185d5057a0be41639513119a10b4a78843501220acc0fc88fe802700540468217214e1c342f293f103a612843288013005a011c1a28b9d03ce2bcc3bb821d002a1c342f28b9d0bce17049f896810baa0bec1258d43269a0984302917f2e050bee00a92bf02460af452580150a4e18140c2842b09f24a6a0f3c70d0bca17042e18ad30cd653cc2fc821d03ce0e120e9c08d010a1c340e982ff001e0bea17fc1d3011a20d494c93f285f75a046d6956285eb2b6c1fc812e83a7074c5164085810a28b4243808505ea02348d4825f0e1a0e3c1c185e5106a2be473f85c30b82090c1a442f5945a28f424c8a32810b121c04691a905f6124c042914b07be5822042c48705ea0bec00a8493010a46a4bb096ed09f24afc0919587139a5ac416188c9228a09d2042c01523525bb404683d105fe35b4b5882c301090bfe8a583df25510bee17a848703a7005438685b3030602348d492bf02461754b4093f10bca4fcc0e985c30b8253cc510889705f21e1457c8b112c32309447f8d391ead0bd600a84872dda13e404691a904be1c341c7838305ea5a0456985e51cfe22446a8948f068d0bd62438493002a5bb427c808d23521c3456985e5291e211cb04409d827231ba04dc09b013a0d32167d619236623fa151c21d05e208540db8dd0853b163c93a4293858a1c1cbc282c4852332d402240b38166037a13ecad907f202b2129c07501590916ab6914a84875ac4b5d423b8e0e0adcb9640c7818e0bd20f6c395222a07b2118c00b023904062ea810106a904761bb963707fa0472114d63708060dda107cceb0d89046e00b811a81e3041430194fd29e22e746e080f083e74ba484741158c1a564a072c39f022a0da4a78405b82d214a2022d02f003b39a482d81f3207e011400e4059881608a481c40458ca203943f7904f008a023457b89d714ea0dc402d80590476090c8d4821f2616172c11883cd0a7e1b441074243acbe178c310423b807a4fc411d40e581ca40e200ed05b1cd2039481c801d27e2074c01e904f04771fbc0228a7504fa597a00ec045003a2bdc4eb8a7506e208c41f083cf209e5a6c11d87cd147a11d47a4844b1f7d08c66699551241a46a410f401d8fde4c2c10f91a9209e02344eb8a750462016c00e83b30b4a36ecb2f423b8cea5e7c6d5423198f208c2072c57715ee275c1b88edd00b601641f780392702092c39f8f490fee094c82e900b0afe0392114c5771331073e350825d039d080612e8f4883e70e6c04641cf88ae090a0dcc267011d05ee5758240826f0bb4174808e82534a4428b921e809b1bb402686c70d865b2432b404d8dda178440c8817106220940264121849a0e02042c08503d9046ebc796b68223009c1d240ed9246530c3638d6e81c3022459b840307fa101c5978b310016) (q (ReplayFast.packedGroup 6 0x28f4007941914122e3415284970d7d00fe00a800106825a049f884d908f206340c7806b0262004c1ca87548043000400a83412d02003c12f800b004200fc02d811d2ae6168c0a6405b804200fc00781b7000200541a093f1001e002c161953b090a56e41f482070a1100fe00080150682003c0058c53036e1212010c01500020cfc00780210ce60c9468d80150002008433993f1004e1c1c9b28487001e06dc19f832505360f4c822968104be002c1be86e10662510c01f81d48043000412f800b023a0084254800100b6008412f800b07464874b2f807680b70ccc036802700890086010800100b60e6c3f789dc80b70084099800127e2016c1d180fb0042000402d83a300020da409991f5229600541e9833f06825a04007800b036e03c46b98925013610fc196898080b7008400a8001067e0d049f8800f072a06dc052805b04325f04a8182cb1aed016e0008015068200841ca800f036e0294162931107a65a04005809b00b60f34689856102060a8a052d311026600541e9968127e20a5c44492ef00b7133c6cb82c080430004007825f00160084161801d1e9200e424381d51582487c82e80d708ae086a01cc0010746413c88a881c80430ccc03682c30089003e10a803900b6005401082df257e087400780f3033d003e00a92bf000200e4254845f001e0e54199802104be002c10e811d008a0bdc063805b02a60dec76e905d01ae000c3978717014a57fc0f0858306ba40d2052c015257e000412f800b08ee28f430680a4818f00e417b82c88073016c00a80012d02008416f800f067e0ccc95f825f001617543838c532546352c3398a71002e5cb42e18deb090e392c25684d32f7a011476e80d70072129a02dc021002a0004007833f00b6314c9518673064a302c8e5405b802a0004b408021257e097c005805b043a085408e80ab83a21d5202dc021002a0004007833f06824afc1ca84a9296e4c444448501078a4bbc21181dd29e1008610e800f004209bc016c001004e5a04a4280c707450086072801500025a0417882930b8e009c007834102a6002c2ea802100b602acb0c94eb005a23fa055c01500025a0417882932a3e171c2da82bd01564afc263829b04be002c0e5828328860e5c2558a59061e1e6c40094d30366507c5f140e5802a0004b4082f105261b442e382bd257e097c00584ad01ca0a0c5ed939b28850396000800b002a4afc12f847705e20b149fc96810526170c36882bd01564fc4007829b067e0d0402880e509be27dc14c819303610396000825f0016047c25340c785260af460581e31b0102ae00a8001004e121c1d193f1001e0cfc00580ab28161484137890d18a60bdc4b48deb290e4b22055c48727e64c5a01cc4df08a2051430b400f802a00041eb850107a2002c007870725463ec400c8a752b21003e00a800101560e941eb971f2872003c9978166801f005400083d701560e94b8f80392d02003c28083d1257e002ca2897e10e1e0b0c149821904660392055c00f002a0f5c2808a7506425f8201cc00f00724b9419085e480734e5c000400f81d6000605580390002003c43940ab843a0004bb0800f0452097a045c08b002900fe87e85d505f500e600088a50002502c00a80ab07ae00fc01c854d001e0004257826d05e20bcca6e8e7c815700fc0078001095e33d412f8e9d01fa031c07f8fbb0712031c00a83b1076a03f401f8e9d007203fc6b983cf0a9a003c00084af056a4fc4b4082f3053214240c68185032a011c1a281710af202aa07fc015079e003c00084af19ea00fc17980ff18ce0ea4ab18ec321d503fe01f82f3001e090cab190eb05e2264a063c03f007215340078001095e33d412f8e9d056a00541e984df018e22d406595630712164c2a48fc5156d031e07e803f007215340078001095e33d412f82b5098e3a7414d8d73018e011c07f85930a920bccac9860d0879031e06393f1187503fe2e2836b2d1503f6130803e818f097c00780c71f760e2201cc03f1d3a000400780fd095e092c2ea8e2b1d3600e46a18e5481fb00040078cf4810b0214af1976e810b01d412980c1254e015201fc085042a000400784af007e000400783bf043a24e201fc21d007e000400796ad10e50216000912e807f000415f800f043a0b14a5b893880030874000402d8aee1df2010c02d00b643f200dc511029500069518871001e00041c4825e80030004125836d0db2171c11d8ecb2c3217541368c2503f10006438800f04be0e242a480fd05521b64383801b0002008416382e31d520234007825f0712175401f94eb2c3223fc2cd91d72262202c5c5403f801e097c1c485c70db2072cb6c898f070a2b0473480d70a490086438800f04be152407e8001087a0e2415486f306221e54412801b0db2005417c803f07ae0084a2a889322ea37aca214021800221c4007825f0712152407e843d05f2023400a801b05521bcc1888795104a00fc1e983d702a61e4c3c586df0e0e08dc7d8801900424ca4a758e4b2c3223fc15e9307184a27dc6b2953f053100fe046815310e2003c2a486f30712171c36c8707002a175426f816f02da14046128b51046e53acb0c88ff0cfe45943be400190e2003c12f83890a9203f415485c10b861b6436f801505ee005c97682e5000215040519561090e023c26f8237061e47cc83094430f26) (ReplayFast.packedGroup 6 0x17a0c4c0010a8d061e00083fa82ff00040ed40238002008a0b8c00108a9059e0008ab882bb0004232414f800218ba0a6c0010c4d052e000887c828f00045714145800216c2099c001147504c60008ca0825700041914123800211ca08fc0012b99045e000858c822b00042c441118002161a081c0010af90406000857281ff000426b40fd8002153a07dc00109ed03ce000854a81e3000428f40eb80021472074c00108c10266000809880f7000403d40e58002102206ac00107c9033e00083e0818f000416c40ab80020dca053c0012f99029600082aa8143000445b409b8002559a048c00107e9022e0008226810f0004109407d80022c9a03bc00117d901c60008a4e80d7000462040698002325a033c001160101860008afa80b70004074405980022ce2021c00114d101060008aec807f0004540403d800232ba01cc00100c100de0008c5a805b00046b8402b80022a9a013c00116cd00860008b02803f000465c401d800200aa00dc001043d006600082f507c5004e00085be801f00042aa400b93b21bdc0c58ca880030054000800b04be003cb4080130e06048c93982f30032006c14d801d002e15bc17296b7014637fc243831f0ada137c0108df3003e070c1a384768043005400096810026007400b96b709be1c0c051800f003615bc18f9273043a0b942b684871bfe0a6c00c82f30246097c0059435068e2e8c790817e803f00540008013043a1c0c00d82f3003a15bc15e9681014649cc9f884a30256003c6ff8017024614f419996b709be0c7c172856d090e0a6c00c825f063237cc3cb81c30fb20d1c22e8bd508222f5a00ec01b0026087417982c4803700540008013043a148c091825f0016365408e80150002004c29180190e0649cc6b0833f05e6003c00d8c0b011e342c7a48e4b0311006e00a800100260874381801924e63584291833f1b2a048cb40808b0036169c685972d03c635dc034401b802a00040098703003249cc6b08685079e0ccc0228523067e0d046ca93f10d16097c1bd8e4b08fe28f408081ed00b24c4a00cc01908920004009806d008a1fc429192e50d3a0dec2ea804106721eac3d28763101a4f642d7852c8033005400080130a4611246ca821d024608c412f4013843a005400093f104be0dec2ea80130a561c3456985e50b86170400c803d24f63584199833f02ba006c0228edd005e035c20687cb0e724e347ea401b907e576cb564019802a0004009870d0bca1704005802700360e94980839f0032007a00dc0010026006c1618277058a092c3868015004e17942e085c30a565a04007825f06f617541a0833f02ba08d400e86492ae643f4010802d01ae10343e5876306cd00b69c885d506ce1d643ae877b101a00b401b91591e1a095c76840379d8a095c764402d8baa3ae46a18eaa804343f42ea835706ce1d643ae877b101a00847198d431c8d00862ea802122b243e412b8e5e8043396c12b8e4e803b004ca05801b8e1a000401385e50ba6533c0168ae480270004009801b004e0e9400e866b0041007600781b7002a000400983d707a21444264801b004e0e7c03383a50772002c2549439019e067200dc0130036003c00a800107ae53741e885110992007426f80372abe01c40434037801e29c46a5833c803b003c0db80012d02097c005829b023a352c47c80370e0e314c54d87af16a2051a00dc01d0042249c00d40378002002c0504021802a000400983d707a2003c00592a30ce614440db8027099227a41cf401d8002004c00e8487074a249c0138a70803b0054000801307ae137c1e8800f0a220edc00d92a30b8653cc00e811114e10076000800b04be11dc007866b059a32ec501921b17360ff40bf401b802a000400983d709be0082009c01500020cfc00d800f002614441e7801d0a6a06349b693f1006e121c4044037802a000419f801b001e004c28883cf003a14d40c6942527e24f4c14a819f072a123a010c00f04be002c08e8186803b003c00a800100260074010829b003614441e784df067e0d0401382c3006e131401c81cb069a081c633926b008637cc01f40438002097c005876c807f0004007800b06321e4c8cc8a4d241e2b5201cc01b0586009c14d800f04be08646b9965f008500de00a968127e2137423d8605031a0a640ee82ca8043003c00a80010026007416b8511079e0d04b4085fb04e9007600a8001068209fc007802104c2006c0098511079e0cfc12f800b023a3d2401b821505c2007424384a9007e035424082cb29f2078200ec01d00da02ac01c403f8ac6158400e8001002a0d049f8825f047e3b7482e850f103e035c04880a70e6e1d843fb40218036003c0008015002614441e784df067e0d04b40825f001601f417c8363250a08f42b5842d173a47d408e82930679006e0078001002a0cfc192801b0ce6346c0008013001e006c33993f126ca121c013829b18a65a0412f800b05ae08ec0ea81e72c31006e00a80012546004c007833f064a187c60582d680270054000833f2d024fc4007800b07a60084009870725460c9430f85a1181617dca178ea880270854010801500020cfc199968127e25bcca12936d0c524f4c8e581e10036136401f818d00da004c022401b8042000400a96f3042a0cfca12862927a6472c0f0862d05c2181c007825f0016505c00d847720aa))) (q (ReplayFast.packedGroup 6 0x1ac0d681a7018606ac08f807d189e1fcc62185bb0f862e0a03ec11f0ca2030c0d5862d018a06b45038a6129d21b742798bb721a613e453240378c72194406280c30356040401b814700fa1234a92973f026504060d6810105b61e5c418814f14c2065631c848d2a11053e0d6810105b6047c06181ab1896123466a41018ca2030c0d281d508be1944a73811f018606ac31680c5140e06d436e84f309f2434a062c06b035a069c06181ab233e29ac09180c5008653a408f84cb1449031606181ab14d901ae0a78a6b03c6030c48b8101018a06b40358eb5032a078c06286fd035a030ca158a61140e2994279927102762edc30d879b088a31c20f1c06b16e9065603580c303562e0a0a7c06b018606ac5c180c50dfa06b408f96970f2e1e64418881b02025a54363814f0ca2539c24c8654829f01ac5bc410180d62dca062c13300d700540d681a7061a030c0d5806b2e7e1c2402186fd018a047ca15925314da299432f8a07256e0f02062c043035a296c3a08a5e80d701ac0628043035a069c186811f0dfa108432f406b835a0c340a7810100ea06540d680c3035600dc9bc806a832b06b403a81a711b61bf416d9431272a2f8496a8195246d0776ad587e68187030c53041a5ae7e2de2061c1a514b2030c021811f2486299a0d2c1dd034a0bb41088b148187069453384ed01860bbc0f340c383c6299c27681a5008629640f68c33018507b6533804314b20bdc61981fc83bb063c177818f14ce077427681a503cf0bb459441e394ce125c535848709da137c08d8a6c83bb07ec00d81a503ba0bb406141dd8086299c37d811f255906960ee8a670086047c27781a52dce1bec94f41dd948207741088a5914ce0694021811f09de5b9c402879d2502296493881fc83bb0bbc53381a50086047c27796e7100a1e749238a58816701bc05941db8c760a9cb4641cd874e12d20ccc081011904e620881388197023c06541498762497448e84ff27c6052445093a4832b02bc2da83c2826f39a4053808c823f047c63581ac823f06b409b8a6b00ae047c52c41938be606549274155894617cc4848361032a103c0e683ec826f04dc0d641398fb61f8c2354137833200540c9813902aa50ac09b81ab036a29820eac1ab2e7e2e0a0daca65140e298c83e8a6c832706ac3288a59120a18b454f80fb835603ec536415587fe297a09bc3ff0ca2297c0d584050fe6308c55e942b185204dc52c8905011e225c31b8c26826f10140d58abd02722c742758c2f176d047e00a8a61023e04dc09c81a707fe06ac5368a0714be299492587f30cfe1e6c5318791167504e62028139233e10ba09cc6fd05fa0ffc5358137002a5a6c09c8487093e175c5318639035629b452f94e928562ddc33f8a64827329ac37e81ab2d36121c24f8a6d14be53a45308a63285618e434c8a64826f101452d411fa85613e4b55969e81f7023c3288637064e539c34e86f501f6084414d8569060616f46b38463002a20e4b7b84f9140e298c4038a6481f7023c3288637064e539c34e86f5140e13cc0d0819105ba084452b85690d0216ac09c85bd016a20f45ab81550c6a27d452a40cb823e18dc01b40579992023418b81b50e2230f441c80cb0356084407f82e905ba005427c837f042e1244212864523c625a40e8951b00ae1b6a065d1a9026e20e404684df062e06d43888c3d0356121c17682e904220b7400a84f9079e0dfc0c9857f01f634f461a80cb2396392c2e683430266176c20280e28327109c338889523c6392c31f83eb0b9a057c0c941d1832a05dc14b41c39066004a0dbc38d205d04460869480814f06dc1bd80a703863b7c7a4806d008a0cdc3d587630f4244c43fb92b91fae43e41258557012a044416382dd031e07d20dbc37b014e01b402283370f561d8c0e18f490fee4ae41258edd20ba5edc7ea876f058e04461b886da81731f4c174818e814f01b40228081209e0a442268447014e180482c40a780da020452382908103020402e839b002a0f5c30083712a160dec0538111036e006c05c81de836f192c1258f352676156c26d40b9802a29d41cd80b900ba0f5c1e8950b0732084460887110e165de2088c39b01022bac02e801507ae0f441b8950b07320442053c08115d601741cd801507ae0f441b8950b0732029c088c271078e0ec419a83f1003649d414e8889032a15642b184312d460bac08881b70e160cea0dbd0852b6e3d32088c53905d20902053c39b002a0f5c30083d106e229d406784a5093e141498095e7277e14f408840818102542c75881b7094a029a0dbc37b01020e6cafe801507ae1804690950b1d320ce43d58763056229d40db81d1078e1fdc00d82e906960b9a0e8c3d70a0a3ac498093bf05a604420dbc0812a163ac4053c0cf06f602041cd95fd002a0f5c3008d212a163a6419c87ab0ec60ac41e387f705ce1ad407f91ba81030e6c053808120e1029e1cd80152a16074405384a507ae14142838a7526024efc0db81d305d206420e9c13314620ffc1bb41d1878e006c00a839b07ae0f441d880ff05d20bbc28884a5069606420e5c55f1ead070e20d8af4836f0dec99f902e83674c2c32f415f8266057c0a241b1a27e006a0cfc7770d42428a0ccca67035a101c02141938bbe4cea0c7c1fb00350636010812f07fe2b6a02fc1332d3a49f40cc40018002) (q (ReplayFast.packedGroup 6 0x54c05e8127014228ac29787fd0ffe1ec43ef873d1036000c01e8cb3000a23d404b81a900ea1d0405980772bae10746be83930d8e16e4058803b04724a9438d872f024a0d7a001c1270976036402580dd02a6000c06c804b1de501de03a80da8007049c050852f0ffe1cf43fe87b11456000c02d801f00ea19fc8be80df00d202bc0be80b515ce01dc1d385d107e60d441c84003824e028429787ff10361fe43f18a2b0bba575c2dd812d040a00cc00180970e5e44d44fd91c509c61054083412dabae16dc2dd852f0ffe206c35c87fd0f6201d420e839302fa02c457392a50f6a4ec206ec0d90096054c05e8127014228ac0968667157a0b5463f867f0125025e2d485dc81270a24779826b1c2e024c04b8ae6817b049c09c80bd1556037404480150a02041c2768f0481bb006c09381390142036406e812e817b2aac00d81270272050427880d9017a02843b6832f02fa05e20a0c153002a006c92a81408273006c05e8139024e05045068aab00562a7427893f6828303643b6812700b602241d681410b764ffa09cc139024e03640a184c700b6005492a876d028216ecaeb414382a600bc25880a1005604bc0d485bb07ba48bc44d8ca28273049c0068139003504be09780148273028400a84b7025f495454e412b81b22a94015812b01b256cc554800d11062a7cb5787ff12465acc40d85b70b72182c306861122c21772095c02b024e101c006412781b22a92025c187009604aa06cc12701b22a6402aca2b00ea0152093c0d9011a03640158a992b8e0032089c01b031205fc6eb834f0bf9042600d81fb01f746cc7ee40d981b200aa071d263074e06c206cc0d901c61fcc00a942b153e03ec0898aa3155219fc2738709094a245cb55877f141a04ec59d87ed0fc61d4c41e81270036174489f8be5079e39f4084815a824f181c4fe411381c61fcc55040fb8ca22c4c550860d0dde18e432a8aa3105a139c09c40ef87fe0032071ca9d01b228ac3778015001a0ffc14489c50666095206cc1ab1555034627e81ab24a60f5c48786cd05e2224c06c40cb85c200da062c3610365030e01b808f021a18da060ce69036e413a056c0ad27a902fe20f90f0815b06ac257408ba616022a051c18b0402417a043c2730356015c316407981723f22035c5590ac2162c2c785d90ebd013613a824f006d010e58281ab15f900360568087035604bc0518055009a01ac021800d00f204ec22d9200815b021c10d80ad008600342078411117a02fa043c0c10146015403592430182086c05680a300aa01ac021800d009a01e404380cf02ba491c8f9879b090e0f6c3c88193039a2422056c0a3018604bc0d580c1043602b405180cb00a9030e0568055009a010c0068079018603bc93840c3809a0154021800d015a08ac03581128147013410d82ef025e028c060805705d20d4a051c043001a086c177812f0cfe013403c813b010e1bbc1858413020101ae021800d009a01e427284eb018206ac0974043809a01e404380a3025e1bbc02180c3006e01ac06084b3019e057400a83b104360c9c047886b0c6e05840c982dd07b6486c02a406b809a028c09780c30086086c193808f00d618da061c2e90086028c097804d00f2021c02a822b24e21e6c40080c30182033c0ae84f123e600541d8821b10d20f6c0c980ac81870314051812f009a01e402a92710086030c056806b802a021c27c942b2d56050c1fb81268087021c03580d1009a010c01b82e900aa08ac4744043809a028c09780fb0182021c03580d101c6010c02a822b055223f2021c08700ae02b4309860f055a2064021883109be235c32d40fb814604bc026807901f6047c16e8160823f1d34080c2e9006d03ee026807910de0152051c0150356030434680a305de086c02a80ad0197013403c849724350316170816080fb13fc975814880d70054035812f0d1a0bbc02a80870356028c05680c124aa050c47580e280d7031403e80c1009a021c00a84f92856050c2dd806b2d5620e4056805504561f0c071406b810e01f406080152856050c2dd80c5009a01e4093806b00ae48fc02a406b80fa0304a158143009a01e404380ad0c6620843ce927100d5031604380c5024e0fdc00a92550285031600a807d0182013403c84f910720154938807d018213e4b5580ad107201341bb80c302c20b8416285ac81871e54412804d00f216ac10d407d8a5601f406780bda4aa005203ec04d00f221bc035c21100a9013617b812f05da01ac026821a80d701ac41c8507002901ae10d81ab025e0bc401b8055017a0b8c035861500fa00342738e6f05360a2c63e860880fb13f40d5812f05e201ac639807c817b06ac097868105c6058203ec0ad00d60b8c0b08037044a02f400a89df121e36c4b3f406b85c60584340805505fa021c37780bf002a01ac056860d0c7201f4006942b05e2050c14585bb0376065203ec4e7158a212a035c917002901360438055018213b4921924723e6033c0ae879b002a125c1ed88c30f2202b40aa800c8087183c0264037808600dc1768a588087030c0d5803714b2015c53080cb018606ac01b8a5900ae18b407d8a6a806f030c0d58a6d0086047c03580c3006e29ac2528709018a06b40d38a0724e21e6c00a87510f225aac29f84df14c229940cd91850cfe2edc96285190b520ca201bc043006e) (ReplayFast.packedGroup 6 0x3c2c0159000805b059c04693db005a3c143508f08805b00ac7ff86a11ff500ae2ce81f680531454a548bd12b5a1a841168fde804f023417b8025006e515c55e80271cd2417430a854c804f0bb4bca4025a44a023401b940d05da009cbca808d004a39a2013d03d003900961eb8378803b04844c4400f855e07c2000c00d004a003c00082e9003607ec002824b080a065c58d8fec801f0094125837b011a3a94007801b03f65872007c37b011a003c18b8e68801f009400e802706f60234012824b061a006c007837703f61014729402785d20362012c02706f60234012912f1cd1009e0128037003a06ac0008033147a009c002800d0ca6069c202860f0051009e019837b003a06ac41c83790c5a141c0c84025806e0dec046801d03560a6cb5682a10422003416e8d17004a00040198653080a28f45118a350c1e3cb2012c25b04b23a9c0438e44803b0dec046802d003a0dec0008033042200f200ec37b0056009400d801d2c6e009c1bd802e803b001424d95af000a0dec03d822901220394200840324aa37cc272801c805300a44f3402b80560dec108802f000200cc01ed5e30be900ce03a800c80030004099402f811a00b667a94da805700941bd8005013604fc281800d022e51740308cf519a9009e08b8084804b0f5451e837b011a094ca6d401fa1f20974723400b894a127c04084870016007c0068211073e0d4401580050a56019c016858515b244fc1d38015004e50ac0128a1e805b490451e402ba0e206ac0028123001a00ac09f871917ea17c415784f30c1a00545db83d709f228da015c1a706261e5c3ef802b2b16119c2208cd5028d00ae66a8040803f002c108801f0356127c25284870056001400a83d107ae0e9c27c802d0e3217c415783c1146d00b6115800502460acc189879710625a2432e863915ba1834578401f801a002c00f802b802a009e28383d6803f12940058211000a06ac50f8015034e14ac098879b0f22007c89f83a7285600961b28042803f06ac04c801515b20f441eb83ff074e13e401392630059002e10884a5093e06ac2438333072a4c2c005801f05360094010800d15b20ffc033402184560014098879710620084015800c8043051c0108195008100ae015822b000a150c1ff863915a100ae09980ef14610096115800502621e6440d8289147a04cc8408a30803f06ac2438081093e129410883952616002c19981fb0066007c01280cb0055007e115800502621e5c4188123003e011401e8a3d026628fc518802f0c1a0ffc087403d9582035c0064033894a0844005822b035600142438081093e0e5498581310f2e20c4199812303f6181c3168a8304960b84015801f008a3d240178ac11c96035c104820f0a72063490f8159142a01240ca8064805f007c51e813314624b1c1ff81a2805708ac00281310f2a20947798289026628fc51885bb00be01fc51e871917ea16ac514401f801e0ddc0e983ff1791002e24f84a504220e549858015010206ac0d7850701a20f4c108813f02a60ccc0fd931705e2011401b862d1166002c1e685950ace10a400f802f03ee00947ec8fd70d420632012c0072675007e560832b0205004662f902e800b00ac0028aab0006049c0089215153100460938a9f09da049c006840701b2000ca9980c527ee2a72002c00d02560bdc09380050056283420386fb002a005c380891d05e60b9464d8037013a0442002c2f7024e036402982f30962558498c80051666051c09d86fb286a22c2002c2f3006e00ac8dc87fb23264bf45064003824e036400182f72ac20044025876d01d2038403e805300b6001408386fb05e6480c8ca80368023036400182f72ac2049c008805b0112530c17982e50ff600dc0b2919311e2041a008c0d900060bdcab08127002228ac00f803309ca14c43fd919305e600dc97e82e50ff21f8c012814727ee324a019c4b100b222a4b57841d0bfe0b943fc807300de2cb498c8b330f161f8c09e9279082e17b200fc12700060bdc008801f02fa12c406c956105ca00cc02c8b2d0df6025c3439319074e2b9a019c003024e0bdc008801f01b2558427285310ff21fec3f19193024e139406c82f72ac20bcc172803725fa009604b88dd18d9007e05b806916621bec1798e09006e043464940118256000c00b870100222a8a001caab017a2a8c0018a0d153e049c05080d90006558405e930f0a661fe43f19263074e003400f923500564a7c9fb8aa1153a291489e835106c22a6402a8d7c803f049c05080d90006558405e930f0a661fe43f1876d01c2007c203803301c6001200fc0d90eda000c07081270142558405e930f0a661fe43f1801f01c600f2001c0bd024e04ac06c800300ee1db40128053880e00aa012c3d90142016c0198005098619fc083802502a216f426385330ff246643f1815500a6079428d84b9240221040be8202804b001433f913f26165ad41d3835100a6079401284b902ea077203bc00302a602f409380a101b228ac03b8033000a130c29787f90fc6005404983a729f60a2204bd13f0cbd024e33f837b24c205cc0494077955602f4093937f017a2a8c09380a10006049c515867f03520dec0a980928007037406c804b02a602f40938a2b0006031c26195172d5e01d43fe87ff083a1ec439e881b01620e4c03b872d0bb9000e06e80d90096)))) (q (q (ReplayFast.packedGroup 6 0x392c8d794872aba077a00fc01f04ce00c494a8031062e006c00f8267000600ec14282831066013c1718163058a368c6d882450416158c8b983a10069013e0dc801e806b00ecbdf870900460244af44031803e099c01d803105ba08441768db10ac6008c8b584bc8063007c1338003000a013c88587cf25f2158c172803100763c4401a4031800600dc33a803109ea30bc82e404f8036007c133804b040e0a34586404b807600d67258022806300dc01d90f304b6030200fc03500760e94018801f04d24a540188317003607ec00f803504d200ec14180231f7653acb0c88ff012a1f4c3b887370f52012c8e48715089e00cc722404b807608bc7ab804b1ad2225a025c03b006639da01ac01f01760994018c04b003e09a42fc94a1006e02ec01d80311c9600d418d831d02160a34147819d03a200bc315403580762b04117800500360bf415481fb1cd23d2482d8fd5006a166c0fb809500ea04346cf4031809600c499f404b8022008a018c01f04d200dc01d970104b2055a00fc04f06f600c418b804b04c200dc01d80510742467400f933f03d6014a027c04f02ce00c418b804b04c200dc14d822300a2007c99f827903d6006c00293bb0f2e1e1c02987d505064674103847d18ca4bc466c405380763f0c8ec8f1c803f00ec0e2801b03f6007a028c04f0062098401b803b0092014499f804a809f00c40258261009e00da00fc03b003e38c48e487a122621f4c719825d1cb5013e027838b29750146020825d1f85013e01d93ec8097012c0184049862e0984024404b84c2072c01b40498312441c2a28d9a8063012c018837b251a00ec327818b01463d2412e8ee11baa0122025c04f006e008c3c497e90eb244c4025404f831608047b14031806201360c58f4904ba4172024c0351fb100c601b80310f12008c17497e900361d643b081fb22621ea4024804d03de00cc3918336809b00ec0e293cc809300ec0248033001101267138e790fa63942004c2e905e60022018c031006e1e24bf487590ec244c43d4804b002a0f5c9de878900760122025c04b03de3b4c81880b91f99012e01d8e271cf202e4728401180760042024c3d11ada0c1c724959f177900c60249399009200ec0e087610e561e248448e77205e3d5c9048031009e471c8318fab27ca41e2024c049007609446fe4049807607043ac9135006e42248438ee51cee3d5c0e79083238e41e408295870f6e12c4260846f194607ca022c5e9002e37aa01fc91b2f6d00ee01d8022807b421c07d8ee4807700f457b803b049601b4a8581370a5a38fc0f4915d0eb244c405c8f90807b00ec125808d06f64a3401d824b210e3b94174810880771ebc01b806d00760964a858136807700dc1b8806d2a1604dc154824d000a0c74158817b1e7500e60009760804701140028133001a008c51c84072b5e490c24384df0072046c4934039804628e4099800d080e0014921850b147d008e0228133035628fc377800d000a069c00a96970072280c01d8a37004628ca01dc133001a13e4a158cfd146100e6002800d026606ac51f86ef2d2e1e54412891701a228f4519820d146d00be176803f05d20bbc385808d010219d46dd8ceb1a7a1c2c04680810cee18d41bd82e90422012c024803d012a015c296859b005e01b401b95fd1d3200ec70b91a50e2a34e48ab8039034202d406f87a10b7a1bbc39d9131048d012e385805d033237ea01fc2e905ba0bbc38582110636392c21387f5007e03cc025892f00d60782025c661026a580201fce4b00ae0ea4094403985ba0234108802f05de1c2c04080a7007e24bc33a8677053e00e40b586070c6a034c04f85bd0df613c45ab403f814e00fc1748037008a0ab4033840715f900fe053808105d224bc177803705ba00fc0998407147100fe14f8a6f14fe00fc6d98a8480930c5c71f404585de04cc00680451472101c16e82e901cd011600a87110356494c5018a3f126a015c17480c2805f00bc51140438c1a1e5c3ca8831104a19543609108805f006c1778a5300e2003400d802f00ae293420382ed140a047c16e8a42805f29440218a4d0ca224a4038800d080e00bc00d80ed055a0402021c043008a006c38888fb140a19440618a48808b06ac529404385d2006a020cf1d03d6391201ecfd503d23e42017c1a9001900b60b8801a80572aa450f8b0510522a5a013c00504561bcc189879b0f22137c08a80fd09f200945058a1710962862012c00d0de60c4c3cd87510f2e1e1c01184d5152229f45748829030209ec1404023a4e21e6c3c8875109e619fc3dc92c5088a1462004c04d04460bc417082d0800f024428380f0800748944ba800300120e54aa48559244a001c047930707a606bc1ac8c36800f489400183952a921564004804707a60d642b28d828007023c003940d27de00940408037090e03fc108800b058a0af40a586650b9e000c0b180290416098a001c00328de20cc00680cf004e008a014d10502c5009e001829b28de208c7e186150231001e012808f010248940b480ff001625d41998047000e360c985820702990096047808d004a0ccc023954911264c1c2ac80f701ea49140d782ed033a006c0668177004e392c0af8006804f0b1402882bc804b02340a99225004a009c01481670536121c17682f701fe000c55e81fb27761e6440d802d27b6) (q (ReplayFast.packedGroup 5 0x1e4401b800907ae4c2c026800702de0c22016c037007606ac00b82f70e02013c97697bf22d6190401693710045013617c9489157a059c1e8930b074e0dbc8588b3f24c6333a021c013225e009c00688450e120c5c004864d1b5659f402a9295079e06142bf86630226134201ec03b2ac617bc026402786664c2c01180910511003600981fb053600ec243805304960bc4136826f05c20bcc87e835703921d64898800d004e018c237801900023e6c29e8050804f07ec01d80272b5a52a43e98fde804f07ec00cd28d007900361378013062e0ccc0068063001e0adc7cd8023005a0a22007c0010026018c18b800505360c643cd8791001e5b641e5400f957a070c2e8843307520e9c507926315690036136824b04de0d5c18b829b090e004c021800f056e07ec002803b2616394c00c80911f36009c0b3800d27f62aba013c03b214e009c0cf400f807643f4125835703921d643b29131000a0c643cb88310ed6000455e800102ce092c0fd800500764c2c72980570116003c0ed81d91cfd010e01d826d21fa092c0e4875922620c5c002829b06321e5c3c3826f00860adc011803303d629cc140833326160a240488f9b1565010e002800102462af40008333000a0c64243930b00ae0a2404580d50086029202bc167000a2c245c8814501561a044e780b91de5014e001805300ab013c01b40538cd602b2027c0092885013627d9563070639fa025c7d31fa9012601d8ea4807f002401f4047801210e483d401fa7de18b2004c01f0bf20024024401f808e002401b801f062e01341768550808f002402385f90093007c69e80172565011e0258009003e006c02482bd050e0a14141804f008e03e40eb80c9241a508c0ff91d50f45013e0258009057a0a0c01d80530096002415e8283006e09740274049803e012c00480370792012401d804f04ba014e7e18022809f0104011404b801200dc00f81c7009900e601d81ef1cb246cc752400984c2092c174801b03f60024732402b80762b0482d91b31fa90026174800505e20bcc170826904c2088c004867500460abc015400985c2098413482e905e2006c0258647000a099c125848700124da402780391412002c421921b2831013e00d81fb0ce21c2475d80cf00a50026243801f05d2006c130826905c20bcc178804b0412099c111803b001200e41ca800b2616013c08e925680130ba400282f100764fd4644914d2ac21bac18a87970f6200241ca930b0046033c92b4009890e0ccc01181ef02ba0e4c00440539de643548d98f291fde471c7f3404180760102028c14701522b82027c301000900d694680108063000c01d916b0046) (ReplayFast.packedGroup 4 0xa2001c00308d10006000824b000e0ba400d81fb0046003601d8ac1007200aa000c00d006e001c0008023003206fc01d93db00222b040178339000a006c3d082a903f644c40074019806e00fc00181bf00764f6c0088ac1008e143419c87a122620064108808705da00c200cc01b11ce07ec007c04b20b500060068037000e002401d80010046392c00e8c8d222900360038037007e52540234007802607ec00680070496003c00c824b002607ec01d8001070e02fc63182b7222a46cc47f8022801f001c17982e104de0bc4125800d002607ec18b829b007600b400782b70046008488a82cf29d50086199802726163e6c1158023157a059c0028dab0512133426f84f9004a0352007c00705e60bc40078007001a0bc4009802326160bcc199831705360a240458f8d13ba124c010402d8076092c00981fb00020adc0118033009200f488a961e800f004c006800700c644bc0218317000a0a6c022816727761e54412879b0f2200241eb83d109be0e9c016816d02de140494a8055086e452a016c02d157a059c37e82f929120dbc940804d2cfa3e6c0c1860709063aa2026cb4524c633a2022c013000e018c006803b106a010e94a914b1126011402a402d802e52ba003c00d00260c5c14d803b00860e1c897802d000a059c9dd879b0f8e))) (q (ReplayFast.packedGroup 3 0x44c4003911526160dec94680cf0511001e01d8006801300ec000800504da43f4137837b04964a341ab81c90ec21cdc0118f8d04ee0a240048f090092035c9c68ffe801300ec87e824b03921d643bd91310012003c05c8fc92002095c795400f801e3c2c12b8eb6801f002403c8ece800f23fcb0c87d329d50016002912f000200ec003866b0749001e01b8003009d0016897802300020dec1a0833f0ca200dc0de81bf053600ec18b8013000a07ec003804f002e19a4335863119d6062447f961929d601047dd83e70b361f4c9dd81f70ee21e6c08681590e6e1f84400808323721272003c009252a37fc7aa86450442) (q (ReplayFast.packedGroup 2 0xd0400380231c9600bc00d81fb040e0034125803f150e023a003c0050046001c12582e9031e0032003c037007e007c02340058076001413690fd04de002407581fb00460adc125800106ae07243ac9131000e4454007800b0745003e0008005001203ac15b802303f600ec13690fd049609bc1ab81c90eb2) (ReplayFast.packedGroup 1 0x54003800500020dec0118003049600d2001c005000e000401b8003007d001e00280010076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38439 : (runProg 6 (evenMask 217) (s38439,get4 s38439 0) p38439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h52 h76 h84 h86 h88 h94 h104 h106 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R (R (R Z7487 u52 52) u85 85) u116 116),(R u1 Z3 1)⟩,⟨(R Z1151 u24 24),Z4903,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2047,(R Z5490 u106 106),Z2047,Z2047⟩,⟨(R u113 Z2956 113),Z6655,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z174,(R (R Z4078 u12 12) u76 76),Z7762,Z174⟩,⟨Z1366,(R (R Z4988 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2238,Z5713,Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R Z6856 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4558,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5054 u12 12) u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2383,(R Z5793 u38 38),Z2383,Z2383⟩,⟨(R u127 Z3291 127),(R (R (R Z7028 u52 52) u70 70) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4781 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1822,(R Z5232 u84 84),Z1822,Z1822⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z5915,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3566,(R (R Z7167 u52 52) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R (R Z7624 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4920 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,Z5541,Z2121,Z2121⟩,⟨Z2998,(R (R Z6708 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z249,Z4134,(R Z7789 u118 118),Z249⟩,⟨Z1398,(R (R Z5006 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2274,(R Z5736 u106 106),Z2274,Z2274⟩,⟨Z3194,(R Z6879 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4658 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u88 Z1650 88),(R Z5108 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5811 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),Z4835,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1868 u116 116),(R Z5263 u84 84),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2738 113),(R (R (R Z6092 u52 52) u70 70) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,Z7339,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3875,(R (R Z7671 u104 104) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1282,(R (R Z4952 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2144,Z5563,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6743,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4214 u84 84),(R (R (R Z7820 u52 52) u104 104) u116 116),(R u79 Z334 79)⟩,⟨(R Z1443 u76 76),(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2326,(R Z5755 u38 38),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R (R (R Z6929 u52 52) u70 70) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4737 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1751,(R Z5150 u106 106),Z1751,Z1751⟩,⟨(R Z2502 u104 104),Z5828,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3399,(R Z7111 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4863,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1913,(R (R Z5282 u38 38) u84 84),Z1913,Z1913⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R (R (R Z7395 u52 52) u116 116) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R Z7734 u104 104),(R u65 Z126 65)⟩,⟨(R u94 Z1315 94),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2191,Z5607,Z2191,Z2191⟩,⟨Z3100,Z6817,Z3100,Z3100⟩⟩,⟨⟨(R Z379 u24 24),(R Z4442 u106 106),(R (R Z7837 u52 52) u116 116),(R Z379 u24 24)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2349,(R Z5772 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z6981 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4757,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1796,(R Z5175 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2530 113),(R Z5850 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩,⟨⟨(R Z965 u84 84),Z4881,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2003,Z5423,Z2003,Z2003⟩,⟨(R (R Z2884 u24 24) u52 52),Z6555,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3730,(R Z7463 u85 85),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,Z7574,(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),(R (R Z4908 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2052 u38 38),(R Z5514 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2966,Z6675,Z2966,Z2966⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4088 u12 12) u38 38) u76 76),(R (R Z7767 u52 52) u116 116),(R Z190 u84 84)⟩,⟨Z1375,(R (R Z4992 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2243,(R Z5717 u38 38),Z2243,Z2243⟩,⟨(R u127 Z3151 127),(R Z6864 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R Z4594 u38 38) u106 106),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5063 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2390,(R (R Z5797 u38 38) u106 106),Z2390,Z2390⟩,⟨(R u127 Z3296 127),(R (R (R (R Z7034 u52 52) u70 70) u116 116) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4804 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1829,(R Z5237 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2632 113),Z5995,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R (R Z7171 u52 52) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,Z7646,(R u65 Z32 65)⟩,⟨Z1242,(R (R (R Z4925 u12 12) u76 76) u84 84),Z1242,Z1242⟩,⟨(R Z2130 u106 106),Z5546,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R (R Z6724 u70 70) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4147,(R (R Z7795 u52 52) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1405,(R (R Z5010 u12 12) u76 76),Z1405,Z1405⟩,⟨(R (R Z2291 u76 76) u106 106),Z5741,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3209,(R Z6885 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),(R Z4670 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5815 u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R (R Z7075 u85 85) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),Z4849,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R (R Z5268 u38 38) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,Z6151,Z2764,Z2764⟩,⟨Z3639,Z7357,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3880,(R (R Z7675 u52 52) u116 116),(R (R Z87 u70 70) u82 82)⟩,⟨Z1287,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1287,Z1287⟩,⟨Z2148,(R Z5569 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3057 127),Z6747,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4230 u84 84),(R (R (R Z7824 u52 52) u104 104) u116 116),(R u79 Z343 79)⟩,⟨Z1464,(R (R (R Z5026 u12 12) u38 38) u76 76),Z1464,Z1464⟩,⟨Z2330,(R Z5759 u38 38),Z2330,Z2330⟩,⟨(R u63 Z3242 63),(R (R Z6945 u70 70) u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4741 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1760 u106 106),Z5156,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),Z5832,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R Z7115 u52 52) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4867,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1920,(R Z5289 u84 84),Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6454,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R (R (R Z7420 u52 52) u85 85) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4022 u106 106),(R (R Z7745 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u94 Z1321 94),(R (R Z4976 u12 12) u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2211,(R Z5634 u106 106),Z2211,Z2211⟩,⟨Z3110,(R (R Z6826 u52 52) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z406,Z4494,(R Z7842 u118 118),Z406⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5042 u12 12) u76 76),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2355,Z5779,Z2355,Z2355⟩,⟨(R u127 Z3263 127),(R (R (R Z7006 u52 52) u70 70) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4764,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1800,(R Z5214 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2536 113),Z5858,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,(R Z7154 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u18 Z972 18),(R Z4886 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2022,Z5454,Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R Z6562 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3738,(R (R Z7469 u85 85) u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,Z7596,(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z4912 u12 12) u38 38) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2084,Z5532,Z2084,Z2084⟩,⟨Z2979,(R Z6683 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z194,(R (R Z4100 u12 12) u76 76),(R Z7776 u104 104),Z194⟩,⟨Z1388,(R (R Z4997 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2248,(R Z5722 u38 38),Z2248,Z2248⟩,⟨(R u127 Z3162 127),(R Z6868 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4610 u38 38),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5069 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2397 u106 106),(R (R Z5801 u38 38) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3300 127),Z7055,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4819 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u52 52),(R Z5248 u84 84),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2636 113),(R (R Z6019 u52 52) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R (R (R Z7304 u52 52) u85 85) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7650 u118 118),(R u1 Z37 1)⟩,⟨Z1262,(R (R (R Z4929 u12 12) u76 76) u84 84),Z1262,Z1262⟩,⟨Z2135,(R Z5551 u38 38),Z2135,Z2135⟩,⟨(R Z3016 u106 106),(R Z6730 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4174,Z7808,(R u15 Z302 15)⟩,⟨(R Z1415 u12 12),(R (R (R Z5014 u12 12) u76 76) u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2295,Z5745,Z2295,Z2295⟩,⟨(R u94 Z3216 94),(R Z6895 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4710,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2476,(R Z5819 u106 106),Z2476,Z2476⟩,⟨Z3373,Z7097,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z792 79),Z4853,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1899,(R Z5272 u84 84),Z1899,Z1899⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6160 u52 52) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3654,(R (R Z7374 u52 52) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R Z7680 u118 118),(R u1 Z92 1)⟩,⟨Z1292,(R (R Z4964 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2152,Z5577,Z2152,Z2152⟩,⟨Z3071,(R Z6783 u85 85),Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4250 u84 84),(R (R Z7828 u104 104) u118 118),Z353⟩,⟨(R u94 Z1479 94),(R (R Z5030 u12 12) u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2340,Z5764,Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R (R Z4745 u12 12) u76 76),Z669,Z669⟩,⟨Z1765,(R Z5162 u38 38),Z1765,Z1765⟩,⟨(R u49 Z2515 49),Z5836,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩,⟨⟨Z934,(R Z4872 u38 38),Z934,Z934⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5296 u84 84) u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R Z6484 u52 52) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R Z7427 u85 85) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z148,Z4046,(R (R (R Z7751 u52 52) u104 104) u116 116),Z148⟩,⟨Z1330,(R (R Z4980 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2218,(R Z5663 u38 38),Z2218,Z2218⟩,⟨(R Z3119 u116 116),(R Z6841 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z420 1),Z4522,(R (R (R Z7846 u52 52) u116 116) u118 118),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5046 u12 12) u76 76),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2364,Z5784,Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R (R Z7017 u70 70) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4770 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1812,(R Z5224 u84 84),Z1812,Z1812⟩,⟨Z2541,Z5866,Z2541,Z2541⟩,⟨Z3524,Z7158,Z3524,Z3524⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z4895,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z2028 u104 104),Z5465,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6591 u52 52) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R Z7474 u85 85),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R Z7614 u104 104),(R u65 Z24 65)⟩,⟨(R u88 Z1218 88),(R (R Z4916 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2104,Z5536,Z2104,Z2104⟩,⟨Z2989,(R (R (R Z6702 u52 52) u116 116) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4114 u12 12) u76 76),(R Z7781 u104 104),(R u1 Z213 1)⟩,⟨Z1393,(R (R Z5002 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2256,(R Z5732 u106 106),Z2256,Z2256⟩,⟨(R u127 Z3166 127),(R (R Z6875 u52 52) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4638,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1645 94),Z5098,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2401,(R Z5806 u38 38),Z2401,Z2401⟩,⟨Z3320,Z7063,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),Z4823,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1853,(R (R Z5259 u38 38) u84 84),Z1853,Z1853⟩,⟨(R u49 Z2706 49),(R Z6062 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R (R Z7329 u52 52) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3866,(R (R Z7664 u52 52) u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1271,(R (R (R Z4933 u12 12) u76 76) u84 84),Z1271,Z1271⟩,⟨Z2140,(R Z5558 u38 38),Z2140,Z2140⟩,⟨(R u63 Z3024 63),Z6738,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4198 u84 84),(R (R (R Z7815 u52 52) u116 116) u118 118),(R u15 Z317 15)⟩,⟨Z1427,(R (R Z5018 u12 12) u76 76),Z1427,Z1427⟩,⟨Z2316,Z5751,Z2316,Z2316⟩,⟨(R u63 Z3232 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4730,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1735 u38 38),Z5145,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2492,Z5824,Z2492,Z2492⟩,⟨Z3380,Z7102,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4858,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,(R Z5276 u84 84),Z1906,Z1906⟩,⟨(R u63 Z2811 63),(R Z6302 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,Z7388,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,Z7684,(R u65 Z115 65)⟩,⟨(R u18 Z1302 18),(R (R Z4968 u12 12) u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2156,Z5583,Z2156,Z2156⟩,⟨Z3094,(R (R (R Z6790 u52 52) u85 85) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z368,Z4379,(R (R Z7832 u104 104) u118 118),Z368⟩,⟨(R Z1499 u85 85),(R (R Z5034 u12 12) u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2344,(R Z5768 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z6977 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R (R Z4749 u12 12) u76 76),Z689,Z689⟩,⟨Z1787,Z5169,Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R Z5844 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,Z7136,Z3488,Z3488⟩⟩,⟨⟨(R Z943 u17 17),(R Z4876 u106 106),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1977,(R Z5306 u84 84),Z1977,Z1977⟩,⟨Z2873,Z6535,Z2873,Z2873⟩,⟨Z3710,(R Z7433 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4066 u12 12) u76 76),(R (R Z7756 u52 52) u116 116),Z164⟩,⟨Z1343,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1343,Z1343⟩,⟨Z2229,(R Z5708 u38 38),Z2229,Z2229⟩,⟨(R Z3123 u116 116),(R Z6846 u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4542,(R (R (R Z7852 u52 52) u116 116) u118 118),(R u65 Z440 65)⟩,⟨(R u94 Z1549 94),(R (R Z5050 u12 12) u76 76),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2376,Z5788,Z2376,Z2376⟩,⟨(R u63 Z3271 63),(R Z7023 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4776 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R (R Z5228 u84 84) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z5872,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,Z7162,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z4899,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2037,(R Z5479 u38 38),Z2037,Z2037⟩,⟨(R u113 Z2947 113),(R (R Z6620 u52 52) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3758,(R (R Z7481 u85 85) u118 118),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7568,(R u1 Z4 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z4904 u12 12) u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2048,Z5496,Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R (R Z6663 u52 52) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z180,(R (R Z4079 u12 12) u76 76),(R (R Z7763 u52 52) u116 116),Z180⟩,⟨Z1369,(R (R Z4989 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2240,Z5714,Z2240,Z2240⟩,⟨(R u63 Z3137 63),Z6857,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4574,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5055 u12 12) u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2384,(R Z5794 u38 38),Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z7030 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4783 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1823,(R Z5234 u84 84),Z1823,Z1823⟩,⟨Z2594,Z5931,Z2594,Z2594⟩,⟨Z3569,(R Z7168 u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3845,Z7626,(R u65 Z29 65)⟩,⟨Z1235,(R (R (R Z4922 u12 12) u76 76) u84 84),Z1235,Z1235⟩,⟨Z2122,(R Z5542 u38 38),Z2122,Z2122⟩,⟨Z3002,(R Z6713 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z258,Z4138,(R (R Z7791 u52 52) u116 116),Z258⟩,⟨Z1399,(R (R Z5007 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2276,(R Z5737 u106 106),Z2276,Z2276⟩,⟨Z3198,Z6880,Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4660 u106 106),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5812 u38 38),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7069 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),Z4837,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5264 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R Z6098 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R (R Z7340 u52 52) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z7672 u104 104),(R u65 Z63 65)⟩,⟨Z1283,(R (R Z4954 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2145,Z5565,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6744,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4218 u38 38) u84 84),(R (R Z7821 u104 104) u118 118),(R u79 Z335 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5023 u12 12) u38 38) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2327,(R Z5756 u38 38),Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R Z6931 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4738 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1754,Z5152,Z1754,Z1754⟩,⟨Z2503,Z5829,Z2503,Z2503⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4864,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1917,(R (R Z5284 u38 38) u84 84),Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R (R Z6438 u52 52) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,(R (R Z7396 u52 52) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R (R Z7738 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z1317,(R (R Z4973 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2192,(R Z5608 u38 38),Z2192,Z2192⟩,⟨Z3101,Z6819,Z3101,Z3101⟩⟩,⟨⟨(R u88 Z385 88),Z4466,Z7839,(R u88 Z385 88)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2351,(R Z5773 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z6995 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4758,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1797,(R Z5177 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2531 113),(R Z5851 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R (R Z7149 u52 52) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z966 u84 84),Z4882,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,Z5427,Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z6558 u52 52) u116 116),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3733,(R Z7464 u85 85),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R (R Z7575 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u88 Z1165 88),(R (R Z4909 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2053 u38 38),Z5515,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2968,(R (R Z6678 u52 52) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4090 u12 12) u76 76),(R Z7768 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,(R (R (R Z4993 u12 12) u38 38) u76 76),Z1376,Z1376⟩,⟨Z2244,(R (R Z5718 u38 38) u106 106),Z2244,Z2244⟩,⟨(R u127 Z3152 127),(R Z6865 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z466,(R (R Z4596 u38 38) u106 106),Z466,Z466⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5064 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2394,(R (R Z5798 u38 38) u106 106),Z2394,Z2394⟩,⟨(R u127 Z3297 127),(R (R (R Z7035 u52 52) u70 70) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4815,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1831,(R (R Z5240 u84 84) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2633 113),Z6007,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7172 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7647,(R u65 Z34 65)⟩,⟨(R Z1256 u17 17),(R (R (R Z4926 u12 12) u76 76) u84 84),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2131 u106 106),Z5547,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3013,(R Z6726 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4158,(R Z7797 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1407,(R (R Z5011 u12 12) u76 76),Z1407,Z1407⟩,⟨(R (R Z2292 u76 76) u106 106),Z5742,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u94 Z3210 94),(R (R Z6886 u70 70) u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4678,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5116,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R Z5816 u38 38),Z2454,Z2454⟩,⟨Z3357,(R (R (R Z7079 u52 52) u85 85) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z768 15),(R Z4850 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R Z5269 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2775 u22 22),Z6155,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3641,(R (R Z7359 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7677,Z88⟩,⟨Z1288,(R (R Z4960 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2149,(R Z5571 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R (R Z6776 u52 52) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4238 u84 84),(R (R Z7825 u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1465,(R (R (R Z5027 u12 12) u38 38) u76 76),Z1465,Z1465⟩,⟨Z2331,(R Z5760 u38 38),Z2331,Z2331⟩,⟨(R u63 Z3247 63),(R Z6961 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4742 u12 12) u38 38) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1761,(R (R Z5158 u38 38) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2510 49),Z5833,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7116 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z917,(R Z4868 u38 38),Z917,Z917⟩,⟨Z1922,(R Z5291 u84 84),Z1922,Z1922⟩,⟨(R u127 Z2847 127),Z6470,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,(R Z7422 u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z139,Z4034,Z7747,Z139⟩,⟨Z1324,(R (R Z4977 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2212,(R Z5636 u106 106),Z2212,Z2212⟩,⟨Z3113,(R Z6827 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u1 Z408 1),Z4502,(R (R Z7843 u52 52) u116 116),(R u1 Z408 1)⟩,⟨(R u94 Z1539 94),(R (R Z5043 u12 12) u76 76),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2358,Z5781,Z2358,Z2358⟩,⟨Z3264,(R (R Z7007 u70 70) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z710,Z4765,Z710,Z710⟩,⟨Z1808,(R Z5216 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z5863,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R (R (R Z7155 u52 52) u104 104) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u18 Z973 18),(R Z4887 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2024 u104 104),(R Z5457 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6563 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3739,(R (R Z7470 u85 85) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R (R Z7602 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4913 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2087,(R Z5533 u38 38),Z2087,Z2087⟩,⟨Z2981,(R (R Z6690 u52 52) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4102 u12 12) u76 76),(R Z7778 u104 104),(R u1 Z199 1)⟩,⟨Z1389,(R (R Z4998 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2250,(R Z5725 u106 106),Z2250,Z2250⟩,⟨(R u127 Z3163 127),Z6870,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,(R Z4622 u106 106),Z484,Z484⟩,⟨(R Z1629 u30 30),(R Z5072 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2398,(R Z5802 u38 38),Z2398,Z2398⟩,⟨Z3316,Z7056,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z750 79),Z4820,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1844 u52 52),(R Z5254 u84 84),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2645 u116 116),(R (R Z6020 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3614,(R Z7306 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3861,Z7651,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1264,(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),Z1264,Z1264⟩,⟨Z2137,(R (R Z5552 u38 38) u106 106),Z2137,Z2137⟩,⟨(R Z3017 u106 106),(R Z6733 u85 85),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4178,(R (R Z7809 u52 52) u116 116),(R u15 Z305 15)⟩,⟨Z1416,(R (R Z5015 u12 12) u76 76),Z1416,Z1416⟩,⟨Z2300,Z5746,Z2300,Z2300⟩,⟨(R u94 Z3219 94),(R Z6896 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4714,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R Z5141 u106 106),Z1712,Z1712⟩,⟨Z2477,(R Z5820 u106 106),Z2477,Z2477⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z793 79),Z4854,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1900,(R Z5273 u84 84),Z1900,Z1900⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6163 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3656,(R Z7378 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,Z7681,(R u1 Z102 1)⟩,⟨(R u18 Z1296 18),(R (R Z4965 u12 12) u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2153,Z5578,Z2153,Z2153⟩,⟨Z3087,(R (R Z6786 u85 85) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z354,(R Z4251 u84 84),(R Z7829 u104 104),Z354⟩,⟨(R u94 Z1480 94),(R (R Z5031 u12 12) u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2341,Z5765,Z2341,Z2341⟩,⟨(R u127 Z3251 127),(R Z6972 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R (R Z4746 u12 12) u76 76),Z671,Z671⟩,⟨Z1770,(R Z5164 u38 38),Z1770,Z1770⟩,⟨(R u49 Z2518 49),Z5837,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7132,Z3458,Z3458⟩⟩,⟨⟨Z936,(R Z4873 u38 38),Z936,Z936⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5297 u84 84) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2855,(R Z6486 u118 118),Z2855,Z2855⟩,⟨Z3703,(R Z7430 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4050 u12 12) u76 76),(R Z7753 u104 104),Z153⟩,⟨(R u94 Z1333 94),(R (R Z4981 u12 12) u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2219,(R Z5665 u106 106),Z2219,Z2219⟩,⟨Z3120,Z6842,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z426 1),(R Z4526 u106 106),(R (R Z7847 u52 52) u116 116),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5047 u12 12) u76 76),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2367,Z5785,Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R (R (R (R Z7019 u52 52) u70 70) u104 104) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4773 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R Z5225 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2546 49),Z5867,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,Z7159,Z3536,Z3536⟩⟩,⟨⟨Z1038,Z4896,Z1038,Z1038⟩,⟨Z2029,Z5471,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z6592 u52 52) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3747,(R (R (R Z7476 u52 52) u85 85) u116 116),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R (R (R Z7615 u52 52) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4917 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2107,Z5537,Z2107,Z2107⟩,⟨Z2990,(R (R (R Z6703 u52 52) u116 116) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4118 u12 12) u76 76),(R (R Z7784 u52 52) u116 116),(R u65 Z233 65)⟩,⟨Z1394,(R (R (R Z5003 u12 12) u38 38) u76 76),Z1394,Z1394⟩,⟨Z2259,(R Z5733 u106 106),Z2259,Z2259⟩,⟨Z3175,(R Z6876 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4642,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5104,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5807 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,Z7064,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),Z4825,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1859,(R Z5260 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2707 49),(R Z6078 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7330 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7665 u118 118),(R u1 Z42 1)⟩,⟨Z1273,(R (R (R Z4934 u12 12) u76 76) u84 84),Z1273,Z1273⟩,⟨Z2141,(R Z5559 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6740,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4199 u84 84),(R (R Z7816 u52 52) u116 116),(R u15 Z320 15)⟩,⟨Z1433,(R (R Z5019 u12 12) u76 76),Z1433,Z1433⟩,⟨Z2317,Z5752,Z2317,Z2317⟩,⟨(R u63 Z3233 63),(R Z6900 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4733 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1736,Z5147,Z1736,Z1736⟩,⟨Z2493,Z5825,Z2493,Z2493⟩,⟨Z3392,(R (R Z7104 u52 52) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4859 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1907,(R (R Z5277 u38 38) u84 84),Z1907,Z1907⟩,⟨(R u63 Z2814 63),(R Z6310 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R (R Z7389 u52 52) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3982 u84 84),(R (R (R Z7685 u52 52) u116 116) u118 118),(R u65 Z116 65)⟩,⟨(R u18 Z1303 18),(R (R Z4969 u12 12) u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2157,Z5585,Z2157,Z2157⟩,⟨(R Z3095 u52 52),(R Z6792 u85 85),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z376 u24 24),Z4406,Z7833,(R Z376 u24 24)⟩,⟨(R u94 Z1527 94),(R (R Z5035 u12 12) u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2345,(R Z5769 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z6978 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4750 u12 12) u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1788,Z5170,Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R Z5846 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7138 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z961,Z4878,Z961,Z961⟩,⟨Z1978,(R Z5307 u84 84),Z1978,Z1978⟩,⟨(R (R Z2881 u24 24) u52 52),Z6546,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3716,(R (R Z7446 u85 85) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4067 u12 12) u76 76),Z7758,(R Z165 u12 12)⟩,⟨Z1355,(R (R Z4985 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2230,Z5709,Z2230,Z2230⟩,⟨Z3124,Z6847,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4546,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R (R Z5051 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2377,(R (R Z5789 u38 38) u106 106),Z2377,Z2377⟩,⟨(R u63 Z3272 63),(R (R (R Z7024 u52 52) u70 70) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4777 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R Z5229 u84 84),Z1818,Z1818⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5883,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3553,Z7163,Z3553,Z3553⟩⟩,⟨⟨Z1129,Z4900,Z1129,Z1129⟩,⟨Z2038,Z5487,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R (R Z6642 u52 52) u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3759,(R (R (R Z7483 u52 52) u85 85) u116 116),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7571 u104 104),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),(R (R Z4906 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2049,Z5499,Z2049,Z2049⟩,⟨Z2961,(R (R Z6664 u52 52) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4082 u12 12) u76 76),Z7765,(R (R Z188 u76 76) u84 84)⟩,⟨Z1370,(R (R Z4990 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2241,Z5715,Z2241,Z2241⟩,⟨(R u63 Z3139 63),(R (R Z6860 u52 52) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4578,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5056 u12 12) u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2388,(R Z5795 u38 38),Z2388,Z2388⟩,⟨(R u127 Z3293 127),(R (R (R Z7031 u52 52) u70 70) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4802,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1825,(R Z5235 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2609 49),(R (R Z5943 u52 52) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R (R Z7631 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z1236,(R (R (R Z4923 u12 12) u76 76) u84 84),Z1236,Z1236⟩,⟨Z2125,Z5543,Z2125,Z2125⟩,⟨Z3004,(R Z6719 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R Z268 u22 22),Z4142,(R Z7792 u118 118),(R Z268 u22 22)⟩,⟨Z1401,(R (R Z5008 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2285,Z5738,Z2285,Z2285⟩,⟨(R Z3200 u30 30),(R (R (R Z6881 u52 52) u116 116) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4662 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5111,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5813 u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7070 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),Z4838,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5265 u84 84),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6130,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3635,(R Z7341 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7673,(R u65 Z65 65)⟩,⟨Z1285,(R (R Z4955 u12 12) u76 76),Z1285,Z1285⟩,⟨Z2146,(R Z5567 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R (R Z6745 u52 52) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4222 u84 84),(R Z7822 u104 104),(R u79 Z340 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5024 u12 12) u38 38) u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2328,(R Z5757 u38 38),Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R (R Z6933 u70 70) u85 85),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4739 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1757,Z5153,Z1757,Z1757⟩,⟨(R Z2504 u104 104),Z5830,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3417,Z7113,Z3417,Z3417⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4865,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1918,(R (R Z5285 u84 84) u106 106),Z1918,Z1918⟩,⟨(R u127 Z2840 127),(R (R Z6439 u52 52) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R Z7397 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4014 u38 38),Z7740,(R u65 Z128 65)⟩,⟨Z1318,(R (R Z4974 u12 12) u76 76),Z1318,Z1318⟩,⟨Z2193,(R Z5610 u106 106),Z2193,Z2193⟩,⟨Z3107,Z6823,Z3107,Z3107⟩⟩,⟨⟨(R u88 Z396 88),Z4470,(R (R (R Z7840 u52 52) u116 116) u118 118),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2352,Z5774,Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R (R (R Z6998 u52 52) u70 70) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R Z4761 u106 106),Z704,Z704⟩,⟨Z1798,Z5187,Z1798,Z1798⟩,⟨(R u113 Z2533 113),Z5853,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7152 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z967 u84 84),(R Z4884 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,(R Z5436 u106 106),Z2016,Z2016⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z6559 u52 52) u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3735,(R (R (R Z7465 u52 52) u85 85) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3813,(R Z7576 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨Z1174,(R (R Z4910 u12 12) u76 76),Z1174,Z1174⟩,⟨(R Z2056 u38 38),Z5521,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2977,(R (R Z6679 u52 52) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4094 u12 12) u76 76) u106 106),(R Z7769 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1381,(R (R Z4994 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2245,(R Z5719 u38 38),Z2245,Z2245⟩,⟨(R u127 Z3153 127),(R (R (R Z6866 u52 52) u104 104) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,(R Z4602 u38 38),Z478,Z478⟩,⟨Z1606,(R Z5065 u84 84),Z1606,Z1606⟩,⟨(R Z2395 u106 106),(R (R Z5799 u38 38) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3298 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4816,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1833,(R Z5246 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2634 113),Z6011,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R Z7294 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z7648,Z35⟩,⟨(R Z1259 u17 17),(R (R (R Z4927 u12 12) u76 76) u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2133 u106 106),Z5548,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3014 u106 106),(R (R (R Z6728 u52 52) u70 70) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4162 u106 106),(R Z7799 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1409,(R (R (R Z5012 u12 12) u38 38) u76 76),Z1409,Z1409⟩,⟨(R Z2293 u76 76),Z5743,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u94 Z3213 94),(R Z6889 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4694,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5127,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2465,(R Z5817 u106 106),Z2465,Z2465⟩,⟨Z3359,(R Z7081 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z786 79),Z4851,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R Z5270 u84 84) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6158 u52 52) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3642,(R (R Z7367 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,Z7678,(R u1 Z90 1)⟩,⟨(R u18 Z1290 18),(R (R Z4962 u12 12) u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2150,Z5573,Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z6777 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4242 u84 84),(R Z7826 u104 104),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z5028 u12 12) u38 38) u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2338,(R Z5761 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4743 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),(R Z5160 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2511 49),Z5834,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩,⟨⟨Z922,(R (R Z4869 u38 38) u106 106),Z922,Z922⟩,⟨Z1923,(R (R Z5294 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6478,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z7424 u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4038,(R Z7749 u104 104),Z141⟩,⟨(R u94 Z1326 94),(R (R Z4978 u12 12) u76 76),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2214,(R Z5656 u106 106),Z2214,Z2214⟩,⟨Z3116,Z6828,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z414 1),Z4506,(R Z7844 u118 118),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5044 u12 12) u76 76),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2360,Z5782,Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R (R (R Z7013 u52 52) u70 70) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4766,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1809,(R Z5222 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z5864,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3512,(R (R Z7156 u104 104) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z978,(R Z4888 u106 106),Z978,Z978⟩,⟨(R Z2025 u104 104),Z5461,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),Z6566,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3741,(R (R (R (R Z7471 u52 52) u85 85) u104 104) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7604,(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2089,Z5534,Z2089,Z2089⟩,⟨Z2984,(R (R Z6691 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4106 u12 12) u76 76),(R (R (R Z7779 u52 52) u104 104) u116 116),(R u1 Z200 1)⟩,⟨Z1390,(R (R Z4999 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2253,Z5728,Z2253,Z2253⟩,⟨(R u127 Z3164 127),(R (R Z6871 u52 52) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,Z4630,Z502,Z502⟩,⟨(R (R Z1630 u24 24) u30 30),Z5088,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2399 u106 106),(R Z5803 u38 38),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4821,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1846,(R Z5256 u84 84),Z1846,Z1846⟩,⟨Z2700,(R Z6030 u70 70),Z2700,Z2700⟩,⟨Z3615,Z7320,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R (R Z7657 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z1265,(R (R (R Z4931 u12 12) u76 76) u84 84),Z1265,Z1265⟩,⟨Z2138,(R Z5555 u38 38),Z2138,Z2138⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4182,(R Z7810 u118 118),(R u15 Z308 15)⟩,⟨Z1421,(R (R Z5016 u12 12) u76 76),Z1421,Z1421⟩,⟨Z2303,Z5747,Z2303,Z2303⟩,⟨(R u94 Z3222 94),(R Z6897 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z562 u76 76),Z4718,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1733 u38 38),Z5143,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2478,(R Z5821 u106 106),Z2478,Z2478⟩,⟨Z3376,(R Z7100 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1901,(R Z5274 u84 84),Z1901,Z1901⟩,⟨Z2806,(R (R Z6282 u52 52) u116 116),Z2806,Z2806⟩,⟨Z3661,(R (R (R Z7380 u52 52) u104 104) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R (R Z7682 u52 52) u116 116),(R u1 Z104 1)⟩,⟨(R u18 Z1297 18),(R (R Z4966 u12 12) u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2154,Z5580,Z2154,Z2154⟩,⟨(R Z3092 u52 52),(R Z6788 u85 85),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z357,Z4370,(R (R (R (R Z7830 u52 52) u104 104) u116 116) u118 118),Z357⟩,⟨(R u94 Z1483 94),(R (R Z5032 u12 12) u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2342,Z5766,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R Z6975 u70 70) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R (R Z4747 u12 12) u76 76),Z676,Z676⟩,⟨Z1785,(R Z5165 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2521 49),(R Z5839 u106 106),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3460,Z7133,Z3460,Z3460⟩⟩,⟨⟨(R Z939 u17 17),(R Z4874 u38 38),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5299 u84 84),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2859,Z6489,Z2859,Z2859⟩,⟨Z3704,(R (R (R Z7431 u52 52) u85 85) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4054 u12 12) u76 76) u84 84),Z7754,Z160⟩,⟨(R Z1338 u82 82),(R (R (R Z4982 u12 12) u38 38) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2223,(R Z5680 u106 106),Z2223,Z2223⟩,⟨(R Z3121 u116 116),Z6843,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4535,(R (R (R Z7849 u52 52) u116 116) u118 118),(R u65 Z434 65)⟩,⟨(R u94 Z1545 94),(R (R Z5048 u12 12) u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2369 u38 38),Z5786,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3269 63),(R (R Z7021 u70 70) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4774 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,(R (R Z5226 u38 38) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2547 49),Z5869,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,(R (R Z7160 u52 52) u116 116),Z3539,Z3539⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z4897,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2035,(R Z5473 u38 38),Z2035,Z2035⟩,⟨(R u113 Z2943 113),(R (R Z6618 u52 52) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3749,(R Z7479 u85 85),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z7616 u104 104) u118 118),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4918 u12 12) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2108,Z5538,Z2108,Z2108⟩,⟨Z2992,(R (R Z6706 u52 52) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),(R Z4122 u84 84),Z7787,(R u65 Z238 65)⟩,⟨Z1395,(R (R Z5004 u12 12) u76 76),Z1395,Z1395⟩,⟨(R Z2268 u12 12),(R Z5734 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3177,Z6877,Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4646,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5105,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5808 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R (R Z7065 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),Z4826,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5261 u84 84) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2713 49),(R (R (R Z6090 u52 52) u70 70) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3619,Z7331,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3873,(R Z7667 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1274,(R (R (R Z4935 u12 12) u76 76) u84 84),Z1274,Z1274⟩,⟨Z2142,Z5561,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6741 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4210 u84 84),(R Z7818 u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5020 u12 12) u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2318,(R Z5753 u38 38),Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z6919 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R Z5148 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2496,Z5826,Z2496,Z2496⟩,⟨Z3395,(R Z7105 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u18 Z878 18),Z4860,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1911,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R (R Z6338 u52 52) u85 85) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R Z7390 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R (R Z7686 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R u18 Z1308 18),(R (R (R Z4970 u12 12) u38 38) u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2158,Z5588,Z2158,Z2158⟩,⟨(R Z3096 u52 52),(R (R Z6815 u52 52) u116 116),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R Z377 u24 24),Z4422,(R Z7835 u118 118),(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2347,(R Z5770 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R (R Z6979 u52 52) u70 70) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4751 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1789,Z5171,Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R Z5847 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R (R Z7142 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z963,Z4879,Z963,Z963⟩,⟨Z2001,(R Z5309 u84 84),Z2001,Z2001⟩,⟨(R (R Z2882 u24 24) u52 52),Z6547,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3718,(R (R (R Z7450 u52 52) u85 85) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4070 u12 12) u76 76),Z7759,(R Z166 u12 12)⟩,⟨Z1356,(R (R Z4986 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2236,(R Z5710 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3125 63),(R Z6849 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5052 u12 12) u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2378,(R Z5791 u38 38),Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R Z7026 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4778 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1819,(R Z5230 u84 84),Z1819,Z1819⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5903,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3555,(R (R Z7164 u52 52) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z1141,Z4901,Z1141,Z1141⟩,⟨Z2039,(R Z5488 u106 106),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R (R Z6643 u52 52) u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3760,(R (R Z7484 u85 85) u118 118),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,Z7573,(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R (R Z4907 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2050,Z5505,Z2050,Z2050⟩,⟨Z2965,(R Z6667 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4086 u12 12) u38 38) u76 76),(R (R (R Z7766 u52 52) u116 116) u118 118),(R Z189 u76 76)⟩,⟨Z1371,(R (R Z4991 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2242,Z5716,Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R Z6863 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4590 u38 38),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5062 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2389,(R (R Z5796 u38 38) u106 106),Z2389,Z2389⟩,⟨(R u127 Z3295 127),(R Z7033 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4803,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,(R Z5236 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z5991,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R (R Z7170 u52 52) u116 116) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R Z7645 u104 104),(R u65 Z31 65)⟩,⟨Z1241,(R (R (R Z4924 u12 12) u76 76) u84 84),Z1241,Z1241⟩,⟨Z2128,(R Z5544 u106 106),Z2128,Z2128⟩,⟨Z3006,(R Z6721 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4146,(R (R (R Z7794 u52 52) u116 116) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1403,(R (R Z5009 u12 12) u76 76),Z1403,Z1403⟩,⟨(R (R Z2290 u76 76) u106 106),Z5740,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z6882 u52 52) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4666 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5112,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5814 u38 38),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3342,(R Z7074 u85 85),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5267 u84 84),Z1871,Z1871⟩,⟨Z2755,Z6147,Z2755,Z2755⟩,⟨Z3637,Z7342,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,Z7674,(R u65 Z70 65)⟩,⟨Z1286,(R (R (R Z4957 u12 12) u38 38) u76 76),Z1286,Z1286⟩,⟨Z2147,(R Z5568 u106 106),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6746 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4226 u84 84) u106 106),(R Z7823 u104 104),(R u79 Z341 79)⟩,⟨Z1447,(R (R (R Z5025 u12 12) u38 38) u76 76),Z1447,Z1447⟩,⟨Z2329,(R Z5758 u38 38),Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R (R (R (R Z6943 u52 52) u70 70) u85 85) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4740 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1759 u106 106),Z5154,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2505 u104 104),Z5831,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3418,Z7114,Z3418,Z3418⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4866,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1919,(R Z5288 u84 84),Z1919,Z1919⟩,⟨(R u127 Z2841 127),(R (R Z6440 u52 52) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R Z7416 u85 85) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R Z7741 u104 104),(R u65 Z129 65)⟩,⟨(R u94 Z1320 94),(R (R Z4975 u12 12) u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2210,(R Z5625 u106 106),Z2210,Z2210⟩,⟨Z3109,Z6825,Z3109,Z3109⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4486 u106 106),(R (R Z7841 u52 52) u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1536 94),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2354,Z5775,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7000 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4762,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1799,Z5190,Z1799,Z1799⟩,⟨(R u113 Z2534 113),Z5855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7153 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z969,(R Z4885 u106 106),Z969,Z969⟩,⟨Z2019,Z5444,Z2019,Z2019⟩,⟨Z2912,(R (R Z6560 u52 52) u116 116),Z2912,Z2912⟩,⟨Z3737,(R (R Z7468 u85 85) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R (R Z7594 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),(R (R Z4911 u12 12) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨Z2978,(R (R Z6680 u52 52) u116 116),Z2978,Z2978⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4098 u12 12) u76 76),(R (R Z7773 u52 52) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1382,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1382,Z1382⟩,⟨Z2247,(R Z5721 u38 38),Z2247,Z2247⟩,⟨(R u127 Z3154 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4606 u38 38),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5066 u84 84) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2396 u106 106),(R (R Z5800 u38 38) u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3299 127),(R Z7053 u85 85),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4818,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1836,(R Z5247 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2635 113),(R (R Z6018 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7295 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R (R Z7649 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R Z1260 u17 17),(R (R (R (R Z4928 u12 12) u38 38) u76 76) u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2134 u106 106),Z5550,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3015 u106 106),(R (R Z6729 u70 70) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z300,Z4170,(R (R (R Z7800 u52 52) u104 104) u116 116),Z300⟩,⟨Z1412,(R (R Z5013 u12 12) u76 76),Z1412,Z1412⟩,⟨(R (R Z2294 u76 76) u106 106),Z5744,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3215,(R Z6891 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,(R Z5818 u106 106),Z2475,Z2475⟩,⟨Z3372,Z7095,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R Z4852 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,(R Z5271 u84 84),Z1897,Z1897⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6159 u52 52) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3644,Z7371,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R (R Z7679 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1291,(R (R Z4963 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2151,Z5576,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z6780 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,(R Z4246 u84 84),(R (R (R Z7827 u52 52) u104 104) u116 116),Z349⟩,⟨(R Z1471 u30 30),(R (R (R Z5029 u12 12) u76 76) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,Z5763,Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R (R (R Z6968 u52 52) u70 70) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),(R Z5161 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2514 49),Z5835,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,(R Z7130 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z924,(R Z4871 u38 38),Z924,Z924⟩,⟨Z1955,(R (R Z5295 u84 84) u106 106),Z1955,Z1955⟩,⟨(R u127 Z2850 127),(R (R Z6482 u52 52) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R Z7426 u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z147,Z4042,(R Z7750 u104 104),Z147⟩,⟨(R u94 Z1327 94),(R (R Z4979 u12 12) u76 76),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2217,Z5658,Z2217,Z2217⟩,⟨(R Z3118 u116 116),Z6839,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4515,Z7845,(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5045 u12 12) u76 76),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2361,Z5783,Z2361,Z2361⟩,⟨(R u63 Z3266 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4767,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1810,(R Z5223 u84 84),Z1810,Z1810⟩,⟨(R u113 Z2540 113),Z5865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R Z7157 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u18 Z984 18),Z4894,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2027 u104 104),(R Z5464 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),Z6583,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3742,(R (R Z7473 u85 85) u104 104),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7613 u104 104),(R u65 Z23 65)⟩,⟨(R u88 Z1216 88),(R (R Z4915 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2090,(R Z5535 u106 106),Z2090,Z2090⟩,⟨Z2987,(R (R Z6692 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4110 u12 12) u76 76),(R (R Z7780 u104 104) u118 118),(R u1 Z201 1)⟩,⟨Z1392,(R (R Z5000 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2254,Z5729,Z2254,Z2254⟩,⟨(R u127 Z3165 127),Z6873,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4634,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5091,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2400 u106 106),(R Z5805 u38 38),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3318,(R Z7061 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),Z4822,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1848,(R Z5258 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2701 49),(R Z6054 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3616,Z7328,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7658 u118 118),(R u1 Z40 1)⟩,⟨Z1268,(R (R (R Z4932 u12 12) u76 76) u84 84),Z1268,Z1268⟩,⟨Z2139,(R Z5556 u38 38),Z2139,Z2139⟩,⟨(R u63 Z3019 63),Z6736,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4186,(R (R Z7812 u52 52) u116 116),(R u15 Z309 15)⟩,⟨Z1424,(R (R Z5017 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2304,Z5749,Z2304,Z2304⟩,⟨(R Z3224 u118 118),(R (R (R Z6898 u52 52) u70 70) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z618,Z4726,Z618,Z618⟩,⟨(R Z1734 u38 38),Z5144,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2479,(R Z5822 u106 106),Z2479,Z2479⟩,⟨Z3378,Z7101,Z3378,Z3378⟩⟩,⟨⟨(R Z810 u76 76),Z4856,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1905,(R Z5275 u84 84),Z1905,Z1905⟩,⟨(R u63 Z2808 63),(R (R Z6283 u52 52) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R (R Z7385 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z113,(R (R Z3974 u12 12) u76 76),(R Z7683 u118 118),Z113⟩,⟨Z1298,(R (R Z4967 u12 12) u76 76),Z1298,Z1298⟩,⟨Z2155,Z5581,Z2155,Z2155⟩,⟨(R Z3093 u52 52),(R Z6789 u85 85),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z366,Z4378,(R (R (R Z7831 u52 52) u104 104) u116 116),Z366⟩,⟨Z1492,(R (R Z5033 u12 12) u76 76),Z1492,Z1492⟩,⟨Z2343,Z5767,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6976 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,(R (R Z4748 u12 12) u76 76),Z682,Z682⟩,⟨Z1786,Z5168,Z1786,Z1786⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5843 u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3465,(R (R Z7134 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z941 u17 17),(R Z4875 u38 38),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5303 u84 84),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2862,Z6490,Z2862,Z2862⟩,⟨Z3706,(R (R Z7432 u85 85) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4062 u12 12) u76 76),Z7755,(R Z163 u12 12)⟩,⟨Z1341,(R (R Z4983 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2224,(R Z5689 u106 106),Z2224,Z2224⟩,⟨(R Z3122 u116 116),(R (R Z6845 u52 52) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4538,(R (R Z7850 u52 52) u116 116),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5049 u12 12) u76 76),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2372 u38 38),Z5787,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3270 63),(R Z7022 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4775 u38 38) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5227 u84 84),Z1815,Z1815⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5870,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3540,(R Z7161 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z4898,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2036,(R Z5477 u38 38),Z2036,Z2036⟩,⟨(R u113 Z2946 113),(R (R Z6619 u52 52) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3756,(R (R (R Z7480 u52 52) u85 85) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R Z7617 u104 104),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4919 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2109,Z5539,Z2109,Z2109⟩,⟨Z2995,(R (R Z6707 u52 52) u116 116),Z2995,Z2995⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4123 u84 84),(R (R Z7788 u52 52) u116 116),(R (R Z244 u70 70) u85 85)⟩,⟨Z1396,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1396,Z1396⟩,⟨Z2273,(R Z5735 u106 106),Z2273,Z2273⟩,⟨Z3188,(R (R Z6878 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R Z510 u106 106),(R Z4654 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u88 Z1649 88),Z5107,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5810 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7066 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z758,Z4834,Z758,Z758⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5262 u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),(R (R (R Z6091 u52 52) u70 70) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7333,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R (R (R Z7670 u52 52) u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z1277,(R (R (R Z4936 u12 12) u76 76) u84 84),Z1277,Z1277⟩,⟨Z2143,Z5562,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6742,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4211 u84 84),(R Z7819 u104 104),(R u79 Z331 79)⟩,⟨(R Z1442 u84 84),(R (R (R Z5021 u12 12) u38 38) u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2319,(R (R Z5754 u38 38) u106 106),Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6920 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4736 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1750,Z5149,Z1750,Z1750⟩,⟨(R Z2501 u104 104),Z5827,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,Z7108,Z3397,Z3397⟩⟩,⟨⟨(R u18 Z879 18),(R Z4861 u106 106),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1912,(R (R Z5281 u38 38) u84 84),Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R (R (R Z6339 u52 52) u85 85) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,(R (R Z7392 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R Z7687 u118 118),(R u65 Z118 65)⟩,⟨(R Z1311 u30 30),(R (R Z4971 u12 12) u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2189,(R Z5601 u106 106),Z2189,Z2189⟩,⟨(R Z3097 u52 52),(R Z6816 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z378 u24 24),Z4426,Z7836,(R Z378 u24 24)⟩,⟨(R u94 Z1530 94),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2348,(R Z5771 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4754,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1791,(R Z5174 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2529 113),(R Z5849 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,(R Z7143 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z964 u84 84),Z4880,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2002,(R Z5312 u84 84),Z2002,Z2002⟩,⟨(R Z2883 u24 24),Z6551,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3719,(R (R (R Z7458 u52 52) u85 85) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4074 u12 12) u76 76),(R (R Z7760 u52 52) u116 116),(R Z167 u12 12)⟩,⟨Z1364,(R (R Z4987 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2237,Z5712,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R (R Z6853 u52 52) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4554 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5053 u12 12) u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2382,(R Z5792 u38 38),Z2382,Z2382⟩,⟨(R u63 Z3274 63),(R Z7027 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4780 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1820,(R Z5231 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2575 113),Z5907,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,Z7166,Z3561,Z3561⟩⟩,⟨⟨Z1142,Z4902,Z1142,Z1142⟩,⟨Z2040,(R Z5489 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R (R Z6644 u52 52) u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3761,(R (R (R (R Z7486 u52 52) u85 85) u116 116) u118 118),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38439 ok38439)
