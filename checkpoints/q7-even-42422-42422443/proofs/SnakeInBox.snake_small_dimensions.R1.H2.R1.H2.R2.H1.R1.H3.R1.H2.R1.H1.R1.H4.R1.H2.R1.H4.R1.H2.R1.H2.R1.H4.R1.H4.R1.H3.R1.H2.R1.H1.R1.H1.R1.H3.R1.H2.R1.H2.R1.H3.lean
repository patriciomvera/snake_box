import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s24942 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359103) (lf 8707854102468317904964) (lf 155655)) (node (lf 129754989961386) (lf 8043645201829859950636) (lf 129754989961386) (lf 129754989961386)) (node (lf 120410953392339) (lf 1062972120894373958) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 846770192460890148) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 12953526455) (lf 1008911876090331200) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 1098969576328445960) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 129749620555812) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 127556167467016) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 76971719819276) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 108864268189756) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 963856087936237596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921925) (lf 1004418177033715754) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 909808493555646484) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 936846584934170674) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 878304192388087836) (lf 9002956974950468698186) (lf 1597587)) (node (lf 133603213631667) (lf 9150566939844758159404) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 122610311200856) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 16375513124) (lf 16712114389) (lf 16712114389))) (node (node (lf 13959807116) (lf 1008913530592428078) (lf 13959807116) (lf 13959807116)) (node (lf 103916399648923) (lf 1117012562409111628) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 891810587452260360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443482301) (lf 7231925408891845099558) (lf 16443482301) (lf 16443482301))) (node (node (lf 51129237020685) (lf 131954482479180) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 1004418175020449804) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 9395961868) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 129755660517446) (lf 3391773) (lf 3391773))) (node (node (lf 8486322021408760414342) (lf 6862963506918730334248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 14765514844) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 7305712375291212873748) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227987) (lf 7453367412465659838520) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 774711497837576227) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 1080969471201902644) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319301) (lf 1098955282677071880) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 1044936275599491108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504365) (lf 8855446081551400173658) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977949) (lf 909835981346619400) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 127554758180906) (lf 2105591) (lf 2105591))) (node (node (lf 990878240020267148) (lf 1117010366271782998) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270597) (lf 990873288258060308) (lf 5973270597) (lf 5973270597)) (node (lf 7047274535) (lf 9002857861673805905932) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 134155988795496) (lf 3326247) (lf 3326247))) (node (node (lf 127555698237606) (lf 1116985074618105896) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 1004413779926663224) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 8117459186528457113620) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 8560172059089269456956) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624254603) (lf 1080956280485314600) (lf 13624254603) (lf 13624254603)) (node (lf 135801968320663) (lf 1117015860944044084) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 101158828146696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 108857557303332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237139) (lf 927843788759089210) (lf 1237139) (lf 1237139)) (node (lf 516155) (lf 105015708942344) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 1099008059235991560) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 114361155321906) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 9150359765465805717532) (lf 1564815) (lf 1564815)) (node (lf 5973352457) (lf 122609640030244) (lf 5973352457) (lf 5973352457)) (node (lf 7584161833) (lf 8117477196528920117260) (lf 7584161833) (lf 7584161833)) (node (lf 3522875) (lf 882803389405626418) (lf 3522875) (lf 3522875))) (node (node (lf 24741897609229) (lf 819749693805723692) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1004417079266902084) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 1098959680724205588) (lf 132507057856721) (lf 132507057856721)) (node (lf 3506545) (lf 9002902928456405270596) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 8707773038774536716358) (lf 1138821)) (node (lf 25841409253391) (lf 954857684640301100) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 1004423676739420234) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 945849385739436068) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 95668450787374) (lf 5301985295) (lf 5301985295)) (node (lf 12953526441) (lf 954876376337989708) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961290) (lf 12348489736) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846332125) (lf 1099005860212703268) (lf 16846332125) (lf 16846332125))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 134153237331976) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 9002758782482003574796) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 127555966140476) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 1116978477548535836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 12819333180) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 1098959680723779604) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 945853784188928050) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 107212853313564) (lf 8707854105766852788298) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 954858784151928878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672078421) (lf 129757338239064) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147479) (lf 891810587452260388) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 102265520603188) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 8265123242996786741326) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 1044932977064558600) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058959936684220) (lf 7748515307749944885286) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6912860231) (lf 1062926485121916940) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 134149814779916) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 129755928952906) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 7822194198753371848744) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 15839256684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 801722103438393364) (lf 16175177901) (lf 16175177901)) (node (lf 3424597) (lf 7674737348549831868472) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 92369915904040) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 123151745384500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 9932275720) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 103359999082532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 100066497495094) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977629) (lf 107764958093380) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305045) (lf 111056580591624) (lf 15101305045) (lf 15101305045)) (node (lf 2056439) (lf 9002839863767970807850) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 7047094343) (lf 1099000914557960212) (lf 7047094343) (lf 7047094343)) (node (lf 15638257831) (lf 7748515293456293724172) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 7305739413381651562546) (lf 3391789) (lf 3391789))) (node (node (lf 90068884532266470469812234) (lf 954855485617045544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 1004410481660166204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 7748542319452104507412) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 7748524327043827548220) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624369291) (lf 107213926858796) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 1008906378532192310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 111055640756232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 1098987168514752548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 122608700391432) (lf 1564859) (lf 1564859)) (node (lf 106389051217826615441096736) (lf 9002677717688710758412) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969217) (lf 129754318340146) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 864776894657495068) (lf 6509830173) (lf 6509830173)) (node (lf 12101532535098593296392) (lf 134155384815652) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136905372803301) (lf 8707809035685718540300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440961) (lf 7748524321546269409330) (lf 3440961) (lf 3440961))) (node (node (lf 59926403964941) (lf 1008900880973856812) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079633) (lf 990899676537126980) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837160) (lf 765703198936973348) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3309941) (lf 8117477227315245695044) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138823) (lf 878296495806578716) (lf 1044943972181147718) (lf 1138823)) (node (lf 131403384971431) (lf 1116987273641558060) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 122609505861712) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 12616957988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1695887) (lf 878307492130979886) (lf 1695887) (lf 1695887)) (node (lf 1116998273120780456) (lf 981901273039798348) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733439179) (lf 13959299080) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846135485) (lf 101166210285606) (lf 16846135485) (lf 16846135485))) (node (node (lf 12550627475) (lf 1116999922857476160) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 122604942032908) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7674611223571009454092) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 114362363281476) (lf 3293449) (lf 3293449))) (node (node (lf 100616656707719) (lf 9150539909450900865052) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688525) (lf 14966882372) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 108861583835156) (lf 16846250155) (lf 16846250155)) (node (lf 3457357) (lf 990889780731117618) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 963877533110681628) (lf 1062977062656868440) (lf 2483134469)) (node (lf 33538661834773) (lf 1008906378532012084) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610133) (lf 1099008066416705644) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130791) (lf 97862440861732) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 116559171977268) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 9150548947436481200212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398229021) (lf 1098979471933243400) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 990883183661350950) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 981901280086278228) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1004400583371014164) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 7305739392490930634764) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 134154512400466) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 8855211866882985787432) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 1004406082942500914) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 7748479269057321205780) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 1044936275599753272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 891803995751956615) (lf 878307491728326696) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93696104730989123407855638) (lf 963886874261880884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 81369766199304) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950812216) (lf 891820483057057828) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 981891933365026870) (lf 10537312403) (lf 10537312403)) (node (lf 103916399599773) (lf 122605478772744) (lf 103916399599773) (lf 103916399599773)) (node (lf 1008927827197329564) (lf 114355115524104) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023663) (lf 7453367404769078444074) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047012361) (lf 1826852) (lf 7047012361) (lf 7047012361)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 7231970451485188653106) (lf 3375413) (lf 3375413))) (node (node (lf 102816082649227) (lf 8265096200508301541416) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 122608163684412) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 936830092259754004) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3244397) (lf 1044938474623008828) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42333143932939) (lf 878307491996762156) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524279136309) (lf 8265006138411358617658) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401685) (lf 129749620129800) (lf 5973401685) (lf 5973401685)) (node (lf 8255266875) (lf 1062960569982205988) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 111063492804616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709958095056) (lf 801717702841630732) (lf 123709958095056) (lf 123709958095056)) (node (lf 2105569) (lf 111063023042616) (lf 2105569) (lf 2105569))) (node (node (lf 352291) (lf 7084369465202851627036) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 1004413778718703654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063144) (lf 8707854071681992327180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 9002902918560800620594) (lf 3547567) (lf 3547567))) (node (node (lf 59927477723149) (lf 9150404810258172526636) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026200147) (lf 1062972120760156228) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011597586640) (lf 882796790993436708) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3408249) (lf 8707800059272789360708) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204363) (lf 107212853116956) (lf 9003056051943247773766) (lf 1204363)) (node (lf 1071961176664260750) (lf 9150539918246993887276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 1062964968028889170) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918087123332661300) (lf 720932) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 13892968591) (lf 963865988708352046) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 981902372551442508) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 15838576648) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248919741) (lf 11140792358) (lf 17248919741) (lf 17248919741))) (node (node (lf 8043618171440365453450) (lf 119859854393420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943859833552900) (lf 1004400582834143244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 101164465455116) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 14966980688) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722712141) (lf 134150351650836) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457359) (lf 9003001997752602951730) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 1008913529384468508) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412501) (lf 1116994970222805044) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 891789696731021320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880247) (lf 1098976173398310948) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 123158389325876) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 8265123247394833252438) (lf 1548349) (lf 1548349)) (node (lf 51132995575837) (lf 1098981670956531720) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007679) (lf 107763548586026) (lf 1007679) (lf 1007679))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 1004410478975811604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676933) (lf 7305757406889440149516) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 16375513176) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999369) (lf 92364077432872) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 122607492595762) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 8117450179329202356244) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 7453367414664683094076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033517067) (lf 963877533915988008) (lf 5033517067) (lf 5033517067)) (node (lf 101717107859607) (lf 1008923970718318644) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 91262015537160) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 990899676335603748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295408773) (lf 1116999922186387510) (lf 14295408773) (lf 14295408773)) (node (lf 12953559197) (lf 1564680) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 129749620555784) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1062942977796276266) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 774704901304713244) (lf 1826971) (lf 1826971)) (node (lf 7047159877) (lf 122608163455012) (lf 7047159877) (lf 7047159877)) (node (lf 8121032807) (lf 9002902897670079692812) (lf 8121032807) (lf 8121032807)) (node (lf 3506487) (lf 7305793456577180106802) (lf 3506487) (lf 3506487))) (node (node (lf 8633913990596238000266) (lf 9150593959243499175976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223439) (lf 891820484734795844) (lf 6510223439) (lf 6510223439)) (node (lf 132507192107241) (lf 8117513229723985657876) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375473) (lf 9003074060844199149628) (lf 3375473) (lf 3375473)))) (node (node (node (lf 81000834017453136196747268) (lf 963864889196724268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737953542185) (lf 8265105217603160948794) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901719) (lf 846767993437601800) (lf 8120901719) (lf 8120901719)) (node (lf 2056411) (lf 1062964968028782628) (lf 2056411) (lf 2056411))) (node (node (lf 12349259924) (lf 107215269232704) (lf 12349259924) (lf 12349259924)) (node (lf 141300197728441) (lf 122609640030216) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 891789696731217932) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 127555697705016) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 7600923335263932383260) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 14966669354) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621449384) (lf 801722100888141844) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3260741) (lf 8117477217419641045042) (lf 3260741) (lf 3260741))) (node (node (lf 103915460059277) (lf 864785691555921964) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020456222141603906) (lf 122608834773062) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 1062940778772611108) (lf 7718199347) (lf 7718199347)) (node (lf 3539321) (lf 9002956971651933814852) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 9003002007648207601732) (lf 155659)) (node (lf 129753983303820) (lf 8265006130714777223212) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605092925651) (lf 1099000917913403462) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 882798990016725028) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 1080958479508570156) (lf 11611119757) (lf 11611119757)) (node (lf 12416639145) (lf 1116998268757835840) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 11408850952) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 134148203937828) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 963877535526600768) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 127550328922120) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1062926485121433612) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 111063291478076) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 981870486714155036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132727140427) (lf 1004423674591936554) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040960235) (lf 936830091722522644) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 8117504239017405317170) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 864780749122306076) (lf 1062960569982320714) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 9150593961442522431532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 127556167467096) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 828760191729549348) (lf 16443547861) (lf 16443547861))) (node (node (lf 1704078) (lf 1080959579020197934) (lf 1704078) (lf 1704078)) (node (lf 103916399583387) (lf 1080987063388209228) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 909824986230177800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 15906611389) (lf 8560118003799113007142) (lf 15906611389) (lf 15906611389))) (node (node (lf 51131384569877) (lf 136352529055820) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026937276495052932) (lf 76972190007308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 120955675049996) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 114362765934666) (lf 3440925) (lf 3440925))) (node (node (lf 8486322024707295297670) (lf 7084324435803647606824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 14967079004) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429720636300764741676) (lf 7453286327881157722132) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3277139) (lf 7748515317645549535288) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 774711505823563816) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299813) (lf 1116998268757737524) (lf 64325524299813) (lf 64325524299813)) (node (lf 117112149942421) (lf 81366276538376) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 1062950674377408548) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 878304194132918326) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 9150593986731289870426) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853205) (lf 108857557303304) (lf 14832853205) (lf 14832853205)) (node (lf 2105583) (lf 129753781469226) (lf 2105583) (lf 2105583))) (node (node (lf 990895282651873428) (lf 1117010368419266646) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047012421) (lf 1004423673115541524) (lf 7047012421) (lf 7047012421)) (node (lf 16040927463) (lf 7305793435686459179020) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411))) (node (node (lf 15570763945) (lf 7084369471799921393704) (lf 15570763945) (lf 15570763945)) (node (lf 113813078204559) (lf 122607895248952) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 8560181044298291658772) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 8707746011679214305340) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476787339) (lf 1116999921246863400) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 1117024657037197364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 103358119837704) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 990900775847247908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237127) (lf 954865386523361338) (lf 1237127) (lf 1237127)) (node (lf 516151) (lf 122608163454984) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 115460666966066) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 7084333436405832597532) (lf 1826959) (lf 1826959)) (node (lf 7047094281) (lf 14965997604) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 8707773006888699510796) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 8117450195821876772914) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964965) (lf 837764092583641132) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 1004418178778546244) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347153) (lf 8707908119275567382548) (lf 141303419347153) (lf 141303419347153)) (node (lf 3539313) (lf 7674755369545411149892) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 107215269134371) (lf 9002920943954426413126) (lf 1204357)) (node (lf 61026049810471) (lf 963864884029259820) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 1062960569982378058) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 93464394285092) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171595) (lf 819750800632234030) (lf 1171595) (lf 1171595)) (node (lf 136902151184553) (lf 981897974504865868) (lf 136902151184553) (lf 136902151184553)) (node (lf 104575551798932480008470554) (lf 12616957960) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846332093) (lf 1099008059235991588) (lf 16846332093) (lf 16846332093))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 134155384815624) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 129754989428796) (lf 3326211) (lf 3326211))) (node (node (lf 100617059377319) (lf 9150512887853136592924) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 14966816828) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 6936741465019331723284) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 8117513246216660074546) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 927848736091652124) (lf 9003074068540780544074) (lf 2483101701)) (node (lf 31339638579237) (lf 981880382318805038) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076821) (lf 134155384815704) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 909824986230177828) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 105564055535668) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109979) (lf 9150593980134220103758) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555816989) (lf 1062947375842476040) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058959399813308) (lf 882796792335859750) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 85837127663781805736280076) (lf 963886879429279828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5302181895) (lf 1062972117002059788) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 7305712370893166362636) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 13959364688) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 7895981175048344272936) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 15839518828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218402152620) (lf 8560090972305744085012) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359063) (lf 891813887195267128) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 819747502097350696) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 136347495530548) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 801722100888010760) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305946681) (lf 1044938474622779428) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046450943836164) (lf 107214598144054) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221912093) (lf 12818571352) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928797) (lf 990902974870536200) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056431) (lf 7231970447087142141994) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 1080987066810892384) (lf 270351) (lf 270351)) (node (lf 5436399625) (lf 122606686879780) (lf 5436399625) (lf 5436399625)) (node (lf 16040911047) (lf 882782498684698636) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 7748461271151486107698) (lf 3359023) (lf 3359023))) (node (node (lf 102816082665643) (lf 981877083783921704) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 1004411581171810364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 909808494495481876) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260771) (lf 7748542341442337062972) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13624500363) (lf 819749701120606252) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 5905874952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 945866977925742628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 981886984287633466) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 108864469516296) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 747674506507878412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 134152364916786) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 85767007666204) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 12819152934) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 9002956940865608237068) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473729) (lf 891810588660383794) (lf 3473729) (lf 3473729))) (node (node (lf 33538124849165) (lf 1116987273641361452) (lf 33538124849165) (lf 33538124849165)) (node (lf 131956429430990) (lf 1004423676336767044) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085498367919587536) (lf 11140382756) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3342709) (lf 8707773037675025088580) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204359) (lf 783715955829489692) (lf 1062958370959065158) (lf 1204359)) (node (lf 131403384971407) (lf 8265069181109560524844) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 122609640079442) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272316500) (lf 13153894436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 95668450983982) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 1008922871206674508) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 720904) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248985309) (lf 103365233573926) (lf 17248985309) (lf 17248985309))) (node (node (lf 14698111123) (lf 116553870311459) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1004396184787566604) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 765688908372852748) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 13154058308) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 8043744272225569259548) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 13289119814) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 9932832788) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 1044932977064869938) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 981874339434151964) (lf 1099005860212703320) (lf 4630618117)) (node (lf 64325524299827) (lf 1116992771199516724) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 666609712007053320) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 990889780730806308) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 116561319460916) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 8265123246295321624660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767885) (lf 882808885621522440) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056887) (lf 9003074048749571244070) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186381) (lf 1008922875703066708) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 846758100181942292) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 7453313345080875483148) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 14764703832) (lf 3195173) (lf 3195173))) (node (node (lf 31338833158153) (lf 9150359772062875484200) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 1004410480989077554) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 9002857866071852417044) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 1062950674377670712) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188972292462395396) (lf 92369916100648) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123407757334) (lf 1008922871206674484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 1044916484389896200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643491687329514818043960) (lf 909834881834975268) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14295408787) (lf 1008906383028650038) (lf 14295408787) (lf 14295408787)) (node (lf 12685107373) (lf 12818087944) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1062964968028782600) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 9002902914162754109482) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 6346436651858344083484) (lf 1269911) (lf 1269911)) (node (lf 5973352517) (lf 122607492284452) (lf 5973352517) (lf 5973352517)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 846774592386596914) (lf 3391797) (lf 3391797))) (node (node (lf 6862972516324592599178) (lf 9150539916047970631720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465229) (lf 990895278490615868) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323242064) (lf 8707800032884510294036) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3260781) (lf 1062952873400926268) (lf 3260781) (lf 3260781)))) (node (node (node (lf 42333143932933) (lf 94568939356204) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737953558569) (lf 954865381221695546) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 134148203511816) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 1062963868517138468) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416376981) (lf 1116994973108994106) (lf 12416376981) (lf 12416376981)) (node (lf 96718788228421268288241696) (lf 122609103093768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140752589668572) (lf 828739301008506892) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105537) (lf 114361557975096) (lf 2105537) (lf 2105537))) (node (node (lf 417827) (lf 819740899189112860) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 1062972118746890278) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1080992019110461608) (lf 9003056020057410568204) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 7674755359649806499890) (lf 3178821) (lf 3178821))) (node (node (lf 11068316684945203691532) (lf 7822257251347178405932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 50033483997203) (lf 1004413780866187334) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 891803990382395428) (lf 1990771) (lf 1990771)) (node (lf 3424633) (lf 945863679793578052) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335435) (lf 819744752848519196) (lf 8117504252211544850506) (lf 1335435)) (node (lf 1071961176664227982) (lf 8265105209906579554348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 1062972121699680338) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114419) (lf 14764703780) (lf 16712114419) (lf 16712114419))) (node (node (lf 14026924173) (lf 963877534318641198) (lf 14026924173) (lf 14026924173)) (node (lf 94905178124558541550665754) (lf 1008923970718318668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 16375513096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248788669) (lf 120957419880486) (lf 17248788669) (lf 17248788669))) (node (node (lf 1286173) (lf 123156241842252) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1004406080392364044) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 103363488743436) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 134153572876356) (lf 3293461) (lf 3293461))) (node (node (lf 6715398561535624495238) (lf 6420241649148895789096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625501773) (lf 14966997074) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722662989) (lf 6789203541226405904404) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490127) (lf 9003056040948131495986) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 1080953531236483100) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 105558217064500) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785989) (lf 909804095508938760) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 846777889042399268) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 131952334995508) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026805) (lf 8855419057754612645974) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839352759550854397980) (lf 107758045659144) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 974959) (lf 108863060230186) (lf 974959) (lf 974959))) (node (node (lf 121508719730837) (lf 1008923975214694486) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575395639430) (lf 1004413777510744084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 7748479264659274694668) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 127558113624156) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160359) (lf 963862685005807656) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 1004423675128807474) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 7748515319844572790844) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 981877088682983464) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 1117010363385823284) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 93461307228168) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456441) (lf 1062957271447273508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954848892909928580) (lf 864793393975787578) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 1826824) (lf 12684992669) (lf 12684992669)) (node (lf 778319) (lf 1098999263142838280) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 9003074050948594499626) (lf 1827007) (lf 1827007))) (node (node (lf 1237135) (lf 6862963500321660567580) (lf 1237135) (lf 1237135)) (node (lf 5973254153) (lf 122608700391460) (lf 5973254153) (lf 5973254153)) (node (lf 8121032805) (lf 7674755338759085572108) (lf 8121032805) (lf 8121032805)) (node (lf 3522871) (lf 7453367409167124955186) (lf 3522871) (lf 3522871))) (node (node (lf 8633913991695749628042) (lf 7084333445201925619756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 1004411581708681284) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 9002956945263654748180) (lf 132507192107217) (lf 132507192107217)) (node (lf 3408241) (lf 7453376426261984362564) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10537246859) (lf 963877534184423468) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023605) (lf 954868679756578880) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 91265370996744) (lf 6510288981) (lf 6510288981)) (node (lf 2056379) (lf 1098993765584617508) (lf 2056379) (lf 2056379))) (node (node (lf 12349259924) (lf 927847087293972544) (lf 12349259924) (lf 12349259924)) (node (lf 106115624304824) (lf 6376062984) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 909804095509135372) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 129754720993336) (lf 17248952545) (lf 17248952545))) (node (node (lf 29140078370853) (lf 7896071240443822080028) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576127045770) (lf 1004400584847409194) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 846758097832935444) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 8560199075189475590194) (lf 3293509) (lf 3293509))) (node (node (lf 130304812884139) (lf 7600923344060025405484) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438002440724053245970) (lf 1004423676470984774) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 11408850980) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 1044942872669519940) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 9003074065242245660740) (lf 77978150488493595035746308)) (node (lf 129754989961356) (lf 9150449846254446313516) (lf 129754989961356) (lf 129754989961356)) (node (lf 120410819158163) (lf 1004418179181199434) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 891806189405683748) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907278172292) (lf 1116987276527599660) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297257) (lf 9150539929242110165056) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 1098971775351734280) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 1062970465587003428) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 129755190755336) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1098955282677268492) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 114361826410556) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 1008892084881031196) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1062972119015325738) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 81369766330388) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 8560226096787239862322) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 878307490923020316) (lf 1098989367538155594) (lf 1089541)) (node (lf 1089971177395601554) (lf 9150666019036560490540) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 127550328922200) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498644) (lf 846774590507466788) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1704076) (lf 1116988376039227438) (lf 1704076) (lf 1704076)) (node (lf 138001394393259) (lf 1117015860944044108) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 945853783786012680) (lf 1810525) (lf 1810525)) (node (lf 1153058959936815324) (lf 8560136018197622521894) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 51131384569869) (lf 954876383787122766) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 122604942458892) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 127552744914956) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 120959835799626) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 774711499985092648) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 15570821224) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177963) (lf 7674647256766074994708) (lf 16175177963) (lf 16175177963)) (node (lf 3293523) (lf 8707746009480191049784) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764803079) (lf 774711499381112872) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299797) (lf 116553870311476) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470319253) (lf 747678904554258440) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122665) (lf 882808885621522468) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064438813) (lf 105013293342740) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733455517) (lf 1062958370958917640) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 6789203553321033809962) (lf 2105567) (lf 2105567))) (node (node (lf 990895282651873420) (lf 1008926174237950042) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4765294601) (lf 1062930883168428052) (lf 4765294601) (lf 4765294601)) (node (lf 16577798375) (lf 7453367388276404027404) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 6936804531906789441586) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1099000916973879352) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 8707754996888236507156) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 9002893916859104002108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 783720904101576748) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 107756703219720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 1044943972181000228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1499287) (lf 954870335869190202) (lf 1499287) (lf 1499287)) (node (lf 516143) (lf 107764957872136) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 666609716570521612) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 11946098738) (lf 8658034753) (lf 8658034753))) (node (node (lf 999903581216882830) (lf 783712102170083356) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 7047159817) (lf 122610311200804) (lf 7047159817) (lf 7047159817)) (node (lf 136905372803303) (lf 9002920912068589207564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 9002893911361545863218) (lf 3375425) (lf 3375425))) (node (node (lf 33538124898317) (lf 864785690750517292) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206735) (lf 107758515585092) (lf 15101206735) (lf 15101206735)) (node (lf 141303419314385) (lf 9003056024455457079316) (lf 141303419314385) (lf 141303419314385)) (node (lf 3178869) (lf 7748542345840383574084) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 756694358065217564) (lf 936857580050448454) (lf 1335429)) (node (lf 11142328850567594852366) (lf 981879282807177260) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206032956583854226) (lf 1062972121162809418) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 11945787428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171591) (lf 837765199141748782) (lf 1171591) (lf 1171591)) (node (lf 16711688377) (lf 1008919572671742028) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 13153894408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846266589) (lf 93469628776486) (lf 16846266589) (lf 16846266589))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 666609717040283660) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 6936741460621285212172) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 8043735265026314502172) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 13154902084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 97866467393556) (lf 16040943787) (lf 16040943787)) (node (lf 3375437) (lf 8560235103986494619698) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 954852741669879836) (lf 1098992666073038928) (lf 4630585349)) (node (lf 64325255864371) (lf 1008901980485681198) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 1062970465587028060) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 936846584397053988) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 107215269134388) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 8043744303011894837332) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294605) (lf 1098976173398310920) (lf 51133398294605) (lf 51133398294605)) (node (lf 1126034063100707004) (lf 8707745999584586399782) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 85837127663781805736230924) (lf 963886881576763476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5839052807) (lf 122605478903828) (lf 5839052807) (lf 5839052807)) (node (lf 7852564517) (lf 9002812825677532119052) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 127557308317776) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174537) (lf 8043555127638289121320) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 16376389748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 9002812830075578630164) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 8707773031077955321912) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 837761900606865448) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 1008919572671742004) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 828743699054886920) (lf 134704470204565) (lf 134704470204565)) (node (lf 66527500640313) (lf 1062952873400696868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981059645083369476) (lf 963870386754863158) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538661785629) (lf 127556167467103) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101304989) (lf 1062960569982205960) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 7748479281151949111338) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 1080987068958376032) (lf 221207) (lf 221207)) (node (lf 7047159879) (lf 122606955348004) (lf 7047159879) (lf 7047159879)) (node (lf 16040911015) (lf 8117450174931155845132) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 8707691962986127622194) (lf 3506479) (lf 3506479))) (node (node (lf 129204361732267) (lf 1008898681950797864) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 1004413780195098684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184976) (lf 8707773011286746021908) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3309923) (lf 8117477222917199183932) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7453250302387237781643) (lf 837764099630121004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 7822284280641524072506) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 120952453365768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 111056580591652) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 108858027065352) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 765688905285795852) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105593) (lf 103366441533496) (lf 2105593) (lf 2105593))) (node (node (lf 303139) (lf 1008892084880834588) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 14966636582) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 1044912086343942156) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 8117459203021131530290) (lf 3506497) (lf 3506497))) (node (node (lf 59927477723173) (lf 7084369473998944649260) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 1044942872669577284) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 828753594659684388) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3252619) (lf 9002920942854914785348) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 878297595318222876) (lf 1098987168514900038) (lf 1335431)) (node (lf 855780147877691534) (lf 9150512896649229615148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369477) (lf 990907373118521426) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 13288128548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 927837191689322542) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 1080980466318344268) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 14764703752) (lf 138003542139035) (lf 138003542139035)) (node (lf 17248985277) (lf 107763280150566) (lf 17248985277) (lf 17248985277))) (node (node (lf 12550627467) (lf 116561319460940) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 12818939916) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 9002776796880513089548) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 120959433146436) (lf 3326221) (lf 3326221))) (node (node (lf 127004935774343) (lf 8265105201110486532124) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132727140421) (lf 14966898758) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023324234301610) (lf 120956211920916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408207) (lf 1098976173398622258) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 9003074085033454960744) (lf 2483200005)) (node (lf 29140480991253) (lf 864793387331960884) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045589) (lf 76968229961736) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1044932977064558628) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 117660831105076) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 9150566961834990714964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 103359999082504) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 101166478721066) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 1008922877850550356) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865442498) (lf 1004406080929234964) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 8707691942095406694412) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 15570108504) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999397) (lf 819747494782468136) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 1004413779524010034) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 7748515297854340235284) (lf 16175194347) (lf 16175194347)) (node (lf 3473755) (lf 9003074058645175894072) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2885787659) (lf 927833893154439208) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 1080980466318344244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 1062930883167813640) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113643749955258445145505848) (lf 945863679390810148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 1008913531129298998) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 14965571592) (lf 12685107357) (lf 12685107357)) (node (lf 794719) (lf 120952453791752) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8707800044979138199594) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 756690502795198492) (lf 1269903) (lf 1269903)) (node (lf 7047094341) (lf 105015708942372) (lf 7047094341) (lf 7047094341)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 8560136024794692288562) (lf 3359031) (lf 3359031))) (node (node (lf 8633913991695816810658) (lf 8265105207707556298792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412365) (lf 1004423675799896124) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577380161132323209296) (lf 9002947938064399990804) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3309933) (lf 1098981670956761148) (lf 3309933) (lf 3309933)))) (node (node (node (lf 42334217805837) (lf 927836092177694764) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 981886979388571706) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288983) (lf 11140382728) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 1098992666072973348) (lf 2056435) (lf 2056435))) (node (node (lf 12349259924) (lf 1116999922454822970) (lf 12349259924) (lf 12349259924)) (node (lf 11806492703664705601568) (lf 122609505796104) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564942032) (lf 846753699786424332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018097) (lf 115461069619256) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 7084387479601361141788) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1099000915765919782) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 9003074034455920082956) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 7748542335944778924082) (lf 3195205) (lf 3195205))) (node (node (lf 11068532865973856059428) (lf 8043618180232095678508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 63228026216531) (lf 108864469663814) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 91265370996772) (lf 7852679251) (lf 7852679251)) (node (lf 3449251) (lf 8117513256112264724548) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 878301993364799516) (lf 8707800062571324244042) (lf 1597579)) (node (lf 32439284441139) (lf 9150548925446248644652) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 1099000918718709842) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662549) (lf 15570108452) (lf 16443662549) (lf 16443662549))) (node (node (lf 1163404) (lf 981880387217866798) (lf 1163404) (lf 1163404)) (node (lf 94905178124558541550600218) (lf 1008926169741606988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 846774590507466760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16443613405) (lf 127554489745446) (lf 16443613405) (lf 16443613405))) (node (node (lf 51129505521677) (lf 123158389325900) (lf 51129505521677) (lf 51129505521677)) (node (lf 125358554259650) (lf 1004410478438940684) (lf 125358554259650) (lf 125358554259650)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 13288276038) (lf 3326229) (lf 3326229))) (node (node (lf 8486322024707362447522) (lf 774711498374479912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140365) (lf 1564760) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722466349) (lf 6936777493816350752788) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539279) (lf 9003074055346641010738) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 1080971123422527516) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 954868679756480564) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206611) (lf 1044912086343319560) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 891813885987192868) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 136350381572148) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026797) (lf 8855446079352376918102) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 1062957271447273480) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138689183988937637950) (lf 114360618450986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730829) (lf 1008923977362178134) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 1004418175557320724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 846753701665669132) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 134155183489116) (lf 3162407) (lf 3162407))) (node (node (lf 12349415590) (lf 1008898681950601256) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967755) (lf 1062972119552196658) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 7453376399873705295892) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 882808886963765308) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10403029131) (lf 1008898686447255592) (lf 10403029131) (lf 10403029131)) (node (lf 100617327796375) (lf 1117012562409111604) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 294920) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283577) (lf 1098986069003108388) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 864795044787617948) (lf 105015306240008) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843423) (lf 1062977062656868360) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 103366038880306) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 774704902915325980) (lf 1564823) (lf 1564823)) (node (lf 7046995977) (lf 122608834625572) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 7748542315054057996300) (lf 8121098345) (lf 8121098345)) (node (lf 3359035) (lf 7674728338052042227762) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 8264925065921484406828) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 909834883244310596) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 1044916484390453268) (lf 132507192074449) (lf 132507192074449)) (node (lf 3457393) (lf 891820484265033796) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11610988683) (lf 981879287706239020) (lf 11610988683) (lf 11610988683)) (node (lf 66524279119913) (lf 963875879145537600) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 1044926379994693640) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315739) (lf 120952453791780) (lf 16846315739) (lf 16846315739))) (node (node (lf 1507478) (lf 927848738507571264) (lf 1507478) (lf 1507478)) (node (lf 1153027620231151800) (lf 14965997576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 936825693676011532) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 134152767569976) (lf 17248952513) (lf 17248952513))) (node (node (lf 88255274414894044227608610) (lf 927827290380402716) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053962173196812426) (lf 1004410480452206634) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 882786895388770324) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 9002920932959310135346) (lf 3342661) (lf 3342661))) (node (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020455122562727954) (lf 1044943978019749958) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 801734195516096548) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 1062957271447437380) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 8117477228414757322822) (lf 1106053)) (node (lf 1433647) (lf 927836086473424940) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 122609103208522) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 936842186350477348) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 1116999921515298860) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 8265105220901695832128) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978123) (lf 11945787400) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846332141) (lf 1098999263142838308) (lf 16846332141) (lf 16846332141))) (node (node (lf 6107389979) (lf 981891934036115520) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 129757338238984) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 6567788564747913576460) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 12617187388) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 1080949679992700956) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 14966734898) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 1044916484390027284) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 9002947954557074407474) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 89620667269148) (lf 8560280153176907939914) (lf 872488965)) (node (lf 1089973376418857106) (lf 1116988373152989230) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076869) (lf 129749620613208) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 882803388063301668) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1116999921649516590) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 8265105228598277226574) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817045) (lf 990889780730806280) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058959936815292) (lf 7674728331454972461094) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 85835946946058649289785356) (lf 963883583041880142) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5839118407) (lf 990868890211549196) (lf 5839118407) (lf 5839118407)) (node (lf 7852630117) (lf 129751768203276) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 127556905664586) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174565) (lf 7600833269868454576168) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468941) (lf 15571083368) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177957) (lf 7748434233061047418900) (lf 16175177957) (lf 16175177957)) (node (lf 3342675) (lf 7453376419664914595896) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 783718705078321192) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 119852807847988) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 765693303332175880) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 891816085010481188) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 35738221977645) (lf 105015977697340) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853149) (lf 1098987168514752520) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 7305739408983605051434) (lf 2105535) (lf 2105535))) (node (node (lf 990895282651824268) (lf 1008926176385433690) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5973352519) (lf 1062972117538930708) (lf 5973352519) (lf 5973352519)) (node (lf 15638257863) (lf 7674728317161321299980) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 7231952437086679138354) (lf 3326251) (lf 3326251))) (node (node (lf 32438747504683) (lf 9150449844055423057960) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 882808887433527356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 9002902902068126203924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 7453376421863937851452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476885643) (lf 94568939159596) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 954863182198439990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 108856349065224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 1062958370958917668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1761431) (lf 963872585778118714) (lf 1761431) (lf 1761431)) (node (lf 1581247) (lf 107758515421192) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537232) (lf 8559955859918876213260) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969249) (lf 120958225186866) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 837755296490618908) (lf 4362346525) (lf 4362346525)) (node (lf 12101532535098593296452) (lf 129757338239012) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 132506789404841) (lf 8707800028486463782924) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 7453376416366379712562) (lf 3408193) (lf 3408193))) (node (node (lf 59927477723179) (lf 954857684640104492) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174948559) (lf 122608700555332) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 9003074038853966594068) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3277173) (lf 909834882774548548) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597573) (lf 774708756574732316) (lf 990900775847395398) (lf 1597573)) (node (lf 11142328850567594819598) (lf 1008900880974053420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 1099000918181838922) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 12348489764) (lf 2007157) (lf 2007157))) (node (node (lf 1433743) (lf 864786796906020910) (lf 1433743) (lf 1433743)) (node (lf 16711622825) (lf 963886874261880908) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 13288128520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846266557) (lf 97867675353126) (lf 16846266557) (lf 16846266557))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1004384090159480844) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 7231889365801174908940) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 111063828348996) (lf 3211529) (lf 3211529))) (node (node (lf 127005338443943) (lf 8265096193911231774748) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625469003) (lf 13154115652) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 103364025614356) (lf 16846250187) (lf 16846250187)) (node (lf 3391821) (lf 9002956961756329164850) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 954870333855924252) (lf 1044956066809086040) (lf 1409392645)) (node (lf 33538661834789) (lf 864791188308672564) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972254741) (lf 1062972122370768988) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 945853783786012708) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 13086851124) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 8265105231896812109908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 1044936275599491080) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153055660864929980) (lf 891803991590617126) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86322065875085) (lf 981901277938794580) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 14966489108) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 7231952416195958210572) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 129756331606096) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999399) (lf 8264916056523206393896) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 846774592856358962) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 7231970434992514236436) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 7748569360841078079544) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 864783498371137576) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258023) (lf 1117005965339246644) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 846758097832804360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943288) (lf 1098981670956531748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371454885892) (lf 963877534855512118) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953559227) (lf 122604941836296) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 1098989367538040840) (lf 14832803997) (lf 14832803997)) (node (lf 2056383) (lf 8707709972986590625834) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 1117015863829921888) (lf 188431) (lf 188431)) (node (lf 5973270537) (lf 1564708) (lf 5973270537) (lf 5973270537)) (node (lf 16577781959) (lf 8707745985290935238668) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 9002839868166017318962) (lf 3522863) (lf 3522863))) (node (node (lf 129205167038635) (lf 7896161319033439420456) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 1004418178241675324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 9002920916466635718676) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342691) (lf 8707773033276978577468) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1155085) (lf 864785697394393132) (lf 1155085) (lf 1155085)) (node (lf 31339772813353) (lf 8043645209526441345082) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 127550328438792) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255332411) (lf 990902974870536228) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 122608834625544) (lf 1581121) (lf 1581121)) (node (lf 106390194929471083827036192) (lf 9395535884) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105585) (lf 107764488110136) (lf 2105585) (lf 2105585))) (node (node (lf 319523) (lf 1116978477548339228) (lf 319523) (lf 319523)) (node (lf 58829979639883) (lf 1004406082137194534) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 1062926485121859596) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522881) (lf 8560181060790966075442) (lf 3522881) (lf 3522881))) (node (node (lf 59926403915789) (lf 8264961094718503436332) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 1062957271447494724) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 846767993437601828) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3375481) (lf 936856480538820676) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 89620667072540) (lf 8707908146763358076998) (lf 1597575)) (node (lf 1071961176664260774) (lf 8265096202707324796972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610195) (lf 1004423677276291154) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724904574675183108148) (lf 13959299108) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892706439) (lf 954858789453594670) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 1117009263874179148) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 15570108424) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248919773) (lf 114360350015526) (lf 17248919773) (lf 17248919773))) (node (node (lf 14698373275) (lf 117660831105100) (lf 14698373275) (lf 14698373275)) (node (lf 5704884293) (lf 14966423564) (lf 5704884293) (lf 5704884293)) (node (lf 1925283) (lf 97865930522636) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 127556503011396) (lf 3178773) (lf 3178773))) (node (node (lf 100617059360903) (lf 8265123215508996046876) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 14966931530) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 8560280139982768406578) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630683653) (lf 1008895937198424092) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412517) (lf 954865381221548084) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 882782497342062600) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1062947375842476068) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 123156241842228) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 9150593983432754987092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555702301) (lf 1044938474622779400) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 103365502009386) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 1117009268907638868) (lf 103914386137229) (lf 103914386137229)) (node (lf 963883583311200390) (lf 882786897200971796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443613413) (lf 9002839847275296391180) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 15838576728) (lf 3260709) (lf 3260709))) (node (node (lf 57727112224777) (lf 864783491727261736) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 1004418177570586674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 882786896731209748) (lf 16175194343) (lf 16175194343)) (node (lf 3277149) (lf 7305793462074738245692) (lf 3277149) (lf 3277149)))) (node (node (node (lf 5033271307) (lf 963862690173468712) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 1117009263874179124) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1098959680723648520) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 107758045659172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14295474325) (lf 1080963977066709046) (lf 14295474325) (lf 14295474325)) (node (lf 12953559213) (lf 105014769303560) (lf 12953559213) (lf 12953559213)) (node (lf 778331) (lf 127550328864776) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 9002956957358282653738) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 756690504405811228) (lf 1564827) (lf 1564827)) (node (lf 5436383241) (lf 122607894986788) (lf 5436383241) (lf 5436383241)) (node (lf 7584161895) (lf 8707754992490189996044) (lf 7584161895) (lf 7584161895)) (node (lf 3424567) (lf 9002857882564526833714) (lf 3424567) (lf 3424567))) (node (node (lf 8633859947400709554314) (lf 9150548923247225389096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434573) (lf 1062952873400983612) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132188991568) (lf 945837291514511380) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3285391) (lf 8707854098070271393852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9887797121270128132100) (lf 954857689941966892) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279136297) (lf 1008908577555447866) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 828753594659684360) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056427) (lf 990907372917112868) (lf 2056427) (lf 2056427))) (node (node (lf 1228948) (lf 105564055633984) (lf 1228948) (lf 1228948)) (node (lf 11806492703664705568800) (lf 115461539381256) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140752589668560) (lf 882782497342259212) (lf 140752589668560) (lf 140752589668560)) (node (lf 17249018081) (lf 12348751928) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 864776895462899740) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 12819185706) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465768) (lf 9932406804) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227973) (lf 909824987169898546) (lf 3227973) (lf 3227973))) (node (node (lf 11068532865973856059404) (lf 8264979109117012951084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618214931) (lf 108858027212870) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 1044926379994693668) (lf 7852679219) (lf 7852679219)) (node (lf 3506553) (lf 8707809066472044118084) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335443) (lf 837759151358033948) (lf 8707809069770579001418) (lf 1335443)) (node (lf 102816619585683) (lf 8265123224305089069100) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 120952655151192) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 15838576676) (lf 16712114405) (lf 16712114405))) (node (node (lf 13959807116) (lf 1008901984982138926) (lf 13959807116) (lf 13959807116)) (node (lf 103916399648939) (lf 1080983764853276748) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 882803388063301640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443613373) (lf 134151559610406) (lf 16443613373) (lf 16443613373))) (node (node (lf 33537050976269) (lf 131952334995532) (lf 33537050976269) (lf 33537050976269)) (node (lf 116561454579844) (lf 1004413776973873164) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 111060070252556) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 120959567364166) (lf 3375389) (lf 3375389))) (node (node (lf 8486285992611741450374) (lf 6715389554328785485864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 1826904) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144620) (lf 7231925398996240449556) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162451) (lf 7305793459875714990136) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 1116999920441557020) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 1008911876090232884) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330785941) (lf 1062926485121237000) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 990893079265738788) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 136352529055796) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 9150593984532266614870) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 1098986069003108360) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 11409227818) (lf 2105595) (lf 2105595))) (node (node (lf 846763051944411276) (lf 1080981571400237142) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436399685) (lf 122605479329812) (lf 5436399685) (lf 5436399685)) (node (lf 7047274567) (lf 8707709956493916209164) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 129757942218856) (lf 3211559) (lf 3211559))) (node (node (lf 15570641062) (lf 1080956277062271016) (lf 15570641062) (lf 15570641062)) (node (lf 131405666967751) (lf 1099000916571226162) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 891794095985967124) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 8117450201319434911804) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476770955) (lf 1008913530189774888) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418983) (lf 1080987063388209204) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 97859890610184) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 909835981346619428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 102265520750650) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 122607492284424) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 1099005860212703240) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 107764085456946) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 8264916049926136627228) (lf 1826967) (lf 1826967)) (node (lf 7047159889) (lf 122609103093796) (lf 7047159889) (lf 7047159889)) (node (lf 66528037642281) (lf 909804096448970764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 7748515314347014651954) (lf 3391803) (lf 3391803))) (node (node (lf 33538124898341) (lf 9150368781461153497132) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965261) (lf 1004413780731969604) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347177) (lf 1062930883168370708) (lf 141303419347177) (lf 141303419347177)) (node (lf 3482023) (lf 8707755023276515573828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10537246853) (lf 1008900885470511148) (lf 10537246853) (lf 10537246853)) (node (lf 66524816023593) (lf 981890277923455040) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 1062940778772611080) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 127550328864804) (lf 16846315707) (lf 16846315707))) (node (node (lf 1507476) (lf 954868685058244672) (lf 1507476) (lf 1507476)) (node (lf 140750441922748) (lf 122610311200776) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 945832893064970252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 107764756545596) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274378863047984037892) (lf 954848888547278876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1004413778987139114) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 891794094777729044) (lf 7315742763) (lf 7315742763)) (node (lf 3375433) (lf 7748569357542543196210) (lf 3375433) (lf 3375433))) (node (node (lf 103365704237196) (lf 7896071249239915102252) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020456222074355730) (lf 1044943972181205062) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 828755793682972708) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 1098986069003272260) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p24942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a61758268880f0c4c20342b785d20ada157c2e9055d06860ba81a0833b05d40ce41a382ea068a0ecc17703b1088e0bc8222844b05e4112440f8626103a204c3130811066e0ba819a86770c3c19d446d89c211b2235c4e108d511a6270846884cb0bac132422982f208a2113c179044d076e0bb81da867b0c3c19e4339861e0ce219ac30f06690cde187833686f70c441bd437d86220df2206c31308191196270846488cf138423342fd85ce0bf217dc2e705f513ce26e84f28947137c251449f89be127a24ec4df0939128626f84a09f5b0c447d644f189ba13c227ac4dd09e9375e1878dd69b6f0a1c6db50ed862643b26b8c1771ae141ce2709072a11705e48455121807a4152830c17520c11e2601f8788a23f16ec2f7511d8146011c0cf4219833606842a682188e371ee438d80cca237039c07b47af8f8a1eba3abc7f50ead44660238164a22f444c30a51158b7617a2889c77b0fd1444629c83229fe716942d3851c9baf013c2a9833c9b6f0bac31a80e504c936d626484f2886f10dc20b8431085a36d221bc437084a10846db44379bae10dc7f9510f85da023c832510d82ce0afc0818128a21714c42ba472782d21f1c09487710e4d4426083867307de1232158c67b056113be26a84eea20f11f423989d4a20b15242ba51038b6e16d428e426385d6039413151018f7e1fce3fa87f2a1ff0e2c1d28d64a1fb36ec7ff84191ff143ee36086c90d4943e6189830d08a53cc637785a90d4d3c6e78d8d9908463cc287bc6ef212243ac28e50f589ba1bc427942b385d20aca879c15301e91d1e3b18746a1e302e420650ef96ca2d842098b62a1db137c2708406a1d715442a686dca1d307c467750e78cf60aca848c6ef2121102e189840a8e231ee438850e581ca099a871c1750a920672870c4ff03121c343e742b585d20ad2808c2e90cf60ad27fdc10d028935c62c9806b03b1086e176821a842f085c2e185bf0a3935860b8805503911bfe37f8ffb06a23f723a1c1e90e851bfe1ae834520210c0637f83009a9b35848708d4d071635c2870cd6121c20e246a750e1871e35866b18d610742351286fc6c90d7e19aa86ec0e708d140061c8838d2001436e01990d6a1b3054c07b405982e201640e450d78a520c623a1c3a50a5215fc182817100aa00cc0e4874306311dee3dc877aa1ab054c07e50d3815e00d4123842520d641d2868c7b90e351c763b1871c938b154c4e250cf819204a2866c2e70dfe0bf2865c6f30d55432637f82fea18f0b64862c6f305fd430e82c8730a18319d437686dca17f0c3c27184e1067942f632d86610db942ee21880cca173024404f4e959c2606a474a47758186103a128c2e304a11c3e3878774a1370b7c84d50b7861e012404c833ca16b01841bc50b38eca1d2e401874aa1631ef4390c7ff0e4142be07380fca0b7416c3c946758cee19d428e50ad92ba12ac506501d811e028a74bce171d2e06a4648419f82ea067a6adc06106f527160ba89c49a8f356c7f88d471fc5356e6ad838d0716359a6add01d074a356a855c2e7060142a6299865f0ae1429e33c84c70d554296082848e9a8f0e4c1c58d46a14716c42ea50a180c20df284fc4d502d6426c276909d8eda1f0e3e287c2a13705ac17b5099807602cc011509781ca0a0407e50958ce6041c14d509385d21a0c848c5b50db9132e26e84cb09e5423e26f82e90d0a1b72190c03f0641423631086a8a117182c0618224a113023c04e50878bf614743188624a10b14940c047fd8e661c3e3fe870ea10716ec2f6466d8cf61b72334c66d0d8219a2840c7d10e6941fe0db817e8e330e9c2d14027804e0e7c03b470582da00c40f7818281971de43828719019541f61518164a0f31ddc3e8c7ed0fa11d0e83c8742a0f71c143f38616a0f31fec3b95077884a02bc06750758a5a091c0c150738c7e03c42345071819e41be39b906d8fae1c62835c7370e0a1c640665069807a0c82833c5b90bd941962dd821aa0c719e424f44f789ba13da82ec31120b941862a481bb04b2012c0d045f181e605922f5c5eb0d8617c282fc57d071e168a82ec59300d60dea059c0b501660592826c30d07760c84281837a8d5f0bb410c46ad8d5a1afc357474182f241321e5c4e307951c363868740a0b7200c3ec47838ff61e0a3c8c7df0f211e261868788a0b31fec3a1505781ce05923d1c7050f45415629a9050a0a71e143f687a08e7f1ff439f5051861a0c823c4c53b089a0c8a10ac2ed04291c2638487888e7b1fec39e504f81d603bc01140e981da03a40114d2981c6038401142ff85ce0bfa532c679021e127a4e3c5ed0a6217ba4e2c04f03410bd616f82f4938702dc112426f84de09ec1368279138909be4e18a6504de271a4e1c27104fa270a538cd0b03de3b0a500ccef1c3e07a46fd49f783de34a24faca01058e0aec4fa89f7094e27ca500d04f14e20b0450084a7140529c653884a714dd413e4fe8a6d858229b2826c0b70c020892825c0e501f93eb6085810f06f93e9636286c3061e0c441e74fa19f4a3eb41d28fa09f4b0e4c1c68fa4a09305540a2504786860d741ac8cc282ff05b40bf504582ea143411081a2a0871b1c35f810d05654106023804b02c903ee07280faa07f00f4191503d8076036a81dc415084e37620f3c1f103ce342a81cc1e703da37ea81bc16b05e5) (q (ReplayFast.packedGroup 6 0x29841f484f50bd617b48c48a4b099212fc2b585b50b720c8c1e98a5714ba0ddc527831723170db47f1512fa12216a43778a4b07a644ba8c2c67306da123a848ca6321220f7c5255091a30a2984378909109ea132452b8a4b062e462418f8f10a31302040525091a30a29843789091230a29844b782d714c60b4c1f28a4f0b5e292c52186e91472040c0b382b9229645943b687630e4a04ac0378393076e461e043809ca30b298c897918187c2292a897c2d712de44bc8c0518381120ee28c0ca4302ce0ae489b517f87a213d2898d131149545f637e9162a2f71a142515179810201f4011517782b603d28bac47522e70c9c8b8c62d01be11828b7c0e504c945b62828224a2d7023405151698b6245928b3c08f03961aba8b2d14b2252174a8b1c2892155458608b84a0a2bf0f4405243d387a217b42dc83d3149d454e1e883d722a534460f78d10a2b7041c339829c9a27344c0f78ed8a29f3cbc84185ed03c616d40ea8ebc83eb453c53082b9149607d44b7913b85b2451c52141f5a2b6453c53082b902d212dc0fa9137148507d68a78a61096e05a48ad81f505720b5c16789eb147201d4081812b0e3e1c843ae87bd09da1ac414e81c5038e44ea8aec15b01ed456e8a78a6122b3292c8aac3d122a9455e09b80f6a2ab0f548a9ca4f22a30244051514f83ea45361f490a38df613da840c549033d35c608784a09a4b16bc1db47db8aa60cea2ebc155013d07d60fa86c30d7e1b7c53182b91496175c53083e10d361bcc8988a4312de05ac89b82d505b60bd425489eb0ed629742ce87dd021e174c25085af0b621d266b88a4f144e026435745d78de207d20fbd0810b4507d615c8a4b03ea25bc16c8a43228e450453041f59382298c2b08a4b07be0ae40fa8a430dd2452c3b2876b0eba1f742e890a30baa167451386b70b5a16bc4f58a4f05a6026451c8103053a071435741f594960b5c4f5807505ae27ac1678a39057227045318a4b0b3a15841ef85d10fb61d240fb81c7144e07143ec874b03ea1abc2df85c50b8615dc79f8d250d4616ac6ad8f3b0a723c9c1c48f168ba3175c35a85d0a297059c8a45131857205a425b84ed226e1ef452187212261452637482f483eb021c0478a270b62071c10641f382d61bac17a87670e9207cc0fa83a7073e44da8a3c16b0dd60bd43b687c307ba13bc89b847b08ea12a452b8a5b14ba4516270840114c9450e04786aea2831334279513f8dd60bd289ec0e7018e03da89dca272273023c86b51378dd60bd489ad09d09d944ce3ee85d4a2630b5c16789eb147201d4081812aa25f12dc525512d8cf21282895c5af064e0ee2894c76f0fc5449e87284eea213422451350fd827a029287bc3d107d20f945318a4f0ac216bc2ea50e989da43963e187e0a1b7023c0e590d78b761aba869c5c50d5d3c6e21b8f1aa17714d418e50a581ae03da84fc1b11c390c061738300a1231294279472f8e8e1cba846c7cb0f751cb60878a5c8e0f1c1c39647cd82a21f32842c5b9079941d62dc85e68187030c3058226a06f001c00980daa00305d487b421982ea08626dac2eb21c9085e1768216901310dc87e4029805242ea38cc5270e31201e16f909e900b13746da480389ae4422400c39320011ffe1d290da8ff719dc84847f583da43a23f6c16d21a51f9e18290d68fbf135c85247c5806a41d23dcc16d21091e6e376908c85ef0b7c17b420d85ca08320e4c171039113b626a84ec84a70b8c129418982de0622107c2e5041d0dc61848370830305b40c0417d82da05f20c1c16d03051dc616f903685e70b7c17942f185be0bc218cc30506310fee18583fa87f30c2c1fc43ff86160ffa245c4d70915123e26b848e876f136c1db448989ae1222395c7710e551dbe3b8876e8ec31dc43b0475b8ee21d6a3a7c7710e9d05463e281508e4b1f1439247638f8a1e6a002c76300091cee3b1873a8e2b1d8c38a47078f721c1a389c7b90e251e963dc87a48fbb1f7c3ee47998fbe1e623c0c7df0f011ea63fa87a88f5b1fd43d647b38ffe1eca3c7c7ff0f1d1d7e3ff875e8ea71ffc3a947498ffe1d223e5c8030f951c2e401870a8f63200c3d847ab90061eaa3c9c8030f251d76401875c8eab200c3aa47d78fae1f9a3dbc7d70f6d1e163f687848f931fec3e447018ff61c023cfc7fb0f3d1af640486bc8f9f201435e47cd900e1af23e5c8010d7913fe3e584fe8f931f2427f472f8f9e13fa396c7cd09fd054639681508e571cbc0a847298e560542385c72902a1001638580048e0f1c1c00247038e060012380c7010009449601f844906450a6e170829a853b0b8414e448d89ae1232230c4d908c10ed626d83b48773136c1dc437386120dca1fec30b07f913ae26a84ea89cf135427344e989aa13a281dc42f20754446186911085630ba4158506389be418a81fc30d207d437627090dca1cf0ba487350f1862643c284dc6eb213501662c08058a16b0c4485a47758c161dd2850c31121411c162958704a12b0b8484a4d5b8622356a190c30d064141a61869068a0cb0bb48324a65898e29921e7c4e3079d074e0bb81d283af05dc0eb41d582ee0752891c311207d126e26f849a863f0c3418f4323861a0c8a18ec30d06390dfe188837e86f30c441bc437786220dda4e1c17913850f2627183c8878f138c1e343cd89c60f32133c2eb04cd) (ReplayFast.packedGroup 6 0x290a3a5d0a314c11cb608580a48cef19dc0ec46059c0e07b476a45c38f661ef2260c2f5043f04ac106c7250ed907d62c48f2f03da385a0f9ca4f216a0db479141d18de213da088c6ef0b52420a085c10b07d229840968749148605ac08583e914c204b43a48a430dd6292c1f388bf117a04444f581f512de130415e8a39021a439c33d901120ba07cc0e8808f20ca08344e0809d00fe087c5198291211609cc2518ef5100e3fc4778421f832e087c011420d821604b43a48a43022207cc04790650b760f9c4f583e914c2292c0fa896f09820af451c810d2022417433d90e705d21bbc527818f0316422c2518a5d06da2e5c0b286dd01ce181432041f3825a27ac08583e914c2292c0fa896f09820af451c810d2022071437786eb07ce293c51385b3011207cc03d81d7041a16943a6919d0f8613b2260c10b14960fa48a38a6083e7042c1f48a610dd6292c39684ed0f761e4c0f941f5896e0b2c89b411182160fa4530812d0e92290c3758a4b022225bc041919709da1eec3c9910903e7042c1f38a4f149602248c891a3098e2972088c10b07d22984096874914861bac1f38a4f149612dc27691370f760afc3a587931472436c51380892322462c52e81c5022e4042085ca6321fa290c374810b07ca293c2d78a4b0222059c4b781f50f261f642e9859d13d6020c0f9809c83eb43f4521816712de052c531810b07ca293c2d78a4b21220ee41db8a5b064a0dac1b680e714ba11ac08784c10d9212820f9c12d099a4122088ca6321fa290c374810b07ca293c2d78a4b09ba04b445f88bd03ea289c176808f022227ac2ce85d30fc61bc43b7914905960af44b78a39099a04347fd867b02ca0acc0a1807b00fe466c3544111821645640fa8a2714c643f452186e90216292c1f28a4f025a04444e0856121ee1f8c3b79149057e28e48b381cb0b8640442bb8117022a29741bc836d1e4d04460fa8a2714c643f452186e902160f9452785af149604b484481f30ba645943f082bf0e4a28e408881cb0962404408b8a5c83e701f40408a430dd2292c45f88bd0b2e1bc40f981110e421d9c17b915f84d61d3e69480fc83e704b425284b103e507d653190fd14861ba408583e5149e1d3c0fa9159a24e25ba3a7c0890b5e1db43b587630fba0ee42ea834d06a2324a0fac10b07ca293c0448a6321fa290c37485af1496452c17b82bf147207d43ce87930e9e1f648ac50fd821604b486445d181060272088c08f025a22fc45e806f21fa28e48b381cb0d96085415a818d022245e2085ca61021605ac52181692355042e5318a611496457c4b791a914861b9c09688bf117a042c4f5859d230e174c2e885ad0b5e16c45278a2709c6024417686af043615848a389c1057a063451c810d0cf607440b282b30176008c03f809ca30f04b445f88bd0fc21f8c3e1876f09da44fc254872d057a297403d807f013628e426f810f14ca19e41748165056603a4845410b94c62984525915f12de46a452180830e5a461c88441098212042c01151878106461c8d6472d825a1cb28d6c5b10dce13b440387bb0f821d2c3ee9159a2b217528afd1a914861b9c25b84ed226e1f0415f82cb0fba28e44f586e7025a457c5139167039616b42e985970401457e52186e7100e16c42ea85550ac2457a8acc55504d6083c0c291588e5b1294254872ca357431c4b751a9825a43128d3c0e708d5469612e8224a34704b47fd8145147204040878a5d232246148d0c7b30f29467e0869010a33b04b425490a714b9466e07487409a471b0436486aa9a3b348c68e83891a3d46660e581fea32f04b42548a5d0dde16a48535195838e3ada8c9c6370db946461b685b3076d463e30286dca31716cc106515f84d6070c4e04f258eda1f0c2774f159e2a0e8c1c88f0e9e2b3c541c68f24a2b306bc0e089c08e5b1cb40a251558cf212fc355513b8bf6189287ec103057e04aa3a4c6fd05fd07ce355867914b904b6096874903e60f448af813d22b2292c8aa81f38e9244ec87e81f322b329848a7c6fb09e907ce5259159148644ec09687490572462c4f582d50dde28e480e8a27038e07cc75e914f231b16240ea518ba27604b404180a4a1fb44ec87e812ca2771d2409682b907d2298489d8a4aa0af138482b51818aaa44528b0c0d501a2008a8acc2d9025945060419088a2571eb42304749825a1d24893c6f1228142461f2912b149d3fc62428a5c8e93298c09682b914c21b9c8c082d905aa0b6c52189eb02d6452489b876b094a1f74525859d0952174c52e85ad0b5e16c433c810f0e92128252bc16b226d0f4e89385d283eb19ec8b0412d825a29843788a4b03ea454c1e88a6309ea1a8c1e941f5825a298452586f103ea3fc453183e909ea1a8c26484bf0bd617b452b8a5d0ad616d42dc8317014a0c746ad918b149d3fc684889eb12de04b45308a4b00ea1bc42ce915909ea1a8c2648d6714ae0c5c7f89163807a0c7a8acc12d14c2292c84889eb0b3a25bc15c83e5149e16bc8ac8a430dd245928acc12d14c21bc48b15131830a06fa096d15912de05a484889eb057244c452186eb149612dc03a84ed0f7a1f1c390876f025a1dc4063826b01fd44c68988a630dde458e8b181f48b7f085410d85bf03b144c6373913112dd45861db836b06da297425f9160a25f1cec3be509183ea424437785a9225e))) (q (ReplayFast.packedGroup 6 0x471466e85f5015e1c5e1fd8457067605be1a88e60819f02bc12381b7235d03362fa830b019a05bc0678703836e2e4a067c7030bea02bc3d380cf07f51c0e18585f502de02bc38e80291a01168e2a08a4e82df091c122823f044a089c6818cf519e6092c12a829f19d633b40b785410362010c2bf90e0819b033411c824719e1033606681b719dd03362fa80af019a1c5c836879f0e6e0fec3dc80cf88ae0cec1a88cf8806b141428f80250016033c6828c41036e00d48378d2c806b02bc68281b7006a34dc6ba91af036e090411282271a82092c12a829f1a1234542a0804303c60624399817e819f02bc282851f004a002c18580cf1d1633840b681b7006a3ed42d18f9d1902090411282271fb2092c12a829f1d663b6c2a0804300aa062439f8702990346bc74545a3836e009483740cf8a0a140c28f8025001600246738c7303de320438287310e6a1e7c3e880cf195a47a4241837d199e15f41c985a2819f02bc63987050e724344067811f197207bc4f382d3044d32060f78235048232b465c8cb1044e3204149829f035635546424cb18476089412a8cb099cf147c012836319ce07bc0db817f0e721c4c6b98d6d06ca40b26b9c057072601da6b6c36506a240948f8901499cf0d947414c5387260dc261ec5050a020094005800718a630f4819851f0bea40c473f8d6d02da07bc1238b010f8933768f387a698a7378c6f28d8718a6339c66e84570676370c22c8ddc99bb377466e833b069e370a6aac57f02fe430c6b04cdd8bea0fb48398d550e0a1cc43cf83fb016233726aac23719bb08946d54c3d87da30f419d845720e635cc6aa8cdd206935ce66e8d729aab02bc66e8e891aaa405e83587049aab08d41128f9a99bb02bc2fa83fb0f4e1c740668239048e089471a4c3d987a3554732901720321fb60f787ec987b02bc22c834f19ba337c6378c3d0bea05b40f783fb239e1f128fac0e708cd47ce20c84171bc93d0e31f8f42a3e3140c28083bb067200441bd51ef8072060a2bcc2d50af147b601d80db23d7006404247338e7e1cca260c167098147a605885f907f91fe63b787f88fa71f5c3e951e78e3a03328f2c71b0fd141e618c90790b41471e29891c6a3c70c1c0d48ad8a3c310948efc5f50c2d28ce17482eb1465477617482ed15c947660c281bc96d707bc0bf47198afe1c621b9c48506e50c1e5b591d9060d475e01c802d15a5472e09b8084a38f17842b740598b021cbc02c4c2380e21c020e4d05903912b5e17482eb05da07548e381d2860f0c1c56b8b6a97fb17fc05c844508152fd617582e723492e4e0c08b01a0f61cda56bcad717492b9602f81da95af2b5c57291cb06862baa56bc35123962e4a183cb6b2396475c28f85350a7614e417682eb0a0206740d281a305d2140c00881db0a0a004c114830717fa308c1a88bf4860f2c245828aeb16022b4c56b8add0afe0c1c29f816d03c617dc11b87c90e6205f25fed1cb23ba0d3c1b28bfca3bb2bac1a68b00a3b3057417582ed23b2438a8edc50b06f547660dd80fca3af05748eac32101ed474e3fe817ea3a3136c0448150a0df02b411a906ea39f1e9439c51cd8d9e055c2208447093d472e17582ed2393154c02781a2806b00d411d906ea38f142c00881a2a38b191c2188614a07f14ec223903ea3871f442cf51c185d20bb48db518d85d20bb48c651bf851e03f28dec5ff237714cc31251b9827240f28dbc05f03a541be066906f0f7146d636386d50cd546ce2a3833aa36317e405883faa35f41ac0c051ad830618543eb8736a34b469414851ab82ba03f28d4c15d01ed469636386d50cc542161f39084a34744bc0bf519f8dea15b42f4518f8c12463a8cec53b20d1466e37d83e909e9465e36086d10bd1462e08b8685093d461e37686210ccd459e37b8666a2cb022c0468022a2bf1bdc279515b85a640428acc63d04d1451e254836d07aa406a3e7c62d01be094a145c28b228d1d7e3af87cea2a706cc70e51478df242aa89fcc891df206dc707509980be05dc84c51379a3207bc7074d219c323cdc0f78d209e8703c423649f79c4227dc7a150299a9a20047f483a5205102f606080bd02c944ae8118d6f071a3ff2889c3cf07d544260038011010943f6174810d02c943de82291a4a1b7444c30950d383c22d3a84ace111a36078475b48bf81be22fa848c2bd038e456a7fdc1c7057a19cc083913f053a1d7c3b34ff180be3c9e2c481d69e470b548cf4ef582d644fa778c10d21cd298e30086248af313347fd45778aee14042bc4a61812a065c10d4a5d81a603640114a5b880211a2527c043031125be2e2896e9497035c0a14a438f321f0251cc21d212927ae06f89ea946702dc1114a2781e211aa4f5c4d905c218b410e82510eb61af24e0c6c9093d25be04c821a917f18b412848bda2561e5a395c72b0f391f8e250874d82aa0f2a3a5c15509411cb604c90d283eb00f488841f382aa028a085ca4b03e6298c08583d107ba1d2a0f9ca4b22a6042a096c5a90bd9042e0f9810b025a3c1439689eb2352290c15e8a39021a4044052807b03ea40740eb472d83e6020c39641f38e9a042c39687e314c21bc427a84bf22a22974525810b03e51f8e396807d010225bc09690c51486292c45f88bd096e1bac8af88068e9b1d344f547e18a2618923a6c96f021604b48628f050596) (q (ReplayFast.packedGroup 6 0x30346178c2918362fc41c684850a4600cc54c8a9d063211dc3b98aa10f3e19ac14391e90e822ef2000c445089a10445d3800116b62d945b08b5f0a4600cc1d187e5090a1dcc3bc879f0f6e47a45a98601016e089c14f8b59024a12ea000cba70d3e10442268445000201bc270815909be051403b8be717c62f7c5f58bc9090a04944c98621133101de018852500ee1f941ac8c2080ef00c429287730efa1e7c38a873b23de05fc0da81ab036e092c1c6805700f206245ea8bcf090a01da125cbcd045e092a03bd1e900ee092e5b88bc1176a09543a04077871a015c03b4189824a2bfa000c0310a4a138427181eb0d3e2f245ea8bd1179e2f3424287e50ee61cf43c1879f06e647a427c84fd17620ff41fc8741000211641258bcb1bae06245b74c45a2021952621c6cd0d8a137426f84d1027a1a9a620c4410e2d30f60af878901ed25ae524896b0956291a61dc41b152130e629c9124986b0e3418c499989ba137c4cb8477133130ce22184088e3307a438c4b9389c2137c271837906ee00645b5c513081d0dfe26f84e300d6164c1bf4b198c02089a580c4df09c60de41bb80090a060c8a35ac6b509d9293e27084df0e191fa601c91a306311f961d183188fb7057c07e47c58baa13b23dcc1630a721e86834809c8f0b057c07b475f85b61aaa2ead0e50ba91cfe339875f14711cce899876a8e5f001c28090508e3b02e4207471b846a2c62204c4e109be102238bc5ff21d91c4e09f84d0881302e4204470d86261dd2381c4df09c619b62c383768a5315f429490788c2f3c5468e45a3851a42aa2d0c04f0fb5155e8808650865b1bbc33640598506099a01acc5d004a155c64d8059065a14b420882470bea1c6c01a4189835606222abc03f015e31221b9c05707220dca27fc1ef0f890ffe1ff82370472310a1ffcc4b048e317a1f6c54706710dc6838870480b3016419640cf87da1294067432d807e312202ccc9b00b2317208fc6790935033e24d848507222a42066c4851521016621285f5004a091c29680cd00b241da066c4250bea14b4123816d0c2e1fac39d87c500ea291202cd0d1006b1fa430b40278b260df2001c03d007e14ec29c831b0a6a00a40038009004a000c21284191e71000e00191f31bb9000e0018c57082e3142001c5030a3e00d406680cf0006373c1bd83511b8e0eec1b18dd48007140c28f850100b2000c20b8dca80070df41bd81b703de05fc398835109061e7c20b85f500060ffc22b833b1b7d000e1a88417000636fc0db81ef02fe1ce4389802707763742067cdcd06f60d446e283bb06c6374a066c0cd1bce105c6ef40cd819e362402cc4171b0900d6674841719c900a6012800b0012001c61e8029006a338c02c83651bbd016628285030a3e140402c80cd06ca3612066c363019a37540678dcf06f60eec1a88dc6819f06dc0f7817f0e721c4c6b940cd836e07bc0bf87350fa21cc40b6830b0bea033408f8351019d047e2be83930f92155c2d040cf87da36f419d9073044903362fa81b703de05fc398879f06fa120c1fc845706760d446c840598a06147c28080590e6203340db8b6a819b0d8c6c48d831af217d405880cd1b020dec1dd83511afd033602b857d07260d446bf833906760ebc22b837120a60fea02cc5030a020c2c3cf80591b1235e42fa8173016247a41fd848308ae0df419d8d811afe015c022870080b31e7c281851f036e07bc0bf87390e2601646d691e91ae6120c1be8dce80b3147c3c183630a06016411b8da5019a0d446d040cd8a020ce48f883af1b46015c2be8c5280b317d40f781b702fe1cdc3eb87390e2618543238da90f3e47a46b9848306fa372a01ac51f061631546218c57186617d402c816d0a0a147c11b8243047a312c6278c4d044a089c12a8293053e311462385410afe1cbc52740298a0a140c28f8501004a002c0048007015e00d42fa8029019a31c461a811f18c6033c3d3879f0e8e1f94196823918be089c149829f149e316a196c5f5238a31aa067c30b07f60ff422b848306760df46338c690a7e015c2be839312260cb438340cd8bea02bc185816d048e033461f80cf07f60ff422b848306760df461c8c3b0a7e15f483d84fe819f091c3cf87e50c2d033612385f5019a1e9c3cf873b0fca1ee42b18614819b03342fa80af07f6115c19d8cc508b23362066c2470bea01665808704805317d4282851f0a02033402c8029048e1c0a014c5f5015e147c28080cf0e1a08e42d190d10f4a00a438b470d86c6140c2808e2d0e3a1e843c28733072638ac1bd83bb0e191cce1b18e2d0a020d44714833923e20ebc71580570afa0dc238ec3fb08ae0cec386c3511c51168e3f48732819f17d40578e370472033c3f4871c819f02bc86880291d01016628f80cf0b4617d405785050a06147c280811f22da089c0d881b906a2016208fc24523c2047c3f490d120ed0166185870d0e8a1e941fd83fd08ae120c19d837d00b11c365c98255227d168e280851f019e17d405785050a060c2c39f8245047e089411385a30f4e0fec1fe845709060cec1be835100b30a4c71e8e471cce397c12a829f072637cc70289130a8207a402c45a38526092c3a3870d0b462e4c12a8e431c76293c14f8dfe97270a4c6fc8a4f1bde0a7c6f44a4f8afe07a46b0473f815e4794280851f019e1cce2fa80af0e3b) (ReplayFast.packedGroup 6 0x1c2a290c9cf08ee274227ec4e109be13ee2ff840e886707d4621411d89c2138c08e441d89c2138c5ca8dd716d9104e02f81d687ef04dc81e40cd88360e2406643f5888a10221b9c53920d10dbe1a6834317cd0cbe589837f163d0c2611282b68497293c5cd40b1981a121460d400180021c0c0588b2d049602c4000837f174e2d341b78b65065e2d6c6198b6116c643bc1b9830916d10dce29086470bea1c643e9861286df0dcc5ad832f86b22d8a184c44d1601092e5b380b180022e9c058836f065e2d1c12583091726306a125c4e109c6150429f824a86130c241bf81f70a4a05b426f84e307ea15ec1bb430986fe07dc018873106122c1a1fac30b20b21f246b085f90bea0a4c5de84f918610cbe597836f0afe0154000837f016207dc0188ba70a4a05b4037820309be138c5c9837906ee2e6c008850b0a0642fc5ca853f065e0e9c1d28ba3224a2e42197c30b09c2137c2718a0d140e282c1fb832f07ea1c1a1b9c44916010dbe000837f16f107de0f781e1170902c6381800080db137426f836e800300043c28b5100da00c45d38525172e2eac0f780b1072615f40fb40b186122b6a036c031174e149461c8b9101621df439d86a317160dcc0f5824300d902c661c81250d3a02c21b9c69d17590dbe09d84d08613149483f424b9802375c5b941738b120762092c43f081102c60588ba6823b2d2c6eb8b5c81630d645f38c071856304c2108c34800301bc0ac800101622d0c59d814107222d245d386c509ba1b4c59f86630c8e0494067c98909562a92058c001016205cc18480cf072230cc36286d309be198c08e824b06de12142098ab486df30742148a96849713740928aa501ae12ac4c4412589be2a8208ec39109be304c2428aa0819f02c4000817306120e446198ba709be0dbc067824b0c8e1914609848506e6047420e812509dd107626f84e307b22a2a092c7c70ede137c08e826b01ae260c57e812505e629fc14489cb036e2d8a08ec11d01ae260a1b9c4dd09be2a72125c4dd09be30ac60e8485153a138426f84771531033e26e84e109be033c6158c1d0826092a067cba70d9a191c609841d019d0dbe1b786490c8e2f0a1b7cc2b0c9a2f12184cba7180e0d9457943058e560eda0b9c173174e06265f3836515d105ce36980010d8a198c0588ba7060a05cc3238b9e82e706240b94305974e0d64615424b890a2acc23b8aac831300cc29184fb0a8214fc0c4843321b61f920c4c4e109c62dd46eb8c0282e70e8c0198523060a138426f8189181e30ac21387e50ee61e0c125830906261dd42048bbf02e61f2455084dd09c60dbc55584ab01ae262a184c4df089e30742428ab48497138426f84fd0be60dcc38e8c1c831300cc29186cd0d8a137426f84330fca1de43eb8189089e2ad455b84ab0c2626442f985f70bea1aa416a84bb176d0626219852309c2137c05c840f0be6184a058cba718420d9457f4079807e4442000cba7000202c43c4818900f22fac1c68033174e148c38b8c1700ae0c2427084df09c6092c5478a911512244c18c83f507ee0dbc3b987010f920104197853c84971c5c60b8415184101e60c486cd0e12148c38a824b00f101de26e84df095e01da125c717084e304a03cc3910e2e01bc03c824b18351c5620d80ce8e130e4438b806f0d9a13740ac84df17c612140678a9d096a260c0a2869f05b62fc450681ef16b50fe687285d283131c5c0378c0518122f7c1d1841b03123034125c4dd02b2137c5488a930956092c4bf41898e2e30146048bdf08360e8c36686c509ba137c2cb818915222a4c50484ab0ebe25fa125c69f028902c638b806f02b2137c5a18b3b02822cf424280b1131a104c59f40b196762d0c38b8b3d090a0e4436680cf09ba137c03bc4b5153901b6292803103050006597841100de2e9c0b18159089a1114000806d07f202c403b81e90afe092c27c82931ac21d0c3a28be317be2fac3848372849715fc290805502e21114226841117460e9c1258c0517be2ed42fc803306321dcc3be879f0e8d092e03c8be3090a0dcc3c387a323d22eca03cc3a700660c643b987770f061f4403c40b1974e1044226844500020fe402a81710496308460b8c0917d60c2c2c0852300660e3418c87730efa41643cf871509f22eec05885f907f600143e48459008214f629e90bf17f51c561498d6103c22d92125cba708221134222800107f201540b8806f02b2058c03686cd0e2a30146038bdf0a4600cc1d183190ee61df43cf873d09fa1d1c1258bb48e8f1114602830b180e104405883fb000a11640208bf3217e0c3c2888a5c8e7b1e7c82c830b00aa05c439e84f9176a02c42fc83fb000a1f2422c80410a7a42fc5f9473d852635840f08b5e8e2b160438a8be3090a0dcc3c587870e8e1e8c8f48bb309f20a4c6b081e116b51c562c083910a4600cc18c87730f060dcc5cd44f98c0212ee05b822687f31b340ac8b7d16fe2e045c185230066121461a87730eee1e0c3cf87d123d201e45bd8b850497180405b82270d3e0ad2000c445089a104436284dd09c21b4c26f800100ee092c5f38be317be2fac24288010afa2a6454e837308ee1e1c55087a30cd60a1c8f487411765092e5d183050ffe1ddc3e887730f062e9c2908079172d06260f78b5e80f315f41b9905f03de2d8203bcba70d8a137427086d309be)))) (q (q (ReplayFast.packedGroup 6 0x360630082249aff02441e446558dca19526bac08d00a135ce0258cf8978b2f1473f4d719ffe08dc7b04cb39ae20d641b28cb29ae33f041ad8cb699a33f447de835d19692f8e2c681da8efb1df45f18cd09adb152c19a40ed811a03b40284d358a0234d2305c6010c1535860bb82029aab35046aa89509a8312046a04d5588ea250a6a0c4791279347605b8d1c999f0b4c6674d358a06171a699c0c91b71347668e91649a5f059c16489e3041a049a10fc1670592087c4f14d1d8a32089267cc6d90d961b5c3618cf88b7f1b6436b805b80ba016c0b242138db21b5c10882130b7d337636c86d719ba310c83e4461817e0a84111404980920ce20a7c629064e053c230413580ba04d268ac58d03ad342610e88be9a0b276423a89d69a07019c0b24cf9a1d6068a2abc47d0aad33ce097808499e3056c07e4ced844e09a2675c313061a113a305c60b08a533a648588f907aa23f2306c02101721832673c4cd23353396264919a968f037413444eb89aa2d1c2754ce3a23a09a266ec58d03a9335e13581bc999f130c08c4ccd899e1e6a662d14d135d290e1ec8327148613ba2a1c5430ae5290e52191829987005419c4cbd82ea06fa658c08907b218b2654d15d0139326e072828301f9321605b91b893c7059c16482f292b705d40de495992b6256415f89e292b70b2415d895a977b04540eb4729977a1ca2640c15b0145315e0ad80a084431b2c368822118ae09a2634c0e301f931962aa866298b7040c16190ce98af054c15b4c558c3a1a92629c58d082531462a1856e8e0317043804c4f801e00740424c4d81ce46fa625c3d10145221e189830f08c9182e0bc83130c161472442c885110e1472440c87f1102147209ac1350109312613a8abe988f0394622c28701f9306e13d899c956b08e471847f18fe2288c23a8a1c8fe3120423c8a1a8ea715742b189b08ea305dc0ba8ab48d6717fc312465788064372329c6570d66194a2abc6e30c2212cc2ab464f82d60b2460d4249843a18ac124864f0ea20534622464f84921d443a9875d0fe20a6c358864e988b1d541284c3f8dc62d722a0c54109d1288661f8a20985f11ac61784649887018c0eb4c3f8f26266261ec9932342266261ac4a302a611b245ec0890c5b037c193862d117930ce20981d700c602722abc55709cd1fe62638d7085c7135c171473f81e209a2171c2e30e7d1c9e39384ec8ebf1d7c73a8d83047238b22a0d0b10a810ffe1ff87f8986331bc11b8ca8917b22f41dc4c2f81d61032250c4a10936044c2054c29858e2d2a60dc4b7183530863758c1ba26a1dc25cac6e709dd2e0e37384e68e8f1d1c5ca414f829e0ee237fc6ff170516fe2df8164982f1204604c3d91695301601c831898070aa40b24c0187ca13da556c6e7155a13ba5fdc0bf02c92fce7d08d351a5e0e2c6994beb997a33341c68c3e97c740341a28fee97ab0e2c3f34181807206025e5d1c30e692f166ee82351f252f0e5e08cd9198a0d0465e4bc197823f7c1a78ffc97830d141ad901287ff0ffc62b823519592ef63ab82509777375c85b821497670ce404a82149757012c0d04b959cd235fc11c8e288187030c1344b939cb6340c1c68e7095ff1b8c57f4ab7956e39c472d83891d092e16027819e84b3012c12c47f987fe31ca32ac2f30ff219525c1ccd7208e32ea2dfc1550b7e08525bec2a1044d2dee36186d10cd52de6830816496cb2d944f8826d14092dd6144828d0aed2dce0038b7084b309640d04b6f96de2dcc632834118cd2dce1a7835b1ca12d2e0b58b4a96e30174099808496df31ac72b83451cc12db65b689a68b7f0a8c03385be96db0c9c4d54b6584e209ec4f64b5d82d22bfa5a9c15b01392d2e3758f250ee12d1e339908c968702f42074b138d861b443314aff89022bce62284ee95b7062c02c4abf8c56195255bcab71cb20e3c7294ab787160e847374ab5811e0852556c7c10fba1732555caab1ca60e4c67b4aab874a0e2c67d4a9782aa0272532d00520560e346ba43bd877a356a3a2c02b0e890dc60188370944f00c480b4529871614a2505c04b21ed281e37491688e5702fc39544eb82d213aa2bec4ab0af927460198c34865b0ba419644ff82da13fa4e7c2e523a1266604491909327041c8c249918dfa42aa0c8c0ed03212636165914a80ef12e403b405981ca01624c5c6f110091dc63758770922707f47f84807812242123ffc4df14c91f9643a83d910fd1f4e248837c8f9316fc0e947c78276036a059c0b301b51ede31f8a268f47150c2a286dc84a318ac128478b80be016c357478789da290c1dc4783821e127a306c6d10d961834881477d8efa0d5c1a58fdc8efb330c19f8cba8ef3152c19c4267809205920c8c19104cd1dde0dc91528eeb02340b2475f8ebe08d41238f868ebf375411b8da48e8f1d1c11b82351b8d1d1e6d082471ee11d160d4873da3a6014a395c15902ae463c113471d89c602440b244eb895613aa38cc71907420e2c7e647199f7e0e3c7dc471589aa136455f470985ae4312380c5bd0a391ae636583ca8c8b1bac403461380be07622fcc6c30d961a922f9c6ed0cc515fe37c85a28afb04142a0c169025514fe3e3876f213514f6123823916a5149627084df096e12ac54c441d89ba138426f8981132612a44ca436f987a0dbc20e452388b246c2246c48d0d72) (q (ReplayFast.packedGroup 6 0x309423f8ac29e5b135426b84db15520f4479b8f2d07993cde26a84d709b602445544f2f81220f2a796c5b91e293c960aa84a28e9b19e4251474b878e0f24365874a893b126c24e86cb0e993c7608b917a986b2b2436e4bff986a0f1a33ec67d0d02147219fcbff067e2fb201fc03f06453c5e26d84d909aa2a6c55383df100e2af2566c4d30a8e153c56686dc9e2b2a741ef8ac088db1b441e0846c9e271bbc2f64b2787360e7c191803d164d3c462c3851c96530e745944b039de214d41af8363984a0d84581435f86be0d8c57d4ef19de22b9e5f2836115cd3bc61ab835315f530861cb8c268e5318cc86e40ad8dce13b2055c16b184102a605580a9015a1ca2777c61b0c3e1c0276dc2eb0c6a1b726b1c5bb1ac5009e03580269db30f9c04790651d9f013c7674ed58ad2159428e4d9fa082068a6becd7d048e08dc6cf4ecf8aa60ce2761c63b08d519de15286769afb35f411c8e269d83142c28185749d7f0d046474ebb8a5a46b25bccb7920c9024e008809303424192301c6070c061b72759c53920a13a9604986ae9d4715240d045fd8bfa17ec36e4e9d8cf60ada74cc5310add3a2e2d485ea9d1318c4317851c9d0b16a48cf4db5850e36d273fc6330cc539d61e885ee9ce718842f94e718dda1a925d0c2d90e9127ce00d837c884f2e845c4842713e539be1f391509ccf1b3c8d48139026e1aaa720c61b0be537fe319846a93d709b44f54c939bfe324c79a835d1e2537fe6ff836506b232326b6c3351ada29b62a786dc947b1e8c2b74a378b42086c2e28d6c937f15744df44fb88aa13ec22844078bfe101a4f9ca3d146e279c15d89f2946f0b1c15e8a36947b27f45368a3c998714446614e3788e224da705c50d00910a6e0bc80e101ca0a6a3dbc03f063d175636586bf0bd103c637083e30ba9030e07887b720e6162c0614e078d7e1b243314e038dca05ac84d84811e49380636586bf0bd937b62b485650ce9376e2b3856b0ce90dbe1b78ba69acf1bdc27b4d638ada1bd42f74d4f851a18923e2c6e702d21f12686c30f1a19282e05d8a0a9a8f05ac7fd4d3f8de238da5c2c5b3230510ce81f84328ff319e43fc46578c6e195a2c5c55317090ef62c583bc9a270b54778430589b60c123bcc3bf0ef134362a5851c9707351c1c3c387072e0e7c1c28d4494e3033c550464d8c92192c3268f4083cf079c69f4a01940237b453881e11a4d202667e8b831ace078473941e783ce202267ac58b06ed0e1e67a838707323faa67acd4f0702358a404c80919ea078c686480983de344a21bc809086e10bc20a8dda99ef14c42d54497896212dc559406980d2125c08c4c6198c2077c0f58d0e995f33dc6574df78bba02926eac5db01492e0e67e8ed487f31b9c1fc8b829a2315340ce45d38dce43a42e94c6f98de37520d8c1b1191133f667e81e31a2133f667e81e91c0d30ce04e808f186537b650081e314e1344e0f481f11c0133de6898e0b03d23402657ced91ade07847404c7d96a603f22e3c54b077e171a63bcc6f229131d677c8eef06ba3222637d1291ba5318670181e519ed06e60bb8200836b09fc13b89ec836706cc63a41af836e06d46378c59035e31820dac1b9036a069c63e41b998ee32ba0dbc1b1037206b40d98df6836306dc6f681b11c8106de0db81a91d4539862a6819e98ef06ac63b4cb79d7e078c79b4c979cc2325c65b8c5c9cc3398484f8dea9cc306dc0d48e9c9c97325c0da8c5c9bdf002c8f54cb7836e06ac63a4c799bde32dc63181ab18f137be7308e4b036237ba730c1a9036e3a9264ccc991cb731740f18c829ca3324c74c81a91c31393678e8f13068a324a3becc910ef9391e6f28c919922390e1b0835319193246648835b1e2137966f28f2a9c7b3cbc0f18ebc9c7711e423f892c9c3b3c7464983511e6915060b485409bbb3b0478481df1c3934166828c911e5a0d747884d059a0a0d541b18c8c9a0b325c1ab8f168e8b32040f980a30e3a0122021c0430e89247e15f8ddc87bb34141ee83e3123d341648d83df1295275668284790902275271bc4c909e9344e0f18d129c0b084468a4de599260d5c7894de39bca378a6fcc6ff1bf237fe64b835b1e2d37ce6f98e1c9bf30d948238c8c9be73b040f18f3e9bd33ae40f18e129bcf38540f18eba9bcb40e476181df1c3d378e75b8f0b03c638425fdc16917f51cce37487332295377e2558a909bbb040c2604dcb82ce372a1e9c6e707a534fe69f8ecf03c239326ebc00d003602121e9c3e10b3a0f4a2eacb950aba17526eac6e905ed374e37485d28c933bdc79a86491e712f8e0b58bbd8dd613bc84e8ef48ec30ac45de90e68eb729dc0e38a2c85c3072c169820083ff01bc0ff429b844a146469442518db21b5c2c681db17c6018c0b2414d85c218ac138821d0d7a1d6c3b08251029a0a6a6a6c4c30d4920066a6902910020e9c1d18fea98ab130c62a4cd182ee07fa659ccb319a137460b584ee9b9b1b6436b8d732232068a327c6eb0c9d2bce371862908ee2bca6e5c62b04ea19525aec6e307b22d726e3c33300a137160b382c90ca9370e05c844e98ab1b2c3618c54986b1b2c3688c3497f7040c2a04b7d8db21b5c368826902ca2df436c86d701762fea050c09107ca02826dfc6e905e52f8e0338be29b5708745344d918a22145c2e34d878dca0bca6c1c4ab14fd) (ReplayFast.packedGroup 6 0xf4420183c117d90cc658183d106aa0cc41a9833f15ce0d7c1a384d309aa0d2449984471de10d4e1898311061e2ffa1a4c70106c2308433e851d06ea0f2c0b085c10db90cc619f835515ce0d7c1a384d709a613541e889471566251421e844717da0cc41a98b030e0214741a486c90daa18cc51e9067070a3cba1a4c46902b605741e5858f0db90cfe1aa8ae7068e135c26984d507a20d244a28363067e0cc41e08403070a2b0219fc355068e0f4419f85ff17d90cfe1e884d715ce13541a48947128a0d541af8ab3067e1c041e6815b06c60d1c5f68ec308820e141cd8a9c867f0d1c29d8533067d0d8e573834909ae0d7c26a8ab306aa195c573834906c6135426b8945128e1c041c0436389ae13541b18a9c87030f44797434986aa2b9c1af834709aa0f441a4849d0e960c4c2ff8401066224cc79783470b7a34342c383808693024433c84d3068e0d541cb83d106920dd4188839d15da14721cec00d0a1230921cbc5ff093e054c0ab846d0bf90d56573835f068e135c26984d909aa0f4455c893d12762abc1cb861d0cf2188c38087e306ea14741ce83cd0a9e2b3436e8355239a2b221cec4d509b22b9c49e893b06be2abc1a386230c3a135c55c83d1072e19e438087e307863c5a1cbc35f15ce135426c8aaf09ae130c55c435f87a213dc1af839d0c8610441a383d1078a12841cb8f2f09b2135426b8ab915360d8c2638995068e1a742088679127624f41e887010bfe296425180c902261acc8dc878917050e5e26c84d506be0f441a3839d0c8610441e284a115361a741cb853320ea124e1ef8abc872f135c26a84d906be2ae41a3839d0c8610441e284a109262a6c26389950d3a19e438a86b30f12298c1598a7914b20b0c5e3839717ad1c5626b84d509b20d7c55c8347073a190c20883c50942131c4ca80c914b11ace1a38b45073e0e5c586903f166d128626b84d509b22ae433c86ab0a6e2a6c250899509722f4c359918b14f20b0c52c46b388221aca250c10f0ffe2ff40a143c589ae135426c8ab90cf20d1c1e886a10d3e0f1454d839b0a76448c5938b2918590f1625085ff09390e761af8411068e135c26984d909aa2b9c55c893d12761c541ce899514b203241e286791dde186c30f86a1150e12845fe8375158a29aa543c6791dde186c30f86a120c612840ab837514d7421c36e43c595ce13641af84d5073a265452c80c90e2a135c55c8411068e134c5438ac716662ff41e284d709aa136455c8a6b0e822ebc10e8a7915f7045c34282b2878b18d46db80e50c0212ec08b8f1d211e0f140b242fd851a0bf2543c2c9150e186c30f8d4f05f90e76573835f09b2135426983470822135c55c893d12761c5408786791dde187c3fc87ff098e0dd45fe90870286050436e869f1ccd0d7e048835e872b0d1c60f8395073a2f94591853b22451706364846315750e6e1cd8be9072e30b21cdc39507362fba2c3c53b0646003428e43498b820cc41e6433f867e0d541a48bd886bf0d1c1af85870da22bec2ff90dc95f71b4444385bd08220d1c6178afb0a760c8c0068d0c95f70d1c57d83810e01161e1af834709a60f441e583cd08060cc41a384110c6e161c1e884f70b2e135c26a83d115832a741ef906715812bee26b84d507a213dc4a246378a760c722c3c311068e18dc29b858713e518de2088bef184e10bc20a8b4521e230621c2c3110a6e3c421afc41106be2c0c18e8385062e2e3a201c5fd0bfe2bea1c2c3d1079a0cc41e5837506220d1c26984d50c6e100c28e838515f717ec0ae8468880713542014637862217fc248851d09ea246a1afcb03068e0f4431b85ff0da2221c2de85c106be1472576c53b070314cc1a94363868e14dc29d836318160e045f746378da22fb423483c10d710d7e1e8835f0b720f72201c3d109ee246a1c2c67d0dba0f2c31b83750a390d8e1c2839717b90d862868511066230821a3c607068d0d7e25f84f4868f0d7c1b1834706c22bb21b1cbf706962bea1afc40306be151c1b1440388062c0c61a8338989b14741ba8f2e98431c041e383cd06ea056c761851c88073134610840308022c0c18e8ef0989b2c0c1e88c4c98432c0c1e88c21189b3c5c626854706a641a485c4c4d96060cec61ac007184b414477846b982a6056c35c84a29843039c1e88bed08d2100c3648abb0daa07cc2698164957705541e184a28807136c26b84d515762aa420180911841100e55d84031595308626a8abb09ae0f4420184d91572136c5548bed066225144a38b030796308423486c10c6e14742c38a9d07be17b45604c2189ae135426c80e715712fb6233846502b61b441e64acb89ae135426c8ab90da2437255dcacb09b2135c57386fb15760f7c54c4ae787a213da565c40321ba0f4436084f6841b083417949f393e61472303c3d103a10d4e1af835288070f440e8840286a730941a98bec8807136c26b84d51552024462684d709aa136455c8f2d08c6136c5548331128a0c4c58183d107962a741ef8ac1080614742c3860715ce2b0e83480a48c0f0d4c610440389ae135454e84d91572134c201860715962acc18e8ac3062e1bd461a4acb89ae135426c8ab908062acc269847f15961bbc3014c4d89ae135426c8ab91e5a118c4a284db15520c4c1af8b030d8616e4380840315663cdc2a18c4d18a13cde26b84d50cc6))) (q (q (ReplayFast.packedGroup 6 0xfee2c1858922850f2e33b82f90db90f16376866a873f186c30f851c870b11f423789d686fb2a0423b8a7c80cb024403243718dde17ba18dc78b01090c2e36086d10bdd09de2d4820083fb01bc04f4171812216e41f383ca82db16240fe8612822709dc51740eb8dde4452062c0e5175502be3fa8e1f03d6349a02ac63f0e7d011677582351b3100d61e28e5c805f3ed42018d3680530a0c8e44027804e1cb41bc40058a1a14142b74003874a3b7c1d38003000a00a43db4005800a3632014c321089214d47cb4003805200141c983a7005e000c01a8449069a3e4201ac34d1b5100be1a88029800a0e7c1c983a7006a01140148f83005e3692022cda1005e3db201acf791b4600be22487b6805347c41dd9051000e00248ed8338800b0e7c1c98005001200d401490510a6a3dbc7c291f11ef500a61d38393073e00a40028009006a0114208802f018e01bc828853b018a01ac02a91f11f0e3e04716875f19fa02ba02ac41100aa3dac71487470c8e17d40f78eba818b00bc7bb80eb1c5502be32385f51d750116828804508763da47bf91f11ee901160b68f82806b00d4718834f18bd00d60228029006a10ec00280090822091c27f87370fae031405790551f19031629385d7015f149c8ef4045805200d42238f95069e32b201ac3a7194e0e9c18d400580520e7c1c983a7018a142c01a800508763de47c18f9106fa0dc4826400586163b8c01a8005015e01140148411074e3e44718844702263e52057c0051ed603141d383930052001405787ed070902be281850b00aa4144003833907763dda002c035018a140c285802907260e9c0029051000e0d3c02a833907763de42238f7c80ab3db42238f70800b00d405780c50052104401783930bea10941c28e2b1c52164c6fe817100aa00121c2c5030a1641447158371800e0eec19c430b873e3b82002c30b008a116400287a707f500d601483a7018a140c653843b088e329401a9050818b00a41d380c506e2329c21d8ca486e30314014837108763b8a1b8c3a707260e7c06286071ef20dec1dd837086fb0d3c7b640c5873e0e4c1d380c51ef23e0c1bd83bb194e0dc67b6831b869e3e42062c029088e02bc20880c7073e0314716875f144d03160148411088e0314828803506360e4c1b887ed1efa0e147b843719c560e14714431b808a0c6c089834f1c610c6e1a78f94818b0e7c1c9853b0a6a03147be8f871f3647c47b8834d1f2903160148535073e0e4c1d380c50c0e0c6c21d8f971f220d340b6431b8a6a3dd47c691f11ed20d347c4416d9ef247c47b640c5861a00a418d8509018a008c020853508220e7c1c981131c5638b48f885fa822702bc185802f02da091c27f837118461cc2062c0290a6a14ec28f8501082200bc1c983a7080a03147bb8f751c563dec075cf7d0bea07bc32382471d75031600980a7018e0df424180c501d60cec2fd81131f2a3e6c1a68f708bf738d4718834d1c51044e12384ff0e621cdc3cf87d702263e342ebcf890c8e1862202c43b080a0df47bc40298052002c18f4425848e289a014c4250bae17ec063859700de42ec18e8637063e00a47c483651f19175e35986930bf60e4c1d386b90bae42ec1b28f7a8d6717ec1d38f9106ca42ec7cb44258d260e4c1d386b30d723e2421286371f291ae67bb85d71f211ace3498393074e10c420c86b30d72175c31b8f7c8d7318dc7cc46b38c6e3e3a349c5050639181e7c18f730fa63dfa2fdc393074e000a2ebc4910819000e18e831f0a06329c651800900061f4c65245c3846e090c1238d9c8b83170411a82411ead17066d9822f1b59062e0c5821a8b1f18d46da4587857e452a2b8c6f905f9153e32f81bc89ef0b5c17f44f1843a3d12250c4e12325127e16b8748892712e462d414b86da19cc083899309261ed40a58799076d10ae22a87d308a510a621584291b311276254836d092713b42e1848e88db08e47104441965a14f45b4440383d23b220e9d05b1331018e0e980631a050ff60d381a9191106ce0d98e9087bb23e447b8022879b1444284856e878f05dc5008872878b35f47b282351b750f0e28585030ae10f0628885090ae10e7628585030add0e6e29a85470ae90e5e88185e8872b00ac029438587760dea155c0e505d60aaa1c0c0e505d618fc155c6dd04d20aac39543638b6622f21b0c4e109c60cfa1afc03b23950d561f080ac822717d41fe40c5822603121a9c6fd0bd10d1e0418144867f151c19a43318c0e3bc41988637068d0cc626a833109b62c0c26c8aa709ae2aa41a383d10802111c8348c570bae270452d406580ca0dea198cb0306621b041af888707a20d541a9833f0d860d841b183dd18990d8e377833086bf13641aa84d506622a6c377849286a70d5419884d709aa1bbc78a43498a6615ba19fc3310de2135419f84d707a20cc436183470bfe136455c851301220f2c85086c107a2315c234433f868e17fc19886c30d7e1b0426c84d507a20cfc1a4849f0f06054c1a9835506be11a41ca8aaf132a12e460a8419082a2d043c48be886bf0d5419886bf068e17fc1a4849f02a61b0426c84d508d22a6a1aac3d1069213c21a9c61d068d0d261988693068d0cfe1e38abb07950cc61a383d115ce0d5419885ff0bf60cfc1a486b908d10d261a385ff09a62b2c201433f868e0cc42ff835509a6) (ReplayFast.packedGroup 6 0xc0c412816904520f4425b84e90f7a1c8418883131e3a047c261879911b9097618188250296224400e8515061a003c188831303ae21c412e89071e3a047c26188dd120223e404281c7062e01d4687425d829622441a188fd052a242c181882502d208a41e887290042005c00e800f095613a43dd879304b90d0e14a890b060620940b48729029622441878807121e23e42d883d2860708a41e8829512161ca40a58891061e0c443fc8907060623f4403890f11f216c4254834310e216741fc434382962244172830f060623f4403890f0b620a5448586e706221fe4483822911f212a41e8872909ce1eec26a84e301220f3c1a188dd0ce61f2c37c89110d960b6c666830311fa138c048830f06220f3c1a188dd0ff2241c14a890b045223e425483d10e52201c48786e709ce1eec3d886d106262404401846512050d0e00e800f1a260a6c87e430386221fe4483822907a20a5448587290296224400e8515075e0eac46e867b1e460b54086834311f20fac0eb84cf060626640418f3112021e5c3d483ac8757052c44883110ff2241c11483d1052a242c0108017003a003c1ee83a9895230f21a1c01d0a2a3c8c16a810d068e075a181c4cf12020c5c47c4229852a242c186830f062235fc47e83d911f208a441287f9120e0db48a38fe3099e0c5c480422991f20a54485830f062235fc47e83d90296224404485b30e52135417285190042005c186850f062605a425b84e90f761e4c1dc8999064e241c4818f1d023e130c21c8f430452240408081a3118e0c5c3858ea7049a3d7214ac329120e23e4187831107e21224194890711f2052c448830f06220f441f483e5121e23f42d8808906da26643ca87930f1e1f641d58295104a12c4181875f0b2e1ac41d485cd062e0d0c48084c9200d0a562448329120e23e40a588910a0e007428a84cd0af2170c0ed88dd0b5630f416d829487570ca448388f90de20fcc1d584ad09962402244c8f90a0e1454186830f00de0fcc6738083121e21c42d5859d17850fce194890711f2209425883ab8652241c47c830f06220eac1f8cd7f1a7e23f4480836d07e50eae194890711f2052c44883d107ca23f44cc836d0f2a1e3c1d5831707e21324480429591ba1464010830d06220e441d18ed11f720a541138f5a88730c44189874c875b104425283110626183c34486a10872128c063871285c312b44cc836d0f2a1e4c35a87b30f760eac27684e9082a1ac4244425d93320f720a5c25d02961c2462790888297007428a831106260b840a589071e3a0eb448791390b5207621d6c14b120e047c47c83110626130c48084a51e3a237412e88250afa242c0b483550f7a1c8424988ac82970974412857d121605a417086b911fa12ac1ec872909d21ef43c783ad0296243a1d6c5970b5223e4438836d00ea0eb20a5c6b911fa23e41b6857d19d20b842cc86a304ba209448584ab02d2165c28385150b9216bc37383550b56052c3de88dd0f1e072c0ff83ac8b330974412857d12160b8435c88fd0042005c00e800f07b21c5425581690e5213a43dd87b10b2e0c3418783111fd2401c80d87df06861adc8138aad0bc2243a2bec6f109e61ae447e88f90652241c1b6857c85c3097441286b911fa0b8447c8329120e0db425883f10afb132448083f391f223f4186830f06220c4c3a543f1861a0c3c1888fe9200e0d146654329897e047a181c80b06060c3418783110626170c26484bf1202241c18b836d1fb63fac7f28d4506560ca42cc859b07e20fcc03980710e0d0b86188830d11f20074007825d05c202145c1882510e201d448584b70d7233a40b4851506260fac394913909d207643de8f1d0e42241c057857c85c3008400b801d001e0f74485825d104a12dc0b482e111ba1ae447e83d50e5213a43de87210f761ec44c98907023e130c3ccc90118b622b212ed1410a0e14543cc85ab011e431c18887f9120e1e9c43886b911fa0bb400e85150b76443c89c818b03b223e44288d1306da09723ccc08f218e0c443fc89070f4e21c435c88fd05da007428a88f906da1e642dd910f2272062c0ec88511a260976456825d02f62d7a3ccc6b9218e23f447c88710f32243a3d3c7a7003a145489c81d90a3200841128d128f4f431c43886b911fa141c28a890f11f216ac3ccc59d06221fe448388f906da3ca22e1c30d0622200447c45c18b8617023c8c25b03411e3665c8c9d046e318a3c5c6f321550bee16c82fa845b3a1c719822d1c7d1e0e7738f3d046e386a08fc3110626047a3afcd2523421f7a3a5c3171fb60c9c8fa89028df30c3c37c46b58f1a1e443c987c10d6a0eda394c313090211d4488872912051cfe254814a81e3244424080f08e2b0db41ee47018c4233aa37cc6270c52469c48146b98b8a0c3c1888099079d1ace187831323e91a4e189847b08fe11c44a8872912791a361c689148c7f090c718461fa2c61edc0a0461b983626ca303caab172517ee37e82812155175e240847b150916e624c82db023108c611882430b8108c61188d89046635e2118c231048a38e22c2c6970d1a1b722c1c48114a5149e1f385ea89ff0a04131448382d212ac3934033890633ec0198e52890700c401c8d448877164415281da806b35f401a44258b06161436e43718b760dc2202cde11b0a08dc6d4425d84ba300a201c635230d)) (q (ReplayFast.packedGroup 6 0xc3c1888313203e1164804408783c20bbc1c6808680af015c11dc6b31a82132471d40578d66005c02b845d128608ec264892c8477046c11d83af88be0eba11dc41100420c34007823b085e036c6d7445f859222d222ec0570236005c010830d001e0c4c22e845f091203c416482cb1166036c43484370d3a0812244c11b0a32008400790cd0912036c24582810449122e2518241099512262b8810a88bf132402b445d80ae005c17784c90236021c217868d03c110be010800f0626104422e405782361acc00b8021001e0c4c02b8439085e07841778087071a245422ec23b082a036c6d8442f82360c44189845d126e15c407882bf085e239222ec11b06220c4c23789510ae203c415f842f11dd10e6349892c885f3c74268423b861a0c4c20c842f1f75015e359805704760f2626189388477015c23a823a876b3f9422c8fda85eb0c3c18883131cbe1164735429386220c4c14984591cd63724121844b20410a4e18783111cbe36f4121844b2015021e186830f0626021a11dc4c3128d021e7dd84591f6d015e3598017094a0c3c188810500ae08ec4a8893d12521ae445082e50ae203c40b383ab0872253437483b505ea0f441498087079110e61878806876b0bbc0f086b91142281c1c9891c87570b2445c423b80ae1acc00b84a502d208ec23a8943124e1ae444d830505960afc43d88e90c421bb433d89171e621a9c49f8597068716c41f085d2860b0c3c1888d7f07a2295a177c30f062634e422c8d3a8527135c18783130eda1d940a8845f08ba3f2211dc0f10ae2355202bc6b3002e12940e48951127a247431083af06da078408285190a0e1454287816705960afc44088ef0cf63cc44a683d700ae466445041e1861e0c441898fc708b23f2a0e4c1c908ea245a0e4c169020a0f540e480f103c215c402b894283930f541b68169020a1bac27687bb0f6208ec3c981c884771bac0b4830d0626250c3108453018e1c9c164848c83c3052c0788571114d0726247848b0d6e11641da405786da0b944cc85b301121e5418287b308ba122a018d0c901e1005e359869b0d4210e400b8031126e24b428c802100ae15f411282870c6a199a02bc6a30872005c0188937125a12241a189150a32008418683110c0e091c11e84a307562fca018ce3b002f13ac018813b002e20c423b84c91071005e244844b0062015c84b81c905120be428c8021044a005c28782ef0296068c01881e108ee132c747823b100a217a11dc1a9190d078600b850f05de052c0d188cf1136216416b8187122e21ec03a8d06839314640108225061a0c3c0e4864b1e8e0d047a441c98a3200841128f4f0afa09c446740578276031c15c84a501e209ec372816705e61db4392829308ee0782018c489057212941888313006209ac27580c70276015c078823b050e20fc274876d0e4a44340e488f51e3a2522274c77113c6254436f8804847704ec02b80f1018e09ac15c84a5047620c40b382930e421d9c178429386220c4c88681c911d23c7449c423b81e20ae42528311062608ec45f881d02ce0bc43b68725221a07244618f1d11a108ee07882b90eb21d5439287650ee2078615c84a50d3620142618839128e07260b381050251015e28c80170a1e0bbc1448281051a052c43181a11386236445381871d1d00c624484390a32008411d82250062100c4a140318d4214640108227053e0a4c1868311062613a402b8459204235ac73d8ed700623fe202bc30d061e0c448058d591fc239a4769803180ae0e34018852f03c216040e4831889d30c34187831109d215e4296823d1f4e34c47638f9f00ae27440f08581039307243b94579861e3852274c30d06261164274823d1caa33fc70487430d4639e2274c30d06260d047d1423b89120c3c18985790476132c225857d047a13a22bec30f06263e3c22c8f708af31224186831109d6112c351891717e6181c11e8f7d1a5a0e347b244eb8d4243e211dc30f0626128c265823b09d33d2422c8f4a89970c3c1898e2f08b238a2251c30f0626369c22c8da0891310e43508489091b1acc45a44898a320084244822508f211d408588b9050e18d48b3445f8f62136422c845f09191226244830f06220c4c23c83411ece38a47b48d2b1ee214bc2fa911713a11226186830f06263d7c22c8f58887310441fcc021061a003c18986a10f8e10da1f9ccb71c310fc60ac86dc87bb07bc72441818a5e06021e9c52f0fd10ee606b8450875f15c40784303a2560c0c7f383931a950eb686280f087570a1c11243438042003c3e3430387160e946af429588a61a84228425d861a0c3c72642298a5e05fa078c021002e007400783dd052a242c181882502d208a41e8872902962244010830d001e12dc27487bb0f260d0c483899911fa22b4078825d1202134406d83171a6503c6187809106220f3c2d68807121e0a544858303104a05a4078425d84ba0eac46e82d3061e0a544858729060620940b4822907a212dc27487bb0f26052c4488343120e266447e809106220f3c403890f0dce1b2c2d686d11f4a1f043ee86210d4e165c63285cc87570c3c14a890b0e520c0c412816904520f4425b84e90f761e4c0a588910686241c4cc88fd01220c441e788ad100e243c37385ad0eba0b9428c8021052613ac16182270df228e44888db7118d0d0e14a890b0e52) (ReplayFast.packedGroup 6 0x9261cc888d02f209ac1448889108e087412488a3093e21940bd8e0c84930e6444688a5043a211c11e812902f217242af83c104923d540bd82d710c904a6094823d8732223444482c3047904a6094823da18e204a094c6f3215622240948399111a05d414082891116211c10e823d02f6219416b849f047f0f0463c423d82f23832094c179111204a41238239047e0a3471141299112046c1cc888d02f2007c0ba800d0252036c146858f111608746bc823d1b3504a64c5889f025208b625b88928253262c44f81690c1e22241cc888d020605e40ba81290e461c7c3ab875d051a163c8c3888b0c6628e444c889d1a12130c11e822c873305e40bb82cf05610a2e08b828a871b213c4238861109a203415f8a06813f003c06a916122ca01ec04f438795120f6c54a4329801e0294051808d22f10c4e3718abe86230b64865430f85660abc2c88412861b176c2f185fc860b441c29042fd9b2610a46ca42f58f6e03da177c2ef127611c449942ef88f611d4495429b801e19fc3418ed4852708dc75d428b82f205dc34282b684bb347c78783a51e5108ee14682fa845716cc65841e18dea168a018c6eb0061074e0fc867683932f0c2f08df883670fbc5cd41838b62074c6e9414b8dea15b4332411f87fa06ca07ac39908423592078c67b05a63cc2043c62b04ea194203aca6521fe3fb41c98d5080af1c647e78fc307123f5a019c26b215500c629f8dd080433ad470781e31df500762d98a42802f1bec1f485ec801f097435980310296007400b803122be24d402b88390042003c08f8947095e01d2018c087006500762728d55006211bc02b801d029620ba00ec0f10956052c018846f00ae1464010801d001e036c45981c90306089414d828701e9072600b830f0626072422c8dd9046a39da0e4cdc1046a398a0c1c017061e0c4c7c584591ed9052e00b870081e303c4018846f002e0c34189844f023e24c2078c03108de005c08f8621126100c600b830d062600c4496844f0c4200c4496808793163552018c0170062104402b88310042003c25a807581b6005c1868313207636e420c8ff480af01d402b801722be10e4238801722be015c22e407580ae00ce00b8033030601d423990f512a101d687a893480af005c1868313077100ce00b814b006343d449e4017802e015c3598031061e00cc4038929064e0c34786835b191d015e3598475006100ce359803108ea141c28780330ae60c341878df88067005c3598d550d2624d44a68075002e1acc6aa828f117200c448e83df00660a2c64d805701e101d614780870da21b0c07f844b0ccd00ce18783131f5211647d74017a29a1acc0188017099211e471b401789921bdc00b86b300620c3c188807500660c9c19482ef06da08ac1ad8cc080eb1acc2388030802f01d449091270d6600c400b806f094a20a4238857f188e245407888cb097a1ba448c88af020a09b410f40758476248a018c017003a003c03a80f10062072416b8084839301d41d640318062005c09e807501e224f42678571029500c600b813d006201d600b806f094a22d40e4893d0dd607840a5894304f6133c4188075043d07860e4893d116a129428c80210526089446781e105760b244748d1310610a4e143840308710786182892704da0f6405541c9922e22d400b8021061a0c4c89384c9106246e449682c9019210dc35083171b5d060e2378477126d052e496847d1285021e187831107d602441e74075820a0f2202bc26d11a900be14780fe802f052c00b8693126a00bc22b8d5500ea015c3518697099e021c17e8839075603c20a5c475005d01d600b802f08ea247202bc30d061e0c4c02b81c904560e4c1498d4880af0c3c189814b03c20e346b484591aad005e017801708e2132448a4017805e132400b81c900ae08aa00bc4c9005e005c02bc6f106520bbc1b68471006730044924017899200bc2178017061a0c3c188803305ea015c0f0822b00ea1a7429783290d460bbc043822f03061cdc3eb838708f20d0430c900a870f08ac188831307de10b4810429388b2350a115c30d061e0c4418983b483930e941c5805682970c3418783131fee11647ef4057861e0c441898d5308b23572017c6b3029624f40179127106100be0a5893d005e24b423f894300ae245c496847f12861bdc60089270392122c1b68329127107261fc892c829700bc23d892c80af0ae41d7402f802e015c15c84a5003a1454186831106261a8435184cf0992130c2298831127a24e448b80c702d2041430383870e4e1bac371814b01e2250c16782d7116a076c43d828d046e08ac017405780ae13246aa4057891220c425286430ae203c426484c3127a24e40e4892708be0c1200bc0170d66015c14984891061122e18683110626122a244c4a5061a0c4418984cf224e1fe4496893d122e24e423e89430ae203c42448305124e0db4245cfcb082a3ee2244c519224e24f423e89430ae203c4010801d001e22d415d88e91a26089414d8c448527015c21782930912133c4144489923a11bc48a4293802e015c21780870526133c349845d88ea24d2149c4a5061a0c4c41c846f08ee20bc41f857101e205ac37684c30c4220d422980c710320b1c15d8293102220841b6867b10561a9c79886b90b2e20f41a18814885f13248938471105d0bbe238893083c3))))) (q (q (q (ReplayFast.packedGroup 6 0x5e40bb82b10142207c06e86f1076a205c15d84f71045036e00f800d1316036a050c0a1049204ac07a850902ea14442b7828f037904ae0dc812b0142092438480dd0de205e40bb82b1015a081c668820100de165c65e884d109e21841c681030dd20f4426084a509e906e609580a10e1205e40bb82b102ea06fc42682bf109d04ae05081a5049205d464b80f58a1214442b940a1825603740bc8177056202b428d801f0a12006c28b800d1bae0824436886f10e609c4050887506f606e4672919b07d221dc19184a5097e2e0c43e840d0d3a0db461e8fb901ea3f2a0dcc87302f205dc158886d015a142428b85ab110606e41eb887d096230f2104cdd7025605e40bb82b107f2236c138821e83731bc48aa412ba19203761e3870901ba05e40bb82b10256208c16188da825703740bc8177056204ac40f82bb102d04ae0bc81770562037415f82c9115103761e3817701ba06e4095881b0e1209dc46288d707562322095c3c7037205e40bb82b10256207c104870911b508260bc81770562092447883ab11bd04ae095823c83ff3bd4859820e825704ac1e381b9047e0f7c0568209041613541728177052e0874126827703fd08fe0b581690e12208a0ffc6e7117506e606e83c7025605e40bb82b1015a0b940ba88ed106e234c08183df04021c2412485971212252c50381670dd216c41988e930412093206ec3c7025605e40bb82b1015a0ee406e890911da20dc124894b0b621ba42c3876f03fe246c0bc817500aa24ec26c8177056223b405682e5123e129425c84b11266251433c879b129e18a435e829907bd037606e83c7025606e414b83de837305e40bb82b10371037609580ad02ea03741048e928373106440f40dd81ba0a0c1314151904612dc47b40dd87720f1c1f784d5077205e40ba83c7015a0b9412481b90b2e0d0c0b58ef50eda054406e82690c6a08fa1a1c0ad0686208a0dcc1b9078d0fbe427824907dd0f1e095817902ee0ac4056817507fa21b4407887f020605a420183df1d260a641058209084221ac1e390c510dd108610e8866880705e40bb82b107690f1e26a80ad05ca05e40ba86eb1dea1db43b28151078e1f2a1fec17902ee0ac41da8dd7043d04ae862812a87df203443083ab10a504ae201817902ee0ac41f780ad02ee08042cb85a90256208c4848343921a23dc0b48342825705dc10085a90b2e04ac21080ad02ea10bc1fe816b057e20ec413880d0b620f846fd8e8d034e31ba217c42102ee10ba095c42102ee04ac484842f906e0afc75b412b884205dc2178cd1040201bc2d484371046243447b810302d212dc1aa87bd0e4204ac161c2c3115510de2cb80ad02ea05ac1fe82bf1076209c2d883e119ae31ba217c40302f205dc15883ef87de21ba210c40302f205dc158886d103e23b420cc16902f205dc15880ad0402165c2d488df11e20d0e25b8342880707740bc817705620ed41fec1771d6d0fe6162821e87df09c475b43e3857609b427843df82f23b721e4c58f11090f1e3138b46877305e40ba84fe815b1d4405643b5876a0ee443682cd103d0ee616082c3101d0ed643388a9058a205a131c17902ea098a1d7c0e71bfd093e0ba8c96849b0a64126824f0f990eb615d8866874b3a7416e42f385e6251441b84af12650bce1798833094e20b2179c4ab096a24ba138c271101e0afc4364271857a0b2c40f41299106243415e88f0819335841e340ad819202b443281290a2e14242d582f2819302b443281291126228c2ce85170a1216ac06481791bae04dc6cb8e1f1dd208d44444129875e0e9406480ad10ca05dc094889f07d2466c351880882530e9444982710252223c00d851714ae12dc25483ad10250ebe1d280c904e202b4094888f1bae04f48cd889f076a0ebc05543b5819202b46eb813d2336227c449801b0a2e12a41d6c89d1cde0dec3fc43a59126032405683d1074a375c09e914f07690e9644983a5075a0ed644f83d51cde22521d6c0c90d461bbc8bf43a5815a2194179c177140108b60b58c76819309c4056886502ee087c0648de2843f05dc84a40c9815a142428b85ab015a04a444781790036145c064881311261d846738e6f111a227c44a837b0dd605ac1ea87f9113a041c339849c819302b408d8dd6815b02b41248893001e02b410f889f07d2466c37d822d1026146c0bc801f0a12145c288800d0b52132435084bf20ce225c06d8323111222744f9840d112a032401a836d1b9e10846e4421f815a0bcc11688130252223c37583b90b5222346b08889020601bc1d6821e85e708b440980ad094a12dc8cd889e845b0b6c12480ad815a0e9440940ad8252223c0b388a30dd2222416483ad05e61db43e183b50192225c4c5889f045a0f8c056422d91120ed40648897131608b444f43b587720ed444643b982f205dc16982b0876b04a444788890592059c45186e9075a0bcc3b68725221a08b444f8129111e2224164816711461ba41d682f30eda1c9444984931316225a1d7c889075b04a4447817504f609b4452858f11150eae1f084b714ad0e9616d839884e304a4447817902ee0ae4158827111190e660418cd084e30aec444424982ee09da11ec1751d2504a60bc8175025213fc44541298afe08f40948399111a05e40bb88a50492222410e82711e9e3d147628e230d3e0b5c7a681e310c9) (q (ReplayFast.packedGroup 6 0x215a1fcc17902ea0fe21fec1750a9e06fa1fcce8f1bd608dc74f43f18cbe46ea1f7c40108cd0f866cc8d8d046e35da064c8010191099e13180f683af0134133406b80d6164c0eb43df830a43ac2a4836e8473393c11c8e2487af054c09f83d580f601fc13143c9888a46f21ccc5110a1215d2028c5110a92151c0288022870315a414d83990231073e0ac8380807343540dd803b00ba02d40f991210bba17942f083e91cde15b42b3856b02a6172401c83c9007605540ab8159025e0a0c0d281530166073c32b82491986469c23386c9087e111435243c9866a08c46ba8022839f00ec0ab812f02b2055405983b5016a01740a9857b0a26145c4e1802300a20cd41e483d507ae073c114811908c60f7a1eac51704e216521e4c4570822077485a840107920f541f08ead1d523a84295859f23621e943ea43e1841614bc1ad8735238631fa1eacc5906b637c21e4c1dd0792384c1ad8c5c87930f24105852f06b61cc439a879f0fa2167c66991b119550f261e4804319190f262958f18807300ec0aa815702b204bc0dd83b503ba44840d283c90166104401c83e11ab500e61ea80391ffa32ec2958042807314bc01c8043199214a466c43d587aa395a1f0c57b1c320f84297852b1ff90f860218cbb19b22f2c10543df8986126a1ebc399055a04621eacc6b005a3a042948e6c879300ec1da81dd034a31ec7558df5005a082c1a287391d5e1c4419c804100a50f1e33c86a68773258c4b8897906c625ea1dac05d19e50eb636886c30cc9027e068809e875311bc5f1439f8a9629b2007c00f073d0e66007867c872f003c1cb4109801e04221c6c00f1bb50dee0078dec86db003c7444355801e3b521a1c00f0e9d0cc60079164862f003c8b042e1801e2972161c00f21310ac600791788533003c7f94297801e440a149c00f2001085e007821684ef003c8604271801e19d2074c00f01d1098e0078d28849b003c8274023801e008a124c00f0a39009e82e802719ea3a9211fc46d1c1908f62fb8292846308c42408475128108c64a78479127508ae36585ee8453055c1f841c98a0a072210fc2b90461084e33c8d4c8307084c0c1420f88ea08aa105c039045108263758dd083ff478c5a7418b8b76062a0f3c62f1c81074e02f81d283a305a439341c98a1a182a0a7c479029d06e6135864c8307163466e414784f6371209cc1791a39007623a801c825712e424b41298a9a3732087c6e5189103763968bba814332048ab4057823e37ac70781ad18b9015671e8e16803f006c15c80ad05b20b6c00f8ce71cde015c0e3886f10fe21d40b58ef50dd616cc044876d03fe1f0c0c3886b00aa13bc1ea887280ab05e40ba805510f221fc28d85090a2e144423b83c880af39bc67381791a26006c16c82b9015a05d446d88ed11c205ac2d9808903fe061c460805511ce015c5de84770b1e23ca02bc1791a2639bc6738208803f05d40bb8dfb1d1a06a4641401b815a05dc06e812b232a007c737801f02ee09dc050851700360dec3fc80dd10e621d443e836d1e05007e09480a10732220c06e90c510de007c43f8ef50eda1f0c0b585090a2e16ac4398355096612a443b887d228a043a00fc12901420e6400f80dd0a12006c28b800d03a20f942d5887306f6414402b401f81420e64862812b01ba02b428d801f0a12145c0bb800d099a133c26385ab064610340a38183038e079c7668ecb084604e46c54183814213342528399218a0374437888310e621fc1f08a56828f02b449788ff1266351c43b410f8142146c00f87ff098e043c20586ad088a050a095c17902ee0ac4095814707a207440dc4147815a05e40bb82b1025623c486288db11be037405085090036145c006814711da074426683e506f6238482887f90e32060c4754147815a05e40bb82b1025623c486288db0b62237c05080dd0a2e05ac52b8c77094a165c2ce8147010621b2095c17902ee0ac446f80dd0142006c28b8ce71cde2e84476837b0412236c3fc88eb0952295a06ec17902ee0ac406e83d103a2072409582bd037239bc104412ba18a03741e881d10256242447b8e6f07aa23ea104c8ed11c20f5446f41c9841221cc06e83d103a2082443f83e107aa220c737887481bb08240bc81770562037443680a1218e083a06ec0dd0b9204a610485090a2e05dc2d58de281bb0824050817902ee0ac400d85170252074406e820b1cde2e840e4837b0ff2087c46d816b11d9082e05685090a2e05dc47885ab038e18120e4c0dd014204a40e8823f00de05e40bb82b1015a006c28b8e6f17420dec3fc821f11da238446f88eb0112451c170823c82530284104817902ee0ac4056801b0a2e431c0948ce71cde0dec3fc820b19861424006905102ee40e40e4423f841205e40bb82b101ba08fc8628128847f02840bc81770562142400d8517001a339c7378ba120a20dec63087f9043e237c18b8617047b133c471421f815a0af447b890911f60ea448240dd841202840bc8177056202b400d851710da220c6738e6f10fe21d41bd88730ff20ea406e420f875a21ba105c86d10fe21d443983a910f9051e0a381451f5a20043c486ac84130e6405041b991e2237c1f088ec8257243447b83e112110376124887c81b7342c0ef8cee814304ac06d80a107bd036e09580dd01b6363a050c0a1102e04ac11a8e108257) (ReplayFast.packedGroup 6 0xb540a0838f14ee05b43869139074e28b424281c716fd051e26e84e3151a283c2708a9b02c60bc43b4876d0eae273c516910f030a1f3c534818b139a05ec5a84127800217840b181fc823b360c4bb40f987ea033e60384851825009e093827d019e03e40a3812b0dae058c26f84e306ee25744ab85b312ca107c013821b02f606145af83b30239033e09380f9028e00cc0af90a522fa04ac25286d702c6137426f8377083a260c4bb81b30b66033c4b284770316086c4b9818504ea1f3c3ac87c30f5e08241d89170824f00cc25280770622137c095822d09c608ec0938b5b0356115c5b0870306fe42d420d8b67169a2c440f48a088357138426f8409149e101c220412780ee04ac25286cd0d8a137c0d540f98256129436686c509be049c171822d070e08ec07c81ab960207d45af86a50e2e1e245b083a3165903e626f812b05c605642528127045a0e1c11d81ab01f20504204845716b62d84588837f08362d343818a0903d22d9a11dc23b094e28340bd89ca847728240bd89c881f3129436b86cd0d8a137426f84e3216a03e42048137019a006c35586a905fe27d47918d131226017c3a08a61062d03e627084df01f20e441bc870d072d03e609584df0e2e115c1cb823501f246ec3008bb707462ed207cc15f0cbe03e20d5c4df02560b8c2528127045a06ac11d843706de1e121bcc12b09c2137c1c8870d08ae0e9c12383a886df137c27190b50066129436686c509ba102409b80cd0d561aa44fa85a706de344c0c2840c835700cc36b86c50bd2137427082e3174e0e1c0ac84a5024e137c36686c509c619b421b842f0d52050c38b836f06f2115c0d589d4886f05640a08b17018e0002217c12707b704dc3c243a98746303a1c3c033024e0b8c252831083eb05640fa807902810c460b18c4b02b2187c366816302be1b1407b8311013a04dc35586a90bc244c41b7431195ea2f841ad8c1085c7049c13ec15f214908b652384a71489033626f8bcd179203345e74127828e00cc09584a506ee01dc20e81b31312049c116897704f6107a116c12b22fa107c13e8956824f051c20e812b094a00cc1bb80770366262423b895d045a25dc8be841f024e255a116c22d058e107a116c16b05be107409584a506ee01dc0d989890c521b8c23b84df13061b5c36284d309c619545a587710aaa0f443b285e70f9619b42438c0683671b34369879b230e10bc15c826b045a25da0a3c03302561b4c26f811b095614941bb8077141a06cc53f82cb028e2a848c3826b045b11d4604414789be11dc3148a4709be283436b86c504f6051c61485551ce906ce26f812b0956283408d80770a4a00cc369842f22fa107c55089cb08ee049e0bd8b62806704ac36984df0f0a031c0d9811b06ee01dc20f822d070610842558169153e28342d782cd05c629fc2178127154200042aa803315e50b8e36984df17c61ccc23b85551ce62a82093c1690da6137c2178aa108ee2e543de8721024e040c53a82cf17a108b626e8aa30da6031c50782cd0b5e08b42178aa50dc2138454d862909be2a7421b828905022734534817b05c62d641678a76845b137426f8a9d020a2a8c5078163150226340b3876d0e4a049c000855518961cca0d9c43906221e1409584e30366035c1ed85970752129c5048a95151229141c38a7b0b5e0b1c11643a98256137c5068a91148e29fc16383a888af137c5b08b5b019a2d7a1edc78501ae1024252812b062206cc36686c509c2134c26f84e30d560ae416a83a9152a2a3c5488a89070e29ec53984570dce16bc16f8ef50ce62d845f1876508b61f2a1d4c12b09c2137c27184a715322a7c5458a7f07b60ea222bc4e10da6137c2718a09152a2a3c5488a89148a29ec539817b0dce16bc3398d4713d627245148adb14cd0de62048c130256137c271878917ce033420d8c0714121c0c1bf90b5195d06ce26e84df153a138454d80d7081206cc54943118f0a129436686c501ae0c4416c823b06f21aa429b8624887304ac25284dd0da6137c1bb8077083a26144ae8987070616bc20f843912ee10bc4c484dd130a11dc5cf443989ba261436686c502d60b1c63b8be30b2e11dc3528621131110de36290aa885f0a348c340338d8a00ca211c12b09ba137c16e841f046a2edc14f8b8103c642b4507441f8256137426f896a874f30741238b608747121420f8a90872f137c59d8b3d019a2ce21c8c38f16922cb411b8b30871f14f45df823516d10e0e1ed898709562a7a03bc12b09be01dc1c184b51bbd0e0e4c184a712fd0de628985050b550dde09584dd09be138c5458a8d095625f2091c12b09ba137c54e8985090a048c5e7412b82562e5c1c183791732137427183ea8257137c271870302560dda1bcc37909c6137c1c88377172d0de627184df07220ddc1c1838f07120e5c1d185e106f244845f843a38dae1b142f687b917c10e5e1c486d70d8a17a43dc8b908723142c289851705321b14095837907220e5c606838917e10e5e1d0838f17bd0e4628185170a2644841cb437986f22cac1c88c0c86f30e9c1c78b1e8257140c26f84e3216a0de4095800920a104ae0958bf1074e2c72095c3a107462caa03bc4dd09be01dc4c78985095a265a03bc4dd09be01dc0958a928843149420e44198ada070a096c6ef02591036531858f0e81100e05688cd030e))) (q (q (ReplayFast.packedGroup 6 0x3da03bc001004e2e8c26e84df00ee2cfc09d84d115fa009c5d1844917ce029c5fc835d06c22e9a053c0271746112401b407780ee30ac1238b6280f30d640c440778002009c3508ba2800301e43ed8077004e2e8c0538ae315aa2b7c120860115a2112c05b91b9159e0fc400040a780f2009c5d180a7019602c403b802717462d8c06680010f0a2ee46428b24819b09045e840cb814e0d945d340b188961e12053c15f01ee01e429987db0cbe01dc0138ba30896298c5c34079975a2e2c1218b5080ef01dc1178b5080ef2e2c5a88237004e2e8c3508bac80b30e144ec4037806e2bf41a28be6806f0d3c1a08ae880670604297912f1809009e2528159004e00dc019834700ed00ce25280370d9a05643cd8a4b00b200cc09584dd09be108423b8a7080b3137c095803300b21b3401b86c5094a1aac20f84e30cda1aa40af8bd105fe047407b82c901f2260a02cc059006e12940ac8a4a80b3137c27186cd006e1b1425286ab0cda1aa409580770e2e07d40678c1318762f9a01bc02705b600dc15c8033004e04ac25286d70d9a058c36284df06ee01dc16b8621023a1a940b585970b5207ec1c186af00b212ac4c385af18ed016654f8983140e28aa01bc2b90066009c09584dd09be029c16b811d14e200cc0b5841f08420ddc013812b0dae1b1426f84770c5209ec32a8b4b0aaa0f441c185a90bcd00ce065803709ba04ac02c8a81149201e453b82bb0066137c54e84a502b2138c0a28bcf216a02c2065c037014f0b6c01340378256137403c8a7700b22a040198a4909be2a7425286cd0d8a138c03b898502ce029c55286210d4a19b401b40a785760b7c27084dd153618a413d86e51b0e029c3b2407989ba04ac02c8a810066292426f8a9d004e056403c898505a6456c164837f179e02c62428bcc80f31374095803309be2a7401384a502b2138c1688145216a00de01b8b9a8067137409580331502016601386c509ed00ce26e812b149e016453b8a4909c22a6c013816305be00cc15d8079154a18a437280a70eca278c2e88984814f137426f8a9d020e19cc2718a8d02c6134c3ae87cb053a16bc2d981c51546435c5164079894a1b3436284e109be01e4354879b080d01e626e812b004e2924527805914ee00cc15d84e3151a129436686c50da60b6c03b89850c42059c35285970b522a8c2d786e91b7e1dac73987dd0aaa173a02cc0270d9a056416982b2806704ac0af84dd0da609ac1328a6904da2922013c12b09ba009c52484df09c200cc386805909ba04ac0138a9d141e138c05890b5049600de2428b968067016425286cd0d8a1a9402c84dd0256009c26f84e3151a283c2708a9b00661b5c03c811b019a2ff420384fd188210440538013006e05ec4e6919f066e2a94193847917f100de5b38b5b165a00dc06587e6819b016426e84df0256009c54e8a0f024202c606680b106fe07dc5b381e9169902c605881ef01bd048603c805909ba137c0958027153a283c27190b50162037c0f68121090a2f3c5db8137046a2cf2090cbcd176a04dc11a8b3a819b2cac5888b2103c61214197407989ba009c09580770c422a9402c8a0f09be138c066807906fe42d450040cd804e04ac26e898500ee111427e8def02420334588412182422cba066c71b161d01e626e84df0256009c54e8a0f0066037c0bd89cd22fa137426f812b004e2a7402c80b1141e07bc4c281050d9a1b1425286ab150209ec3728d2f046a108c2428bb480b313740958027141e00cc252815909be138c33680590246049c6898a77058205042ff869f0c3a050c03c80cc8283137448d8147028229a20a3c6db0d9a057c36286d304d20f7c14c414189ba283c53b82c1043a1a7c5d841278246016426e812b004e246c50780330db61b340af86c502b21b4c03b89850c3a1a7c14c82cd17620acc1ef8a7704d236aa091c05909be138c33684dd0256009c54e8a0f00661b340b184e102b21c3409180c709f21d0406f817b139a062c0a089850d3e0b3409382b512262c6a0a0c03302c6062c25281590d3e3c8c48981448247137c270870d0282016426f84e30cda13740958027141e261434f82cd166a048c5e6414180b212940ac869f0285037e5af848516c1016626e812b004e00cc02c826b01be264454040df84d61374369827904f627340a58aa480b31374095802709be2a7436686c5094a1aa40d982b9141e00cc0b181410292016416c82d5150229dc17886730eca1d74848829d145a071486b40598256137401384e11536050406f8a6909be2a7436686c5094a1aa40d980330b4e1694271866d1236283c4c28059139a05ec5af8b57090a0a041438b6115022a9452786e5071e049c697405982c6057c369917d03160a0c02c819103260b7413290450491050626e812b004e137c54e86cd0d8a129435481b3057200cc271866d028206ac4c28127038e27348be8a8102ce051a0e3c07709ba137c0958027153a283c01986cd02b205ec5968b5f16220364242808516c2017c5279139169a0adc3ad41ab8d9a1b1425286a902c606aa0d9c105020e261416a8a7683570f6c04e4141804e1374095803309be138c3368a9d141e13840a08a8122fa27340bd838f16be1c3424283a68283031c01384dd02561b3436284a50d520ae401984df09c619b454e8a0f09c205640a38167130a) (ReplayFast.packedGroup 6 0x2740e38c4283cb385c0ef8ebc81b7425406d81eb03ca37ea106c1dd231a083211fceed1a3207ac70741ef8b4a169c1388360815f02bc7088d1b03de3c2a001c0030ada0a3c0e140638b6e003c589400380c6000c89c81dd047e070c0df8283057608ac13242bba2720a8c2f1868f04c10a8e2ea82658dde09860c28307053a2dcc1bc423fa2fa018c00181dd0ace08fc2ec91c7057607cc17f8c810506455c132423f8dde060c377856722fa018c001913903ba0fa404d85dd047e0a0c130803921b109860ee826100f604dc03f91a920ae0fcc118826684c30b741bb82e902563a720c1cc8103e60bfc0a281fd1c0207d4193877c80c7000c89c8063013a029404685e10bc606fc0e18283030508365bb90d31629060e0c283070d1e0a72031ca010007000c0318913221e0dcc0c181bb1925060e00180631226023c05185e10385018e00181dd013a2d4c047830c8007000c88785bb00c606ec18240638006443c031818d011e0bb409280fe80c74224001d17d03ba05dc00191c118a6104c8db850b0a06144c151806305063c4c04d90570761018e8db829f0826142c8e0820d232e07048b782d68007077403581d502ee0e4404e8b531886018c0c1850b0a06144c14f830502e20274024808b011a02941f483d116a60e4463e85e504d60a0c06783b101ee0c841708d21036643ec4fb84a504c2181c0018237021611fc2c1810a84c309841a38611154a191454143479526191453d4261821611fc52240039a2e000c774420d8ace15ac0de86ef15ae05dc62991b7054617b41a3836f04c20e1201ac20d006a0d6c1ff41078ad2159432d8106880b0c8407f43f58722046c63e43f1a0ae27541f943df990203da1edd10522b10f2e01d80fe871f0b74174838e828714c40a18574877301841e743b58e8e00d41a283fe876715240a542659bde099215dcc8105fe016c051835f22ed08fe0de8185047e0c1c5b882ba820b0ee42a08bfb020a29ba1d8c2490c82048a1d6c03b07690e261c4902287531b443618666874f151c761434785d2033c07c8346861b3c9c186918d011603321d1c36d0cc507562c881d4873f0ba416e42a580b602120eac2a503a90e5e34783268723058404e438f85ba09942d2831502810c1637785e884571afc115400180020cea02cc30500b10e1e023819a870b074c151837887070dbc1c0c05b02310dfe048809c86f304740a5437785ba37bc1128e9c86eb098c1b7432d8d220cb21b7c09b0199081e2dd8207015a0bb42d286ef0b4e1a3c1b0c315019d051e37681468437081c05682ed019e086c18a855103410d6608e81a086a70c5c07b43478cfe09221a0c4a10c760922106c405041a2ad47414339801e0eb2197c0bd08150cb634d80ce864f062c19c426585ba1a641328e9c862b18f431c82488623196432e80ce861b0a8c0338172849b179404d80cf010a1904126812685ff058405142f18d8e1b642f442e386da199212fc5510f2106060c283070256097c0c0824885bf023c03f8263024d0a6601d8125076a011a0c4c5a70dde0624343829885b70db4083410d87da043403b42d78346052c086c10d22110b462a881408593178405242c3824e442215dc1e902950aae37a8b7b0bdd0a7608e81a285330474124423f800e00ec07d81a2808b011411f4293949a25b452f85af0e6509f65b289e113ca09d408541438d1e050a13dd1a70fe1091e36086d10bd90116123804484f3379c7904277a26e3bea116c22d02150996095822484b3004c00a80110aca0e02125c499045109062c781e90aea15140b1423b855a076211cc1ed046b07ac6b7422d890211e452c421d85ce1bf40a1420d880a091c11a8f9483fb07ec2f59121014907ee1b980a483ef1d143be41f587ce419a0f4c2eb01ca03320ebc6270d82460457f41c7811e03320e2c5c1047235ea025c3750d023c941e740478096011c066412f816604bc06641b388d637fc89d41ab889646e20b2c5bb0dfa0b9c3a48991011e443c0b280cd02be09641a981938d1e04720b2d13913221d242dd86fd05ce0a8c033816502e6076488a865b1d81064613789b5021609d44db40018002075a0c5c001073d0626000830c83030004212417b800216120b2c0010795018e000806282c70004155415f80022de202dc00100b505660008d6c829700046cf414780023b6a059c001016505160008774828700043d1414180020cb2095c001231d049e00090fc824b000416140bd800202f2091c0010ff504860008292823b0004875411b800242f2083c00104ed03e6000909281bf00042f840cf80021b72066c00102c9032e3bb8e4a80b301644e940a782ce0afc106910c80f300043018b4280ef00040eb833880db14342828572804f11d45584001973e01dc03c8001161601b431b8ae88003057c07b8ad50a5a01e400080271746049457c85f5082e029c30a87eb0e76032c56a8001004e2e8c2198c39159e1c1458340a7804e2e8c0928af9082e029a03cc0271746057c036807915d101b618a806c81972ba4036c34100d902c60828482814f000426e84e114a611dc5284079889203da03bc16306ca0d3c5d3806d2242027201bc50d0c4900060138ba302be03dc0008449006e057c07b802717460004224807700db01e45d3836115de0d6c5ed40018002009c5d1815f00da)) (q (ReplayFast.packedGroup 6 0x5b20d0cc97009a096c00f81a50006162c0d083e904f638720d0cc97034a0614183822b223a1bbc08e404d803e06940268165052105ce2dd913902e60b440b6404d992e0694026401f834a007c0d08565018a03f40d2801f034215940628185060e0a1c07b8ea3011a011c1d6809c8343032c00f81a5050e06842dd8d1083430a1c37a85e903f6069400f9139011e0fec04e861302e618c40a04173834205cc88441fb834a007c143804d938a04cc6fc401f83fe325c00f85651cde047c63e80fd224201345b7401f992e15942b4914d1cde000c728801f0bba37dc74b8c9119021d142df87e5007a0c8c07b81eb9aea0b8200fc57f192e196c08d837b0282006c00f82dc83bf1fc413d86c9068107661b683a30d0e033a0dac007008e04d45b886ac835b05040ec41919422283c70189f88213006c084809b2091042604e80cd00fe0422093c1910bd5024e280850301262eac09381d882e744e4047910f01262eac09381728047008c23d847f1445002e307800a834f42bc3f84055860e01540d681a715a501de0da8a0504e627c202ac30715c206a45aa40239432120450b400380aa000c03b801b03f616942d38373004617842ec82ff040e151c3be4023841a01542d385a50dde07ec03b801b000607740f585db0136077c89c8613004619ec003821a83bf0dcc4898ddd0452077c75c835d190508a6709835d18b908360fd805506e601dc6458eff041a17841ab8f04841b07ec02a837300ee32ca103c2db221507ee02a81dd00ee036c2c48c3283db0b144b440a1857a0b2c4b3407783da07ec03b80a100aa1a7c34786f500060f9c2ed8373040e19945fa80ce83f70154050869f00ee07ea103c6310c660cd46fc41ed80aa028437a80771baa07b42f741fb861617ca0f6c0550d1e02846ea85a70b4a1bd403b83e70722033c318863306da0cd40068eb31bf1050e073853923a902860508e6f05b21bbc17380550d1e169c03b81dd028641a488483971bf1050e5a991d50285028603b80a103d701540c8c1fb1a09028602a868f0b4e169437780770bb6064417580cf062a003475980a0832301542d380770006064419083731951064614881910197032c89f4191832231d20a1c20d013a02341938df881430bac02a83e70bb6033c6fc8cc3062901de03b80550bc20bfc64085d90d1e046c07e407780aa177c001807705ce050a03bc05500ee178405081dd00ee07ac02a85d90bc207cc2988dd71bde0e3a0f5c055000607740b6891305aa081c88791091d45044e137811280ef0b2402ac07700aa17aa007c01b001e1a9a059c03b0165013602680e70679078e68082391a79060e1e5834280ab015437a80770305045e0e3911c80ab000c03b811700aa32641a5835704f20e6c0f6411780063b040ee811700ee104c88791050a6a391a0dbcfd3046a3a0208bc0a500ef045c62381170dea0f9c0ee81b703c60bc488a85e90b6e314c64c8df31bc601dc1a8827883c708a40db81dd22420f9c08b85651bc6078c0f581e4845317740db81dd022e05dc8e082290236164414d8612845307748e081d484433bfc1ad8c8a83ab026c0ea80fe80ef01dc3bc41eb87da01de5b9807683ab31a409241b7940206dc0bb811700c71bd42f485b500c506de08b800303ba159405781b70cee024c0ea41b78bba0fd408b419b855a033a099c19d0e5e066a089c191021609fc089411787d20f9c001811704521754178825f227204cc37e90ab0502378c04d81dd04c2325c0f583f122122dc4193803d03c904ce12f8c992272378c11481170136000c0ee81b703d203945b88133000e0b741828e6104422df20dbcde303ba0a441518021036e064212fc22905e2465c08b81dd00be0a140ee825e850b465c3778141222a345212fc1230c2508a600183e7022e08a40f18de307320774132910907da097a132c07b00fe04cc1ba425f822e08a489081e4849b0eb486c422980063b042ee85e5013607748e084130c26443c14c824d032e07a407d825f055a08a2126c5491d462eac16141ed9bd23c620f5c09b07a201ec03f813306de415c1c38263192e02b442a823110960d8c42b41e584f22f0c6f483451cb5078e5bb8ba903c62d3a0c6c5450c8105c61098382822f000c50081170b1a3b04182411794020774619410d971a2b641ae8ba4804705b4489805f05be0c6a005c6ef0d4d000e0f5800b0ada070c0df8003050a008c07cc3731bf1008e8e48ed91ac5002e005800303d60dcc68281eb0016000c1b981bf07ce3b3c6fc4003837e07ac001801b03ba17ac2938de301363b3c02f8e050bd237e4834803d0a0602142098613031a049c82180bb0045005e7848c8b06a23c02005c00b0bc207ac0f681bb221e244c0018373002e07947218de4802f3c1464583571dfd002e0f681bb221e07ac00181dd1bc6314c78981dd03da06ec88780031bc601ac0b881eb082616442898c53002e46dc02f91c10ace179408680f90506179400d81dd0c820934005807f0d561a9c112830f02a6045c268843d08cd07b6001801b038606f42b38185060e07b42f085df0bb207bc13241ed837a07ac00181dd1bc6017c70281ed1e2509960f98185060e40741d941ed83d6070c89081bd07ce3b3c0018265178607b45b742659e02322c1a28efe83d707745a98a970722000c06d80af0b12) (ReplayFast.packedGroup 6 0x66484189c70301019e00f8003000e26444d1800b133e09b44ce400b800e2644001806700e215540398e6f010e0fa40d38c9b0016288c5018a13011227ba005c00300e201cc0038067010e0fa40d383d10aaa26440058a0513da18ac1898aff0fde05243aa91d904a5002e001800700ce01c4039808707a20fa40d38e6f04122d2c3df82b90f5a1fcc0058a1513e245d48578a1c8113043c3fb87af22e642bc50d4087800e01cc4ad80a3014a022c046917705c2027c8f6407380e2155403380071322007c00189a313661b94377807307a20f9c1f485dd0bc2269c4d289af090205ac60b820915fe0ae43df86270d761fcc0a086531342183c39f83c7135901ce0018007003e39bc4d38cc507b23bca038c0070386019c0038991003e000c4d189b3024e0f441f48e03135d019e003801f00064534033856d135e01c41f390af13562db419f84751f5501c6001801f00ce15b48a689af000e39bc4d3802307b20ebc5b68fa880cf001c20c914d000e264400f8003134626bc375816b00e20f9c4d38067133600744d58633078901c600382aa80cf443c3a886ef223e44540c283070dde169c2d2818905c5008e8b583ec800f008c03883e71d9e019c0dd86ef000e023c88a80f90139001e011818500e20f9c767806703760a0c3778307000e175414e83791bf22a5c8ce81b4800f000c033807107a20f9c1f48283051e008c0ba81851d9e06ec37783070bb6169c2d281df000e277450989ef06c601cc50d4007800601c41f485db00460614183817507a20f9c767806703760a3c14482830dde16942d381df000e27ec4f689db0b66022431689ff00e7050c37f4007800601c41f485db00460614183826b02ea0f441f38ecf00ce0a3c14186ef0b4a169c0ef818916960ae40038551032a05ec0a08959021203cc1eb4007830a0c1c0ba81a3029609c40038a97026a1aa2033c023030a0c1c03386fd0e920a040b28d11033a438c0c985e880cf000c00f807107d226bc1f383d100460614183817504d6268c0b58087227216ec047807302be1784033810713663b040eb81ac80e7000c00f807107a20f9c1f480870b761bbc0118185060e05d488a807307f644e401181731865021e04980ea80e706640f7407180460614183805500e206ec14180a30456023c377829c80e3008c038854920c2045a038c02300aa1bbc1b8804c80ab061418381f3008d01360c28307223a4204115811c804709ac00f8003221e008c0f0917d0e920a04863899b108221144ce89b305720b3c4cf895305ca26843158103009a0f441f383e9134e26944d784db011216cc25b86e3090205a45ae8bfb0f0e07440a685590ab601c4039832b015219bc3388706809b000c8be801f03c226cc73789a7198a12041ec8f2a8047443c135801f000601541e883e707d2024c0758283004627b443789db140a27944fd8a0313f218ac240820f0aae27fc4fe80e7173a03dc85280d301b20134198905680470fa41f383d1221e000c0a989dd13de27a45118a13141e1b942d980fb12be278c3b4876d0f5a1fcc3b1814f170a266450d8325143e039c01180870c220fbc50b402387de008a07dc003221e0fa44ee83e7142616cc0448a0f14460f4407d81bf0aaa043c3fb8763076e26641b587f9143d03ee3f880e701f5054e1e88e0302a5002e00d85550bc20e34005865282a70fa41f383d10dde443c00189f113be28540858a11041e193c50e896101ce06fc2f080fb1812082415c87bb214e288207dd0a5004503ae13589a3134e03ac4d7409384d60a1c147899f133626744d189a7134a26bc375816b011216cc107864f1356254c1d783250f0e12a425989ad228a26a202ac093037e39bc051808d07da0152049c0931cde09ac00f80031346269c66280eb93660f6470140939cde443c135801f00064534143828f135e267c4cd89a30dd605ac4d3820f07b226ac1d78325170a1e743b782f6808b031c022405583fa1df2026c153054a2a5a00fc1a5009a03ac02a801f0a92024c07d8077075a2a5a03bc0c5008e071c0cf401f81d6264400f800302b2412c03b4159823e383a075c04d003e069407581850a924184183809304b64414760910b0a66045c2f285dd019e056489c808f02be30cc02f823a82b306141839081011a06d404e4117830a0c1c0f981168127013400f81a51d46438c0038011011a44e404e808501264412075c26b009a007c73781a5000603ac17585fb01ca05b41e883e90bca17740c8809b22420dbc1208163075a073c29986c904ae05643f883b513ca00c44f441918006007c075816d07d201340d2839901ca06820b6c0eb009a028c04682eb01ca029402d81a5003e0e64001914d033503ae026801f034a000c0ff839901d60fa40b6874903ee026c13281912212054c02e819a83ef000c00f80eb07d201340d2839916a6068604e808b011a066e07b8e5105c2008a0b6c0eb07d2007c001816d013609340c8c1ff20ae1fc4728416d8006007c07583d107d239bc02681a51d8205b45a9809d011a01941f6826b0322066c29a91d483372f0c12e838b07263a5461b40eb809a05b470081ff03fa03ac10e81f682db03ac3a4804d0bc202940ff8c8100b60d7c07b40eb803e0694148404d8196325c0c28307009a039412d81a1227216ec04781c7013a028c07585e30336)))) (q (q (ReplayFast.packedGroup 6 0x1ce4ac82c7014101c600d83d680cf144c0e4404b8ea2085a01cc5bd0095004e17681c6801f03042dc400d86fa2a0a003c45308aa13142074003a29a000c0078db700060bac00380390106020407286ef0b5200342f585d50bd203dc04d836f025e0ef405a8073070603c41698074801b000c072800f001a004c00385a90dde000c07280390102020c17585010a6603c4033809b00e20dba033c0070b52000c072811100cd01d60d586aa80e7084c2618445093501c607b80b502e204ba033c00f001a000c1238ce28073001c2d4803880c7006c18b813e80732a5c00182eb16a600e4007800d232e175413480770a0214340904039801e003400182eb000e029454b8b530bc23b040098533040602740e3808b01e2076a009c3db0ae9003e0338039001e004c37a800305d618d40038083013601f40bc808101d2033405f82b100e201d405f806280e31bd42ee8259019d018e31a8b190cc500e60078013007205e4031403980ce000c00986350dea003c0bc82eb000e1774067812b06aa1644101401380ce000c072800f05d6001c038800f00e6465c03383e7000603940bc800d05d6001c009836f017e0ac4113850d21aa095488780ed01860cd2009c00f00e6465c00180e5001a0bac00380130a16144c54b8077007233b2039c067001e003400180070bba179476080e505d601cc038c07106de01d615082a9040101ce07282eb00261cac1b7401384060274844801280cf000c072817900ce001a038c203053e0812033c329007302dc07b400f8b52001a006cc9b0007000c63e8007000600344ad808100fa0d0a006c00313220034089800d00ce15942b48039001a019c87180070b521bbc0fa80031322003c89080711986007c08f8b6e80e3001c007808100fa000c1a14067800e16a43778003132244542f485b50b6e344419c81af003d00360068007001e01f403380030732060a006c0670aca15a4006803985da1d442dd803905b5003603390e3000e16a4007807d0dde07d400181590019019e00385a90dde07d400191150bd23444007807d0362003202ac0bf019900360c190af001a02b201cc007039a44e2012c01b0661007e424884b04da213a00ec019022a0c22009c08b03b5003e5a9800301f9003642e884b10aa083c42b400b947e28c40858dcb12d9000e003800d0dde16a4007807d010202a4009856b224201cc04d800300360804133838d00723cc435591dd08961f82001c00f229a00340038013224201cc04d85550152020c0378709001609ac00182b905a601c401c88d3121222dc4a7883711da059c31586e50caa040c697913d0461003e37780070b5207d40068709034a4534005826b000617246b0809f003a0274844839116a6022c04680f705c2031c17a800f0ad60e346fb83ed040a080c169905d03b615ec28980930c4a47d435280b9094a0cc40128b6f003e2a045528a770dca029c4c2401f80ea14b40bf87350fa2167c5e08bea801f422403385e8801b003c0038709229a002c00182910aca196c32f856900aa448400685dd00e2048c16d80ad11a6217445b818707f1003e00385a90e12002c1488063229a05d464b885c8017003c00385a90016020403e86ef03ea09ac054801303764484039809b010e006c1318267071a00e479886d5173a0f24234801e810f001c890807301360f44054808300de1c2400182b905a601c40438b4b0072236c411815117f500e6003808100fa098c13380390199004e003808100fa16a43778e8b0baa0bc404d801300363cc4355826304ce112c0974013800e3a2c04d86ef0b5217a488a82f1010201f404182d3037e05d467c8d7304ce004c097838318aa084c3118296815316a4742856d013e0ff4589400b800e16a46b0800f04d6027c04e801d02b60584045808d01ee0b8417a80a507a2001c84485a90dde07d4384820504060ae4169843b20ba002c0ed83270bd2033c28180930366155431390fb094a02ac2eb8303150630fc4bb409f8ada018a049c5130b2206340674089a05e403c1a88cd4810f001c8908e6f010201f4039809b003e446c01c9056803f139419f8231003e098c0f5826680e739bc011c0230ef9019e54b8129037d003e003870900ce003c148801b06f6197c7984067800e0154041806f0dde16a40fa870904d6000c16981f9052244e4033865f0ad2448400683d1013617740398cc3075e021c1838b9d08ea100a043c65f0cb60ae4272826b02360cb433c8079089e0bcc17780ab020901ce0838071860e2e345a7852f00862b62006c00701021bbc2d481f5014632040968023011a03dc00682b102721832033c007010616a438486ef1d1617a41e88d11192e019c429880d109e193c4244067800e16a4031400f800e16a438486ef0bd2175414885b50b6e003a02ac0070b5235841c880a50e120a4402a85dd020d015600385a91ac21c240318290809b325474d81a91c35009e22880bd09f5007e23d8481004d0036006850920a21df200ec007010617445a9808b011a0d4a005c00716a609441014007803a326c00e800b000e2644001841904f9007600f8003198a007c00180071322268c00586eb00ce186c07282eb0006001c4c8801f134605ac42186f50b1e36dc02683e7134e3b3c1d789ab003a266c89c808f032e071c04e812521e5013602a804d0b76) (q (ReplayFast.packedGroup 6 0x26f202dc01701b23acc06984490886016403b80f3014e448402690690a12002c5fa805b05c20214001804f192e43d41f5810f026227547038e70801703cc1358c9b051e0a240df8185060e016c170804f23ea262c15c83d100060214116800a810b04c404280dd069e031203bc01701a6036407785090641016607981791466045408580ef06620e0406f404d802e036475984430892034c07980a7009a41a4890851f0a1204945fa82a503ba07e415890f500060fac087872d0f0601640998077050e08b40444059992e016401e4125993606fc0c28307054a07e40258124809b2a5c077817702ea3584500804d074a0a2442141279482191452f411585d205e4150833101bd043e07d80968217462c25d850520a103766188cde818b399480c82371edd02161a68365010a328411b8cc6807b3ac466a80431cf900c61498a3e8017002c5a581271475002e085800b14bd005e00b80f701c200c400d80e305622d4a00bcca9224232a4018801b007a099c02f80f701c603848ae90d903d2446c053810f0512031406e82af025200f482885010676005a087cca906e600c405390d922ba07a407b80e11952006c01e826700be031406e80e32352378c096899c818b045406040bf8ea626ca042c10f06ca0d34633401d8522381c05f82dd010a079c02f801c817f02fc1584031818a0a2407b80e301c2457486c81e9235202743d0803d0a0a142401882b104ce017c1d2400b8aba002a062c0a72352457486c80f703d2038409f80e3000602743d09121007a14042828509018a00c413382b1192e017c1d2828d008a050605e8df3133904fe1b98b52814f113429d9069195101d605389c300e9032e07480ca826b28c48b88a5882633ce477282371c3104be6368cdb046e329a096c219192d04ae0018860807700ec0974073859a01cc1608974825301cc51a81ed13c9015602a8222824f12dc4b440a181420bf479c84351e65049679d8c9506a23c7a090c2eb2349036e08f8c930a8e3a6414780da8097012c8e4411f9c9a047c1ad8ebe823f32341a78f0c82232e341ad8ad88133113c088840e80971cb40254095946e025404c83368097012c76785011765045e65f8237193d045611186090569044e04d91128223370c22a4105814a0dfc1f540f9862e099a014c029037d012e3968ecf0096382c10a40ef86620272076c43f21b9036e29880f8819b04c406640cb9c8a3d4411b8fc48183270c11280e101ed01a60608068816b31cc1198c5e814f029c057c0af046618fa057cf95045e3a0a053cfd51ea608dc724409781de025c6e340878c3a188c1244059937a11d44dd403f8a6a00fa010c0a700420164057866880b3008405380cb00b226cc04380af8f1203fa053c0211925024e2b08a248043008429a84048043008402c90af21aa33c48d580fd03d204740718ea300ae26ac7268471131626a202cc02100b2029c04986690dee1a742794093814e008402c85311ace178404940a780b2008405a8669014e04148af40a780b2008437b80b50cd618cc3188669236a435407f8cf122be03f400080e3014e1a8405740b580b2008407f915f016a14d489240b599e2435407e80e3235642bc08e80ff013a029e09281e480b3029c02c80210d4643d2053c0210602435467881e9022203f40718cf101fe46ac09283f31932029c1b28df2814f000c2bb40598042433486a8cf103d20164089823e80b3016405383731925029e00d812680b3006c0108127016a1784851403180aa0892010d0d501fe04548d5811700421e2c01880ed01b6006c334853721be2dec05381470b121d04808805881db1a7c33440db81fa03840108117006219a429b80ff16f646ac00d80a70c42162406d8123207900c63c580fd01ca044c073811513aa3bda010c02119e203fc0188137013900c608f80ff21aa412c08b8115003600c433490df0e820acc09380599346267c4ce83e3134100c600d811f01fe008406b8cf12356435482b904b0006045c08a8059022603b47d88fb3135e26c44d185cb0061047e17d802081db378c09080ec8043045c67880ff004219a404e80fd01c2047c31083f6823f00842bf8003188e435408f811721be03fc3348741056e045400d8127135e26c44a989a313420afc1d589a4824f378c057812180be060a08bccf1013a049c0018121235633c407f90d5007603f408b80e7024604741dc8084824f000c67883eb0145048e09b801b07a9048601080030169008608f878b022a03f407280e7004226bc4d989a3133e26ac13a84771ded00860898020823f05dc67880ff013a03f401d805f04c504762a38000822f0ea42998542822b032c02b8549018a03f2088c11304ed043e0b78c6a8213033c0c58640820f004408c8046820b14ec223831c81f741cc4e2846508ce15445d540f98a8e15ca076c1b701da078a078cd711cad03ae0758e5881db07c41ee40eba00608dc7b140e981d2090c1178f6481d339741198e2681bb087c0e240bb808a22c202ac0bb00a9030e2298455085612445b540bf82f2093c0228848817b042c2b189be816f1a2c70340b5878633da022c04507c102a628585030ae5029e37681d8814310a417e84311e79027e29880938ae6142c67b40878372192477c86471df901de2c5855301b901d67838f39048a364a007c2a7001d) (ReplayFast.packedGroup 6 0x1c409e851b000e144407291a921b245740178641004e1a5434580cf077a028a004c017000b00140018009188e15dc00c400999360016058801100fa002400d808104c6077400580030306099c06d80d305c20ca4002800f16ea15dc05480230402196c8ee801d1aea007c0ed838314b6025200fc2ad039600aa00ec65f0cc2196c87181cb0422041c08d824b092a113a007c0050022002400d80b1010201f413380030016060c06d8709014e0a42002c98b0022002400d80b1010201f413380d30652000c1f582e100160014199811e800b0024001800b002202c400d807d03060a3c040826701a60cc41318005192601441a440058012000c00580110162006c03e818301b608040ee808104c6099c06982e1051e0ca41f58045034a0f440208331082200c42aa81bb073a0014028896f003a35d457291dd138615bc19283bb077e0ab457d851f0212026436f84a5001e08b400f835b01d1003e057803906d20d9c007802c806300c408681bf007a16840354045834a010400d8331000632cc0dd800500a2025c4e1856f0a3e14cc022822d01960d6c3c640459c9232d403a800e807b0aa402a40398efe1e043d587c109ce04d2008c01118d242bc01c401f816a08bc1218cac802302c4005801101ce446c06c82a502222e72008c01101620024005803d01e603641d682a505ce0ba40118059003d00f607b80e30073002c010c11f2366324a008c98b002203cc144828f0012000c01086d5060e2e740c281bf007243741d384451d32022201cc2e9045a1fc40398b888043004406c80f3054a02c200fc2211e0d0046005800da23603dc07180bf023d002600482b90162003403e8cf10306028c0ba895b07a2015c4068709015a256c0ba8057025616c4427801f19121ccc1b28ef6801f05f43fe8394801b00243c580090042003416e82e91316002485780d301b202c4001895b037a0cc405180fd21aa060c0ea8061074a003c1f585c51415003e0018113023a012c0e0400d81fe0026005800301b60024384801100120774006800f004703cc14880b10c86002c2088003006201b432f80c100660dbc38e802280672e345ce91d706b602f2018c10d06de3412007c011016200240aa800d01a603cc0fc808100fa002c001801900a215cc28482e113160a4432f8003015207cc0ab83eb199e1cb422790e3001e35d4015c5c7023500660058c92801b0044079800904d6069414780190376003400ec0d301e602c4040807d03ba002c2088003079a0b8419883291aea037c0288307171a475c5a7856f041614bc8f8873900861dec5828bd515e1003600c80b100fa0204069815500a211840f98101034a031c0ee806f0016104400183cd0ade0b8428f8533008235d48f882d30232262c26186790426126c36f84010056007455b80dd00620034697898908f22602015c22d0065007601583d301ba00e400e402d86b600b4740838b1cd900ce01e8033156e31ac0168e56806705f439c8711072a32ec00e8032807300ac1e9835b07420132018c0f1003a00b41e98c6a803b0e841c44019816201f40df8175030a0b841838047032a013c05880d3065201f4005800313160b4c1f58119098600642228039010d0066001844f0bf201a4089401180121c240588009010201f4001801101ee099c07080e30a2214242b982910102188400e401181620024040807d00060a3c1338175079a06fa004c00b000600240aa808b011a024400880d902720b840bb83a505120a341e08cc31bf100468ae8009816200c402e800901be0b9c1cf4009816200c402e800b001246a402f801100ce0e941468044801302c402f805d003200240058289074a0b746c0908b022a114a018c0b106be00c2016c02d06321c3c029402b822e00ac39e406b8dfe0214116403181ee038c86c800b0162446c03591a900ce028c1e88031051a0be403c81d306b20b3c3e4407981ee038c8d480458432446c0018577192e0504022898b13a901162bb83f301262f12018c00b016246a413582b900060a441d2862113161bb414a84550426129403c80c5008a16b462985c50aaa049c01887c5015625a2035c28905ba02c4005800301ee436403380e101c63a74051817713160a3c1f580bf01d638141e7806b0186164c0c7808681d706fc4b7839d082502fe8d980950051022604480ed0d5902c60588c7c812702fc3a98092818b114c0908b131cfe01e2058c98b018a32a406980d9018e02c400d80ee81630a3414480030572029407783d10782093c42e812b101a1b9c058885b0516213408181d1096e214a062cca901a6036400580c481bb00f4075835b025d03160018a9701de05dc0bc801b074a036c10140bd95ba2c2411e8ad2814f39cc044c6c10d92348c22586a680ef06fc0ba80ee80cf03dc07280670181009e896802680b7000c082405980e604a2005c07700b2002c07e80e301c2016c15840778016008402c800b2242070a02ccc7d0017002c02c807b00fe035c133805b8a1241a202cc00b002f035c654400b802e0364069800b01460cc42849050809b32ac638823719c1002e00b80d90016029c2248eb30d59002e00b80d90886112406980f3014e000c02c804d00ee41a4890850900162fd415281f900b6022464b80fb13160fac3968133050e02f41168f34811326e44aa84b71316))) (q (q (ReplayFast.packedGroup 4 0x5d40bc8c97010a2122005c0011952034406a8076801304ec01280cc800f048c01d83f70049000600380090a6a00045614009800e0004051808d01220fb43be4007800e002400291ed00020f7a004c0010149001e000800523120c7c6824001800246a4003800523da0e42003c00903ba00045ce815d000a000c8d48a33007e2e3400580070aee190c019842d06b62c22003c0fd0cbe001c854400b971a057407e91a9146607745ce830702c21b5400281a5013a40f481b80b9169e4374105852f0e62010c3cf8add15ee105429180bf15d500260008391000a458c0864001800233c407f8005016631f2000c0050002458c00740018002002c0028003192615dc0368c470cbe0304006809f0012446c86c8035023a0cbc5e18f1b13ce29542ce8a44801b023404883ed023d0026059809c8003002c00280030012026c03e80810166099c88d90d90a22142400085731bf1002600180db0016422464985770cb6016c1f2915f00120cb4102400b800a002c8b1800b000a026c059800c80170014005800f96a60bd2005c05b07ca2a5c04e8b530026023408f83ed0051002669a8542800f140401b4005800a035c00580032236002403f807b214a03fc13380e10a22146c003800f2152324a007c00501ae002403f807b04ce4294070800b2236) (ReplayFast.packedGroup 3 0xc133800f051e0f32007c0010012002c03d807f000a000c09b813d04ce14440bc90a9014202ea004c0030016002407a809d001b0004045808d062e4572004c00b00020014001809d16a6022c0468ca9007e03540688009062e145c4ad800d19ee0194064400d81b63582003c0d1000d002e000800b010601ec03f8005001a034409183ad07ee051400d80f8801b00140059163000201ec03f826722360054010400b8016000465480d101aa0274000800500060554045808d011e0244678833100c6142428d8d910c4a02dc188400b800232a406880d50016027407780910a220122005c00b000232a406880d501de)) (q (ReplayFast.packedGroup 2 0xb9c0028b9d000e020c8dc83f70f12109c5c6400b80120004003800b00061b3c363800501a246e4354400b800200240018137072100268d48002800f0e44001c001000a002403f800701fe002400080050006034409183f70076006c00640038002002403d807f0006006c13340038002002403d807f0016) (ReplayFast.packedGroup 0 0xb00020024068800305d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24942 : (runProg 6 (evenMask 217) (s24942,get4 s24942 0) p24942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h72 h76 h82 h88 h90 h102 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24942 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,Z7764,(R u1 Z9 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5368,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2110,Z6596,Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z7191 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4300,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u76 Z1426 76),(R Z5721 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u36 Z2259 36),(R Z6778 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3164 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6018 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R (R Z7513 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z888,(R Z5159 u102 102),Z888,Z888⟩,⟨Z1925,Z6328,Z1925,Z1925⟩,⟨(R u49 Z2719 49),(R Z7045 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3656,(R Z7613 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4144,Z7807,(R u65 Z32 65)⟩,⟨Z1274,Z5410,Z1274,Z1274⟩,⟨Z2144,(R Z6676 u108 108),Z2144,Z2144⟩,⟨(R u126 Z3003 126),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4356,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1479,(R Z5809 u102 102),Z1479,Z1479⟩,⟨Z2345,(R Z6809 u68 68),Z2345,Z2345⟩,⟨(R u126 Z3222 126),Z7322,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z689,(R Z4612 u102 102),Z689,Z689⟩,⟨(R (R Z1761 u100 100) u102 102),Z6080,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R Z7537 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z967,Z5196,Z967,Z967⟩,⟨Z1941,(R (R Z6386 u24 24) u88 88),Z1941,Z1941⟩,⟨Z2776,Z7098,Z2776,Z2776⟩,⟨Z3701,Z7644,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,Z4189,Z88,Z88⟩,⟨Z1305,(R Z5539 u90 90),Z1305,Z1305⟩,⟨Z2170,(R Z6730 u68 68),Z2170,Z2170⟩,⟨Z3068,(R Z7235 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1505,Z5863,Z1505,Z1505⟩,⟨Z2378,(R Z6848 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4686,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 Z1820 36),Z6155,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2598 49),Z6991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z7565 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5233 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2015,Z6464,Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z7141,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,Z7694,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4242,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1387,(R Z5582 u90 90),Z1387,Z1387⟩,⟨Z2214,(R (R Z6752 u68 68) u82 82),Z2214,Z2214⟩,⟨Z3115,(R (R Z7260 u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4482,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5982 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6883 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5086,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1836 36),(R Z6212 u82 82),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2666 36),Z7012,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3596,(R Z7592 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z1082,(R Z5327 u90 90),Z1082,Z1082⟩,⟨Z2044,Z6544,Z2044,Z2044⟩,⟨Z2897,(R Z7166 u108 108),Z2897,Z2897⟩,⟨Z3831,Z7740,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7774,(R u65 Z20 65)⟩,⟨Z1141,(R Z5383 u102 102),Z1141,Z1141⟩,⟨Z2131,Z6616,Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R Z7196 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4314 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1437 76),(R Z5789 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2316,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2316,Z2316⟩,⟨(R u126 Z3209 126),(R Z7291 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4538,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6026 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6931,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z7519 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z941,(R Z5163 u102 102),Z941,Z941⟩,⟨Z1929,(R (R Z6358 u24 24) u88 88),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R Z7052 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,(R Z7618 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4156 u102 102),Z7813,(R u1 Z37 1)⟩,⟨Z1287,(R Z5474 u102 102),Z1287,Z1287⟩,⟨Z2148,(R Z6684 u108 108),Z2148,Z2148⟩,⟨(R u63 Z3024 63),(R Z7218 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4374 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨Z2350,(R Z6815 u68 68),Z2350,Z2350⟩,⟨(R u126 Z3226 126),Z7356,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨(R u36 Z1771 36),Z6095,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2547 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7544 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z973,Z5201,Z973,Z973⟩,⟨Z1945,(R (R Z6394 u24 24) u88 88),Z1945,Z1945⟩,⟨(R u126 Z2794 126),(R Z7102 u108 108),(R u126 Z2794 126),(R u126 Z2794 126)⟩,⟨Z3710,Z7653,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4198 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1310,(R (R Z5555 u90 90) u102 102),Z1310,Z1310⟩,⟨Z2180,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2180,Z2180⟩,⟨Z3086,(R (R Z7243 u82 82) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z478,(R Z4434 u102 102),Z478,Z478⟩,⟨Z1512,Z5915,Z1512,Z1512⟩,⟨(R u126 Z2386 126),(R (R Z6858 u68 68) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u127 Z3253 127),Z7433,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1824 36),Z6168,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2624 113),Z6995,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,Z7569,Z3528,Z3528⟩⟩,⟨⟨Z1048,(R Z5278 u102 102),Z1048,Z1048⟩,⟨Z2025,Z6496,Z2025,Z2025⟩,⟨Z2859,Z7146,Z2859,Z2859⟩,⟨Z3765,Z7699,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4260 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,(R Z5621 u102 102),Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R (R Z6756 u68 68) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7264 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5992 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2476,Z6900,Z2476,Z2476⟩,⟨(R u63 Z3273 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5104 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1843 36),(R Z6232 u82 82),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2684,Z7025,Z2684,Z2684⟩,⟨Z3616,Z7599,Z3616,Z3616⟩⟩,⟨⟨Z1086,(R Z5336 u90 90),Z1086,Z1086⟩,⟨(R u72 Z2076 72),Z6555,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2907 u88 88),(R Z7173 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3848,Z7744,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R Z7788 u108 108),(R u65 Z24 65)⟩,⟨Z1168,(R Z5388 u102 102),Z1168,Z1168⟩,⟨Z2136,(R Z6636 u108 108),Z2136,Z2136⟩,⟨Z2981,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4328,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1442 u90 90),(R Z5797 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2326,(R (R (R Z6799 u24 24) u68 68) u88 88),Z2326,Z2326⟩,⟨(R u126 Z3213 126),(R (R Z7308 u24 24) u88 88),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z656 79),Z4548,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6939,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R (R Z7524 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z951,Z5176,Z951,Z951⟩,⟨Z1933,(R (R Z6364 u24 24) u88 88),Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3675,(R Z7623 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4168,(R Z7846 u108 108),(R u1 Z41 1)⟩,⟨Z1294,(R Z5517 u90 90),Z1294,Z1294⟩,⟨Z2152,Z6712,Z2152,Z2152⟩,⟨(R u127 Z3049 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4394 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1495,Z5841,Z1495,Z1495⟩,⟨Z2357,(R Z6828 u68 68),Z2357,Z2357⟩,⟨(R u63 Z3232 63),(R Z7388 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,Z4656,Z704,Z704⟩,⟨Z1808,Z6120,Z1808,Z1808⟩,⟨(R u113 Z2568 113),Z6973,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,(R (R Z7556 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z980,Z5205,Z980,Z980⟩,⟨Z1983,Z6408,Z1983,Z1983⟩,⟨(R u63 Z2815 63),Z7122,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z7679 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4212,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1364,(R Z5566 u90 90),Z1364,Z1364⟩,⟨(R Z2184 u108 108),(R (R Z6743 u68 68) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3094,(R Z7248 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z486 76),Z4452,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1534,(R Z5960 u68 68),Z1534,Z1534⟩,⟨(R Z2396 u102 102),(R (R Z6864 u68 68) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3257 127),Z7445,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4716,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1828 36),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,Z7578,Z3563,Z3563⟩⟩,⟨⟨Z1063,Z5294,Z1063,Z1063⟩,⟨Z2030,(R Z6516 u108 108),Z2030,Z2030⟩,⟨(R Z2882 u24 24),(R Z7153 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3813,(R Z7724 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z256,Z4272,Z256,Z256⟩,⟨Z1398,Z5659,Z1398,Z1398⟩,⟨(R u36 Z2244 36),(R (R Z6762 u68 68) u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3139 63),(R Z7270 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),(R Z5998 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6904 u82 82),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7504 u24 24) u88 88),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5116,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,Z6264,Z1894,Z1894⟩,⟨Z2695,Z7032,Z2695,Z2695⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩,⟨⟨Z1096,Z5350,Z1096,Z1096⟩,⟨Z2089,Z6564,Z2089,Z2089⟩,⟨(R Z2911 u88 88),(R Z7178 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3859,Z7752,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4136 u90 90),Z7795,(R u65 Z28 65)⟩,⟨(R Z1179 u88 88),Z5401,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2140,Z6667,Z2140,Z2140⟩,⟨(R Z2991 u62 62),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z346 79),Z4346,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,(R Z5802 u102 102),Z1465,Z1465⟩,⟨Z2340,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2340,Z2340⟩,⟨(R u126 Z3218 126),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z669,(R Z4604 u102 102),Z669,Z669⟩,⟨Z1737,Z6052,Z1737,Z1737⟩,⟨(R u113 Z2537 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z7529 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z961,Z5185,Z961,Z961⟩,⟨Z1937,(R (R Z6376 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2756,(R (R Z7094 u24 24) u88 88),Z2756,Z2756⟩,⟨Z3684,Z7629,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4176,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1298,(R Z5530 u90 90),Z1298,Z1298⟩,⟨Z2162,(R Z6722 u68 68),Z2162,Z2162⟩,⟨(R u127 Z3057 127),(R Z7226 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4408 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5853,Z1500,Z1500⟩,⟨Z2366,(R Z6838 u68 68),Z2366,Z2366⟩,⟨(R u63 Z3240 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R Z1814 u100 100),Z6132,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2573 113),Z6983,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z990,(R (R Z5226 u90 90) u102 102),Z990,Z990⟩,⟨Z2002,(R Z6432 u108 108),Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z7133,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,Z7689,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4232,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1375,(R Z5573 u90 90),Z1375,Z1375⟩,⟨Z2191,(R (R Z6748 u68 68) u82 82),Z2191,Z2191⟩,⟨Z3101,(R Z7253 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z500 76),Z4464,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6876 u68 68) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7481 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5074 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1832 36),(R Z6192 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2655 36),Z7008,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3578,Z7588,Z3578,Z3578⟩⟩,⟨⟨Z1074,Z5308,Z1074,Z1074⟩,⟨(R u36 Z2035 36),Z6535,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2886,Z7159,Z2886,Z2886⟩,⟨Z3826,Z7732,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z272,Z4290,Z272,Z272⟩,⟨Z1405,Z5694,Z1405,Z1405⟩,⟨(R u36 Z2250 36),(R Z6768 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7281 u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4520 u102 102),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1645,(R Z6008 u68 68),Z1645,Z1645⟩,⟨(R u49 Z2514 49),(R Z6908 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5140,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z6296 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2699 u100 100),(R Z7040 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3637,Z7608,Z3637,Z3637⟩⟩,⟨⟨Z1110,(R Z5364 u102 102),Z1110,Z1110⟩,⟨Z2104,(R Z6584 u108 108),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z7186 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3864,Z7758,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,Z7765,(R u1 Z12 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5369,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2112,Z6600,Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z7192 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4302,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u76 Z1428 76),(R Z5723 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2295,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4532,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z6019 u68 68),Z1659,Z1659⟩,⟨(R u113 Z2526 113),(R Z6915 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R (R Z7514 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z889,(R Z5160 u102 102),Z889,Z889⟩,⟨Z1926,Z6336,Z1926,Z1926⟩,⟨(R u113 Z2727 113),(R Z7046 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,Z7614,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4146,(R Z7810 u108 108),(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),Z5413,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,(R Z6678 u108 108),Z2145,Z2145⟩,⟨(R u126 Z3008 126),(R Z7215 u82 82),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4358,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1481,(R Z5811 u102 102),Z1481,Z1481⟩,⟨Z2347,(R Z6810 u68 68),Z2347,Z2347⟩,⟨(R u126 Z3223 126),Z7340,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z690,(R Z4616 u102 102),Z690,Z690⟩,⟨(R Z1763 u102 102),(R Z6083 u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R (R Z7539 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z969,Z5197,Z969,Z969⟩,⟨Z1942,(R (R Z6388 u24 24) u88 88),Z1942,Z1942⟩,⟨(R Z2778 u62 62),Z7099,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3703,Z7646,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1306,(R Z5540 u90 90),Z1306,Z1306⟩,⟨Z2171,(R (R Z6731 u68 68) u82 82),Z2171,Z2171⟩,⟨Z3071,(R Z7236 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4424,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,Z5864,Z1506,Z1506⟩,⟨(R u126 Z2380 126),(R (R Z6851 u68 68) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3250 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4688,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u36 Z1821 36),Z6156,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2621 113),Z6992,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R (R Z7566 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5236,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2016,(R Z6476 u108 108),Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z7142,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,Z7695,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4248,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R Z5584 u90 90),Z1388,Z1388⟩,⟨Z2229,(R (R Z6753 u68 68) u82 82),Z2229,Z2229⟩,⟨(R Z3118 u108 108),(R Z7261 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4486,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5988 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6887 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7495 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5091,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1837 36),(R (R Z6216 u82 82) u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2667 36),Z7014,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3613,Z7593,Z3613,Z3613⟩⟩,⟨⟨Z1083,(R Z5328 u90 90),Z1083,Z1083⟩,⟨(R u36 Z2047 36),Z6548,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2899,Z7170,Z2899,Z2899⟩,⟨Z3832,Z7741,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,Z7775,(R u65 Z21 65)⟩,⟨Z1142,(R Z5384 u102 102),Z1142,Z1142⟩,⟨Z2133,Z6623,Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4318,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1438,(R Z5791 u102 102),Z1438,Z1438⟩,⟨Z2317,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2317,Z2317⟩,⟨(R u126 Z3210 126),(R Z7292 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6028 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R (R Z7520 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z948,Z5170,Z948,Z948⟩,⟨Z1930,(R (R Z6360 u24 24) u88 88),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z7071,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,Z7619,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,Z7817,(R u1 Z38 1)⟩,⟨Z1290,(R Z5476 u102 102),Z1290,Z1290⟩,⟨Z2149,(R Z6688 u108 108),Z2149,Z2149⟩,⟨(R u63 Z3025 63),(R Z7219 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4378 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1492,Z5833,Z1492,Z1492⟩,⟨Z2352,(R Z6816 u68 68),Z2352,Z2352⟩,⟨(R u126 Z3227 126),(R Z7357 u108 108),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z695,Z4650,Z695,Z695⟩,⟨(R u36 Z1772 36),Z6096,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2548 49),Z6962,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z974,Z5202,Z974,Z974⟩,⟨Z1946,(R (R Z6396 u24 24) u88 88),Z1946,Z1946⟩,⟨(R Z2802 u102 102),Z7104,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3716,(R Z7655 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R (R Z5557 u90 90) u102 102),Z1341,Z1341⟩,⟨Z2181,(R Z6735 u68 68),Z2181,Z2181⟩,⟨Z3087,(R Z7245 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z481 u12 12),(R Z4436 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1514,(R Z5935 u108 108),Z1514,Z1514⟩,⟨Z2387,(R Z6859 u68 68),Z2387,Z2387⟩,⟨(R u127 Z3254 127),Z7434,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4710,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1825 36),(R Z6172 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2632 113),(R Z6996 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7572,Z3536,Z3536⟩⟩,⟨⟨Z1051,(R Z5280 u102 102),Z1051,Z1051⟩,⟨Z2027,Z6500,Z2027,Z2027⟩,⟨Z2871,(R Z7147 u108 108),Z2871,Z2871⟩,⟨Z3771,Z7706,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4262,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,Z5639,Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R (R (R Z6759 u68 68) u82 82) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7266 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4494,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R Z6901 u82 82),Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5106 u90 90) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R (R Z6238 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2686,Z7026,Z2686,Z2686⟩,⟨Z3617,(R Z7600 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z1093,(R Z5338 u90 90),Z1093,Z1093⟩,⟨(R (R Z2077 u100 100) u102 102),Z6556,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2908 u88 88),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3849,Z7746,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R Z7789 u108 108),(R u65 Z25 65)⟩,⟨Z1171,Z5393,Z1171,Z1171⟩,⟨Z2137,(R Z6656 u108 108),Z2137,Z2137⟩,⟨(R Z2986 u62 62),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4334 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z5798 u102 102),Z1447,Z1447⟩,⟨Z2330,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2330,Z2330⟩,⟨(R u126 Z3215 126),(R (R Z7309 u24 24) u88 88),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4593 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6044,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6941 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z952,Z5178,Z952,Z952⟩,⟨Z1934,(R (R Z6366 u24 24) u88 88),Z1934,Z1934⟩,⟨(R u113 Z2745 113),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R Z7624 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R Z7847 u108 108),(R u1 Z42 1)⟩,⟨Z1295,(R Z5519 u90 90),Z1295,Z1295⟩,⟨Z2153,(R Z6713 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R Z7223 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4396 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,Z5843,Z1496,Z1496⟩,⟨Z2359,(R Z6829 u68 68),Z2359,Z2359⟩,⟨(R u63 Z3233 63),Z7397,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z705,Z4658,Z705,Z705⟩,⟨Z1809,Z6127,Z1809,Z1809⟩,⟨(R u113 Z2569 113),Z6974,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z984,Z5206,Z984,Z984⟩,⟨Z1989,Z6412,Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z7127,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R Z7680 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4218 u102 102),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1366,(R Z5568 u90 90),Z1366,Z1366⟩,⟨(R Z2186 u108 108),(R Z6745 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3095,(R Z7249 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z489 76),Z4454,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u126 Z1535 126),(R (R Z5962 u68 68) u82 82),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z6872 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7460,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5057,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1829 36),(R Z6184 u82 82),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2636 113),Z7001,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3564,(R Z7583 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1070,Z5296,Z1070,Z1070⟩,⟨(R u36 Z2031 36),Z6519,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2883 u24 24),Z7156,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3814,(R Z7725 u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z265,(R Z4278 u102 102),Z265,Z265⟩,⟨Z1399,(R Z5673 u102 102),Z1399,Z1399⟩,⟨Z2245,(R (R Z6763 u68 68) u82 82),Z2245,Z2245⟩,⟨(R u63 Z3140 63),(R Z7276 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4506,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1629,(R Z6000 u68 68),Z1629,Z1629⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6905 u82 82),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7505 u24 24) u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,Z6288,Z1896,Z1896⟩,⟨(R Z2696 u100 100),Z7035,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3632,Z7605,Z3632,Z3632⟩⟩,⟨⟨(R Z1097 u24 24),Z5356,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2090,Z6572,Z2090,Z2090⟩,⟨Z2912,(R Z7179 u82 82),Z2912,Z2912⟩,⟨Z3860,(R Z7754 u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,Z7799,(R u65 Z29 65)⟩,⟨(R Z1180 u88 88),Z5404,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,Z6668,Z2141,Z2141⟩,⟨(R u126 Z2992 126),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u72 Z383 72),Z4348,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1470,(R Z5803 u102 102),Z1470,Z1470⟩,⟨Z2342,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2342,Z2342⟩,⟨(R u126 Z3219 126),(R (R Z7316 u24 24) u88 88),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z671,(R Z4606 u102 102),Z671,Z671⟩,⟨Z1758,Z6060,Z1758,Z1758⟩,⟨(R u113 Z2538 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R (R Z7530 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z964,Z5193,Z964,Z964⟩,⟨Z1938,(R (R Z6380 u24 24) u88 88),Z1938,Z1938⟩,⟨Z2765,Z7095,Z2765,Z2765⟩,⟨Z3686,Z7631,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4178,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,(R (R Z5533 u90 90) u102 102),Z1302,Z1302⟩,⟨Z2167,(R Z6723 u68 68),Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R Z7227 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4410 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1501,Z5854,Z1501,Z1501⟩,⟨(R Z2373 u62 62),(R (R Z6843 u68 68) u108 108),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3241 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z716,Z4678,Z716,Z716⟩,⟨(R Z1815 u100 100),Z6140,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z6986,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R (R Z7561 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1005,(R Z5229 u90 90),Z1005,Z1005⟩,⟨Z2004,Z6436,Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z7136,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,Z7691,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,(R Z5575 u90 90),Z1376,Z1376⟩,⟨Z2192,(R (R Z6749 u68 68) u82 82),Z2192,Z2192⟩,⟨Z3106,(R Z7255 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z510 u90 90),Z4470,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u126 Z1546 126),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6880 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),Z7488,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5076,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1833 36),(R Z6196 u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2661 36),Z7009,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3579,Z7589,Z3579,Z3579⟩⟩,⟨⟨Z1075,Z5316,Z1075,Z1075⟩,⟨Z2038,Z6536,Z2038,Z2038⟩,⟨Z2888,Z7162,Z2888,Z2888⟩,⟨Z3827,Z7733,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4292,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1407,(R Z5718 u102 102),Z1407,Z1407⟩,⟨(R u36 Z2253 36),(R (R Z6774 u68 68) u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7282 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4522,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6011 u68 68) u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2515 49),(R Z6909 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z875,Z5142,Z875,Z875⟩,⟨(R Z1920 u102 102),Z6300,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R Z7042 u82 82),Z2700,Z2700⟩,⟨Z3639,Z7609,Z3639,Z3639⟩⟩,⟨⟨Z1111,Z5365,Z1111,Z1111⟩,⟨Z2107,Z6588,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3866,(R Z7760 u108 108),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7768,(R u1 Z18 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5371,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2116,Z6608,Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z7193 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4306,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1429,Z5736,Z1429,Z1429⟩,⟨Z2300,(R Z6792 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7288 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4534,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6022 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6916 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R Z7515 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z917,(R Z5161 u102 102),Z917,Z917⟩,⟨Z1927,Z6344,Z1927,Z1927⟩,⟨(R u113 Z2731 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,Z7615,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4148,(R Z7811 u108 108),Z35⟩,⟨(R Z1285 u90 90),Z5415,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2146,(R Z6679 u108 108),Z2146,Z2146⟩,⟨(R Z3015 u90 90),(R Z7216 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z4362,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1482,(R Z5812 u102 102),Z1482,Z1482⟩,⟨Z2348,(R Z6812 u68 68),Z2348,Z2348⟩,⟨(R u126 Z3224 126),Z7350,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z691,Z4624,Z691,Z691⟩,⟨Z1765,(R Z6084 u108 108),Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R (R Z7542 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z970,(R Z5199 u102 102),Z970,Z970⟩,⟨Z1943,(R (R Z6390 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u126 Z2781 126),Z7100,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3704,Z7650,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4191,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z5552 u90 90) u102 102),Z1307,Z1307⟩,⟨Z2172,(R Z6732 u68 68),Z2172,Z2172⟩,⟨Z3082,(R Z7238 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨Z1508,Z5883,Z1508,Z1508⟩,⟨Z2381,(R Z6854 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3251 127),Z7411,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4694,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u36 Z1822 36),Z6163,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2622 113),Z6993,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z7567,Z3524,Z3524⟩⟩,⟨⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z2019,Z6492,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z7143,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,Z7696,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4254,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R Z2236 u108 108),(R (R Z6754 u68 68) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,(R Z7262 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4488,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5990 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R Z6896 u108 108),Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5093 u102 102),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u36 Z1838 36),(R Z6220 u82 82),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2678,Z7015,Z2678,Z2678⟩,⟨Z3614,Z7596,Z3614,Z3614⟩⟩,⟨⟨Z1084,(R Z5329 u90 90),Z1084,Z1084⟩,⟨(R u72 Z2065 72),(R Z6551 u108 108),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2902,Z7171,Z2902,Z2902⟩,⟨Z3842,Z7742,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R Z7777 u108 108),(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),(R Z5385 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2134,Z6624,Z2134,Z2134⟩,⟨Z2961,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4322,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u76 Z1439 76),(R Z5792 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2318,Z2318⟩,⟨(R u126 Z3211 126),(R (R Z7293 u24 24) u88 88),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6031,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6935,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R Z7522 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z949,Z5173,Z949,Z949⟩,⟨Z1931,(R (R Z6362 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u113 Z2739 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3671,Z7620,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4162,(R Z7826 u108 108),(R u1 Z39 1)⟩,⟨Z1292,(R Z5477 u102 102),Z1292,Z1292⟩,⟨Z2150,Z6695,Z2150,Z2150⟩,⟨(R u63 Z3037 63),(R Z7220 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4380 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,Z5838,Z1493,Z1493⟩,⟨Z2353,(R Z6817 u68 68),Z2353,Z2353⟩,⟨(R u126 Z3228 126),Z7360,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z697,Z4652,Z697,Z697⟩,⟨(R u36 Z1774 36),(R Z6104 u82 82),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2550 49),Z6970,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R (R Z7549 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z978,Z5203,Z978,Z978⟩,⟨Z1948,(R (R Z6400 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2806,Z7106,Z2806,Z2806⟩,⟨Z3719,Z7665,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4206,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,(R Z5562 u90 90),Z1355,Z1355⟩,⟨Z2182,(R Z6736 u68 68),Z2182,Z2182⟩,⟨Z3091,(R Z7246 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z483 u12 12),Z4446,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1517,Z5943,Z1517,Z1517⟩,⟨(R u126 Z2390 126),(R Z6861 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3255 127),Z7438,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4712,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1826 36),(R Z6176 u82 82),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2633 113),Z6997,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,Z7576,Z3542,Z3542⟩⟩,⟨⟨Z1053,(R Z5281 u102 102),Z1053,Z1053⟩,⟨Z2028,Z6504,Z2028,Z2028⟩,⟨Z2880,Z7150,Z2880,Z2880⟩,⟨Z3773,Z7708,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z244,Z4266,Z244,Z244⟩,⟨Z1395,Z5656,Z1395,Z1395⟩,⟨Z2241,(R (R Z6760 u68 68) u82 82),Z2241,Z2241⟩,⟨(R Z3123 u108 108),(R (R Z7267 u82 82) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5995 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,(R Z6902 u82 82),Z2478,Z2478⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7501 u24 24) u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,(R (R Z6240 u24 24) u88 88),Z1873,Z1873⟩,⟨Z2691,(R Z7028 u108 108),Z2691,Z2691⟩,⟨Z3618,Z7601,Z3618,Z3618⟩⟩,⟨⟨Z1094,Z5341,Z1094,Z1094⟩,⟨Z2083,Z6559,Z2083,Z2083⟩,⟨(R Z2909 u88 88),(R Z7176 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3854,Z7747,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R Z7790 u108 108),(R u65 Z26 65)⟩,⟨(R Z1176 u88 88),Z5395,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2138,Z6659,Z2138,Z2138⟩,⟨Z2989,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),Z4338,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z5799 u102 102),Z1452,Z1452⟩,⟨Z2331,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2331,Z2331⟩,⟨(R u126 Z3216 126),(R (R Z7310 u24 24) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4596 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z6046 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6945,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R (R Z7527 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z953,Z5179,Z953,Z953⟩,⟨Z1935,(R (R Z6368 u24 24) u88 88),Z1935,Z1935⟩,⟨Z2750,(R (R Z7091 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3682,(R Z7626 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,Z7852,(R u1 Z43 1)⟩,⟨Z1296,(R Z5521 u90 90),Z1296,Z1296⟩,⟨Z2155,(R (R Z6714 u68 68) u82 82),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z7224 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4400 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,Z5845,Z1497,Z1497⟩,⟨Z2361,(R (R Z6834 u68 68) u108 108),Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,Z4660,Z706,Z706⟩,⟨(R Z1812 u100 100),Z6128,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6980,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z985,(R Z5222 u90 90),Z985,Z985⟩,⟨Z1998,Z6420,Z1998,Z1998⟩,⟨(R u127 Z2834 127),Z7131,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3738,Z7687,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4222,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R Z5569 u90 90),Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R Z6746 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3096,(R Z7251 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z496 76),Z4456,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u126 Z1536 126),(R (R Z5964 u68 68) u82 82),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6874 u68 68) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7472,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5059 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),(R Z6186 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2647,Z7006,Z2647,Z2647⟩,⟨Z3572,Z7585,Z3572,Z3572⟩⟩,⟨⟨Z1071,Z5299,Z1071,Z1071⟩,⟨Z2032,Z6520,Z2032,Z2032⟩,⟨(R Z2884 u24 24),Z7157,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3816,(R Z7726 u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z267,Z4282,Z267,Z267⟩,⟨Z1401,(R Z5675 u102 102),Z1401,Z1401⟩,⟨(R u36 Z2247 36),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7277 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4508,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R Z1630 u24 24),(R Z6004 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2504 u80 80),(R Z6906 u82 82),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3295 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5127,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6292,Z1911,Z1911⟩,⟨(R Z2697 u100 100),Z7036,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3633,Z7606,Z3633,Z3633⟩⟩,⟨⟨(R Z1098 u24 24),Z5358,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2095,(R Z6582 u108 108),Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R (R Z7183 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3861,Z7755,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4140,Z7801,(R u65 Z30 65)⟩,⟨Z1236,Z5406,Z1236,Z1236⟩,⟨Z2142,Z6672,Z2142,Z2142⟩,⟨(R u126 Z2997 126),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z4350,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1471,(R Z5807 u102 102),Z1471,Z1471⟩,⟨Z2343,(R Z6807 u68 68),Z2343,Z2343⟩,⟨(R u126 Z3220 126),(R (R Z7317 u24 24) u88 88),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z686,(R Z4608 u102 102),Z686,Z686⟩,⟨(R (R Z1759 u100 100) u102 102),Z6064,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z965,(R Z5194 u90 90),Z965,Z965⟩,⟨Z1939,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1939,Z1939⟩,⟨Z2769,Z7096,Z2769,Z2769⟩,⟨Z3688,Z7632,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1303,(R Z5535 u90 90),Z1303,Z1303⟩,⟨Z2168,(R Z6728 u68 68),Z2168,Z2168⟩,⟨(R u127 Z3062 127),(R Z7229 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4414 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1502,Z5857,Z1502,Z1502⟩,⟨Z2375,(R Z6846 u68 68),Z2375,Z2375⟩,⟨(R u63 Z3247 63),(R (R Z7404 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z717,Z4680,Z717,Z717⟩,⟨Z1817,Z6148,Z1817,Z1817⟩,⟨Z2594,(R Z6987 u108 108),Z2594,Z2594⟩,⟨Z3498,(R (R Z7563 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5231 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2006,Z6444,Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z7137,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7692 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4238,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1381,(R Z5579 u90 90),Z1381,Z1381⟩,⟨Z2193,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z2193,Z2193⟩,⟨Z3110,(R Z7256 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨(R Z1547 u90 90),(R Z5978 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6881 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5079 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1834 36),(R Z6200 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2664 36),Z7010,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3589,Z7590,Z3589,Z3589⟩⟩,⟨⟨Z1076,Z5323,Z1076,Z1076⟩,⟨(R u36 Z2041 36),Z6539,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2891,(R Z7164 u108 108),Z2891,Z2891⟩,⟨Z3829,(R Z7736 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4294,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1409,(R Z5719 u102 102),Z1409,Z1409⟩,⟨Z2254,(R Z6776 u68 68),Z2254,Z2254⟩,⟨(R u127 Z3162 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4524,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z6012 u68 68) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2518 49),(R Z6910 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z886,(R Z5157 u102 102),Z886,Z886⟩,⟨(R Z1922 u102 102),Z6312,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R Z7043 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7611,Z3641,Z3641⟩⟩,⟨⟨Z1112,Z5366,Z1112,Z1112⟩,⟨Z2108,Z6590,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R Z7189 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3868,(R Z7761 u108 108),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7772,(R u65 Z19 65)⟩,⟨Z1129,(R Z5382 u102 102),Z1129,Z1129⟩,⟨Z2130,(R Z6612 u108 108),Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z7195 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4308,Z300,Z300⟩,⟨(R u76 Z1430 76),Z5739,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2303,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2303,Z2303⟩,⟨(R u126 Z3208 126),(R Z7289 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4536,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6024 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6919,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z922,(R Z5162 u102 102),Z922,Z922⟩,⟨Z1928,(R (R Z6352 u24 24) u88 88),Z1928,Z1928⟩,⟨(R u113 Z2732 113),(R Z7050 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,Z7617,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u102 102),Z7812,(R u1 Z36 1)⟩,⟨(R Z1286 u90 90),(R Z5429 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2147,(R Z6683 u108 108),Z2147,Z2147⟩,⟨Z3018,(R Z7217 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1483,Z5824,Z1483,Z1483⟩,⟨Z2349,(R Z6814 u68 68),Z2349,Z2349⟩,⟨(R u126 Z3225 126),Z7355,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z692,Z4628,Z692,Z692⟩,⟨(R u36 Z1770 36),Z6087,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2546 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7543 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z972,Z5200,Z972,Z972⟩,⟨Z1944,(R (R Z6392 u24 24) u88 88),Z1944,Z1944⟩,⟨(R u126 Z2790 126),Z7101,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3706,Z7652,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1308,(R (R Z5554 u90 90) u102 102),Z1308,Z1308⟩,⟨Z2179,(R Z6733 u68 68),Z2179,Z2179⟩,⟨Z3085,(R Z7239 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1511,Z5911,Z1511,Z1511⟩,⟨(R u126 Z2384 126),(R Z6855 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3252 127),Z7425,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4696,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u36 Z1823 36),Z6164,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2623 113),Z6994,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7568,Z3525,Z3525⟩⟩,⟨⟨Z1025,Z5266,Z1025,Z1025⟩,⟨Z2024,Z6495,Z2024,Z2024⟩,⟨Z2855,Z7144,Z2855,Z2855⟩,⟨Z3764,Z7697,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4258 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,(R Z5618 u102 102),Z1392,Z1392⟩,⟨(R Z2237 u108 108),(R (R Z6755 u68 68) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7263 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4490,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5991 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2475,Z6898,Z2475,Z2475⟩,⟨(R u63 Z3272 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5103 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1839 36),(R Z6228 u82 82),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2680,Z7020,Z2680,Z2680⟩,⟨Z3615,Z7597,Z3615,Z3615⟩⟩,⟨⟨Z1085,(R Z5333 u90 90),Z1085,Z1085⟩,⟨(R u72 Z2066 72),(R Z6552 u108 108),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2906,Z7172,Z2906,Z2906⟩,⟨Z3847,(R Z7743 u108 108),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R Z7787 u108 108),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),(R Z5386 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6628,Z2135,Z2135⟩,⟨Z2965,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4326,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u76 Z1440 76),(R Z5796 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2319,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2319,Z2319⟩,⟨(R u126 Z3212 126),(R (R Z7307 u24 24) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6032,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6936,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R (R Z7523 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z950,Z5174,Z950,Z950⟩,⟨Z1932,(R (R Z6363 u24 24) u88 88),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3672,Z7622,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,(R Z7843 u108 108),(R u1 Z40 1)⟩,⟨Z1293,(R Z5510 u90 90),Z1293,Z1293⟩,⟨Z2151,Z6696,Z2151,Z2151⟩,⟨(R u127 Z3045 127),(R Z7221 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4388 u90 90) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z5839,Z1494,Z1494⟩,⟨Z2355,(R Z6826 u68 68),Z2355,Z2355⟩,⟨(R u126 Z3229 126),(R Z7365 u108 108),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z702,Z4654,Z702,Z702⟩,⟨Z1783,(R (R Z6116 u24 24) u88 88),Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6972,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R (R Z7550 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z979,Z5204,Z979,Z979⟩,⟨Z1977,Z6407,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z7118,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,Z7667,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4210,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z5564 u90 90),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R Z6737 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3093,(R Z7247 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z484,Z4448,Z484,Z484⟩,⟨(R u126 Z1530 126),(R Z5956 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2393 126),(R Z6862 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u127 Z3256 127),Z7442,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4714,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1827 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2634 113),Z6999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7577,Z3543,Z3543⟩⟩,⟨⟨Z1058,Z5292,Z1058,Z1058⟩,⟨Z2029,Z6512,Z2029,Z2029⟩,⟨(R Z2881 u24 24),Z7151,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3774,Z7710,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z247,Z4270,Z247,Z247⟩,⟨Z1396,Z5658,Z1396,Z1396⟩,⟨Z2243,(R (R Z6761 u68 68) u82 82),Z2243,Z2243⟩,⟨(R u63 Z3137 63),(R Z7268 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z5996 u68 68),Z1606,Z1606⟩,⟨Z2479,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2479,Z2479⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7502 u24 24) u88 88),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5113 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1885,Z6252,Z1885,Z1885⟩,⟨(R Z2694 u100 100),(R Z7029 u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3619,Z7602,Z3619,Z3619⟩⟩,⟨⟨Z1095,Z5348,Z1095,Z1095⟩,⟨Z2084,Z6563,Z2084,Z2084⟩,⟨(R Z2910 u88 88),(R Z7177 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3858,(R Z7749 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u90 90),Z7794,(R u65 Z27 65)⟩,⟨(R Z1177 u88 88),Z5399,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2139,Z6660,Z2139,Z2139⟩,⟨(R Z2990 u62 62),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z4342,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,(R Z5800 u102 102),Z1464,Z1464⟩,⟨Z2339,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2339,Z2339⟩,⟨(R u126 Z3217 126),(R (R Z7313 u24 24) u88 88),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4600 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1723 36),(R (R Z6048 u24 24) u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2536 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R (R Z7528 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z960,Z5183,Z960,Z960⟩,⟨Z1936,(R (R Z6372 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2753,(R (R Z7093 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3683,Z7627,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4174,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1297,(R Z5525 u90 90),Z1297,Z1297⟩,⟨Z2156,(R Z6721 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z7225 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4406 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z5848,Z1499,Z1499⟩,⟨Z2363,(R Z6836 u68 68),Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨(R Z1813 u100 100),Z6131,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2572 113),Z6981,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z986,(R Z5224 u90 90),Z986,Z986⟩,⟨Z2001,Z6428,Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R Z7132 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3746,Z7688,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4230,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R Z5570 u90 90),Z1371,Z1371⟩,⟨Z2189,(R Z6747 u68 68),Z2189,Z2189⟩,⟨Z3097,(R (R Z7252 u82 82) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z498 76),Z4458,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u126 Z1541 126),(R Z5970 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6875 u68 68) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7478,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5064 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1831 36),(R Z6188 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2653 36),Z7007,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3575,Z7587,Z3575,Z3575⟩⟩,⟨⟨Z1072,Z5301,Z1072,Z1072⟩,⟨Z2033,Z6527,Z2033,Z2033⟩,⟨(R Z2885 u24 24),(R Z7158 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3823,Z7728,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4286,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1403,(R Z5676 u102 102),Z1403,Z1403⟩,⟨Z2248,(R Z6767 u68 68),Z2248,Z2248⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7279 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R Z4518 u102 102),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨(R Z1631 u24 24),(R Z6006 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6907 u82 82),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u127 Z3296 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z6294 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2698 u100 100),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3635,(R Z7607 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z1100 u24 24),Z5359,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2096,(R Z6583 u108 108),Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R Z7185 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3863,Z7757,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,Z7806,(R u65 Z31 65)⟩,⟨Z1273,Z5408,Z1273,Z1273⟩,⟨Z2143,(R Z6675 u108 108),Z2143,Z2143⟩,⟨(R u126 Z3002 126),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4354,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1478,(R Z5808 u102 102),Z1478,Z1478⟩,⟨Z2344,(R Z6808 u68 68),Z2344,Z2344⟩,⟨(R u126 Z3221 126),(R (R Z7319 u24 24) u88 88),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z688,(R Z4610 u102 102),Z688,Z688⟩,⟨(R (R Z1760 u100 100) u102 102),Z6072,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,(R (R Z6951 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3451,(R (R Z7535 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z966,Z5195,Z966,Z966⟩,⟨Z1940,(R (R (R Z6384 u24 24) u88 88) u108 108),Z1940,Z1940⟩,⟨(R Z2775 u62 62),Z7097,(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3697,Z7643,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4184,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,(R Z5538 u90 90),Z1304,Z1304⟩,⟨Z2169,(R Z6729 u68 68),Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R Z7234 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4416 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z5858,Z1503,Z1503⟩,⟨(R u126 Z2377 126),(R Z6847 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3248 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4684,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u36 Z1819 36),(R Z6152 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2597 49),Z6990,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R (R Z7564 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5232 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2009,Z6448,Z2009,Z2009⟩,⟨(R u127 Z2847 127),(R Z7140 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,Z7693,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,(R Z5581 u90 90),Z1382,Z1382⟩,⟨Z2198,(R (R Z6751 u68 68) u82 82),Z2198,Z2198⟩,⟨Z3112,(R Z7257 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),(R Z4478 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6882 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z7491 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),Z5084,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1835 36),(R Z6204 u82 82),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2665,(R Z7011 u108 108),Z2665,Z2665⟩,⟨Z3591,Z7591,Z3591,Z3591⟩⟩,⟨⟨Z1081,Z5325,Z1081,Z1081⟩,⟨(R u36 Z2042 36),Z6540,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2896,(R Z7165 u108 108),Z2896,Z2896⟩,⟨Z3830,Z7739,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z4298,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1412,(R Z5720 u102 102),Z1412,Z1412⟩,⟨(R u36 Z2256 36),(R Z6777 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3163 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z4526,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6016 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6911 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3300 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z887,(R Z5158 u102 102),Z887,Z887⟩,⟨Z1923,Z6320,Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z7044 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3652,Z7612,Z3652,Z3652⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5367,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2109,Z6591,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R Z7190 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3875,(R Z7762 u108 108),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24942 ok24942)
