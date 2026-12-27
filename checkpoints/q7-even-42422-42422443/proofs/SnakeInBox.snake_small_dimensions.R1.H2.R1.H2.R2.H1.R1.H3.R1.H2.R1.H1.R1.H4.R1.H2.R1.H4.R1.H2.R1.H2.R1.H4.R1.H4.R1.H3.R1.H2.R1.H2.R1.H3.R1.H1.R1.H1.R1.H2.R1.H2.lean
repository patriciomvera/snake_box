import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 138548666662936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231119008) (lf 1004413777510744084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835915945) (lf 103366038880306) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120682653817520134) (lf 9298275991627431346204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 1004410481391730744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 134156257230956) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3375473) (lf 13892968591) (lf 13892968591)) (node (lf 1062952877763674252) (lf 131953610063926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798001593970114710) (lf 1062972122370768988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440295513)) (node (node (lf 31338296188949) (lf 9150359758868735950864) (lf 31338296188949) (lf 31338296188949)) (node (lf 136901614182553) (lf 9298276011418640646208) (lf 136901614182553) (lf 136901614182553)) (node (lf 140752589668572) (lf 6936723450620822208532) (lf 140752589668572) (lf 140752589668572)) (lf 139104127525053))) (node (node (node (lf 873778601320824964) (lf 3424537) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1564833) (lf 8043744270026546003992) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 122606687289382) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 127555697705016) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3490127) (lf 10403029131) (lf 10403029131)) (node (lf 1333096278779019272) (lf 9150404808059149271080) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1513271052884099088) (lf 1004413780731969604) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 9002956965054864048184) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170760) (lf 3416479) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 117661569302606) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 9002677715489687502856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956283577)) (node (node (lf 101715631349897) (lf 9297996761853464100880) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227824150620029082) (lf 9150566962934502342742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 115457138689183988937637950))) (node (node (node (lf 13221666949) (lf 3424553) (lf 13221666949) (lf 13221666949)) (node (lf 6509830173) (lf 117658213859356) (lf 6509830173) (lf 6509830173)) (node (lf 15570862216) (lf 12819333180) (lf 15570862216) (lf 15570862216)) (node (lf 13429788193594314408036) (lf 120959433146436) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652990688889487364) (lf 3539287) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 113261241024556) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973368853) (lf 1004423676470984774) (lf 5973368853) (lf 5973368853)) (node (lf 16309182643) (lf 9003056046445689634876) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 136354475212896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 8117414143935113560072) (lf 68725718605853) (lf 68725718605853)) (lf 16980599019)) (node (node (lf 14698127515) (lf 9150593946049359642640) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 1004413776705437704) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 11140726822) (lf 15906676933) (lf 15906676933)) (lf 9445859000902036996286))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 15101075617) (lf 7896134290838605381660) (lf 15101075617) (lf 15101075617)) (node (lf 13624713357) (lf 778328) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 14764703824) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 3162467) (lf 10537246853) (lf 10537246853)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 7852302357) (lf 129755190755408) (lf 7852302357) (lf 7852302357)) (node (lf 8121147495) (lf 1099005860212703312) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659591) (lf 7084252365015470014480) (lf 5838659591) (lf 5838659591)) (node (lf 35737953443865) (lf 8265105217603160948794) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 9395896332) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700)) (node (node (lf 85837127663780156267462668) (lf 8264898033328603856920) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 122604942393356) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1098969576328855590) (lf 16577781959) (lf 16577781959)) (lf 17249018097)))) (node (node (node (node (lf 548869) (lf 3195149) (lf 548869) (lf 548869)) (node (lf 778273) (lf 9150404799263056248856) (lf 778273) (lf 778273)) (node (lf 680003) (lf 81370236518420) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 11946098738) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11342520453) (lf 3293509) (lf 11342520453) (lf 11342520453)) (node (lf 100616656707719) (lf 100066832859176) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 122607895248952) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 846777890921480248) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 3506545) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567594819598) (lf 117660227125306) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 1099008066416705644) (lf 66526963769431) (lf 66526963769431)) (lf 70926621024313)) (node (node (lf 48932092846089) (lf 102264245534736) (lf 48932092846089) (lf 48932092846089)) (node (lf 1116994424628641944) (lf 9150548944137946316878) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 140752589668512) (lf 9002758786880050085908) (lf 140752589668512) (lf 140752589668512)) (lf 9445872513899808129212))) (node (node (node (lf 4630585349) (lf 3391773) (lf 4630585349) (lf 4630585349)) (node (lf 1564827) (lf 9150593950447406153752) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 14966669354) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 108864268189756) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3260753) (lf 13624270987) (lf 13624270987)) (node (lf 12416524455) (lf 9150512894450206359592) (lf 12416524455) (lf 12416524455)) (node (lf 133605361377491) (lf 107758515585092) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 9002893916859104002108) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 136353267253326) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 101164197019656) (lf 121510733373595) (lf 121510733373595)) (lf 9445854497302812360888)) (node (node (lf 828746454143238280) (lf 8855301925681393827856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026797) (lf 9298167937122211463254) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 9002839851673342902292) (lf 1876069) (lf 1876069)) (lf 2105567))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 4362346513) (lf 136349911810076) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 14966882372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 13288210502) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86321394720907) (lf 3440987) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218878664843) (lf 131952938975276) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852417093) (lf 945866978798223434) (lf 7852417093) (lf 7852417093)) (node (lf 8389566579) (lf 9002956971651933814852) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182728842672787832836) (lf 16912449571) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 138555109113976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 9002956938666584981512) (lf 8389369885) (lf 8389369885)) (lf 16846315707)) (node (node (lf 14698111115) (lf 85772107743256) (lf 14698111115) (lf 14698111115)) (node (lf 106115557073053) (lf 74773166751752) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876165) (lf 7231970444888118886438) (lf 1876165) (lf 1876165)) (lf 8658067553))) (node (node (node (lf 9739988966106397196292) (lf 3277113) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 417827) (lf 9150512887853136592924) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 15570821224) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 14093582418) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 9298167914032467279916) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262711091220) (lf 122609640079442) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7986798647) (lf 1099008059235991640) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 8855139796094808195088) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710617518104) (lf 7896134310629814681664) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778319) (lf 129751768203276) (lf 778319) (lf 778319)) (lf 139105067245805)) (node (node (lf 121506572230805) (lf 8264916047727113371672) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 122604942458892) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 111062083518506) (lf 1908841) (lf 1908841)) (lf 17248952513)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 778267) (lf 8043645190834743672856) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 1062972117538930708) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 103366441533496) (lf 16175145129) (lf 16175145129))) (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 119858042454056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071978770998018190) (lf 1004410481660166204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 9002857885863061717048) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035389081661512728588) (lf 3424633) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384971407) (lf 138550948364346) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288921) (lf 6124985639985762959368) (lf 6510288921) (lf 6510288921)) (lf 113643749955258445950812216)) (node (node (lf 84628054252200188107210760) (lf 119856431841296) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 9150566958536455831630) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 103364025614356) (lf 942183) (lf 942183)) (lf 1056887))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 1826967) (lf 9150341751067296202780) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 93464864423978) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 12617187388) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160359) (lf 8265123222106065813544) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970954113218) (lf 1062972120760156228) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 990895278289190972) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 133053122240658) (lf 131955757547606) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029609626) (lf 9127526408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153058410180968632)) (node (node (lf 1946378259) (lf 9150512881256066826256) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 9298239996915272777818) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 9002857866071852417044) (lf 7852630117) (lf 7852630117)) (lf 2056415))) (node (node (node (lf 11208302727) (lf 3440943) (lf 11208302727) (lf 11208302727)) (node (lf 10805813393) (lf 8264979100320919928860) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 14966931530) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 134153707094086) (lf 16980484331) (lf 16980484331))) (node (node (lf 11610988683) (lf 3318163) (lf 11610988683) (lf 11610988683)) (node (lf 129204227498123) (lf 7084369473998944649260) (lf 129204227498123) (lf 129204227498123)) (node (lf 7852499033) (lf 990902975072010314) (lf 7852499033) (lf 7852499033)) (node (lf 139104933028069) (lf 9003056050843736145988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 83572547584016) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1098953083654438920) (lf 16980353243) (lf 16980353243)) (lf 2072701)) (node (node (lf 33537050976269) (lf 7600761203478323494936) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787617948) (lf 1062972116733624328) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274535) (lf 7748515307749944885286) (lf 7047274535) (lf 7047274535)) (lf 8658034753))) (node (node (node (lf 9740061028098951421956) (lf 3506491) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11544100996) (lf 9150548916650155622428) (lf 11544100996) (lf 11544100996)) (node (lf 129757137682628) (lf 15838576735) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449927727) (lf 14764703832) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3309929) (lf 9731956875) (lf 9731956875)) (node (lf 11611234445) (lf 123156980039726) (lf 11611234445) (lf 11611234445)) (node (lf 103366625961301253300994070) (lf 1062972121699680338) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16712130775)) (node (node (lf 12282159239) (lf 7084306408210998558736) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 9150512907644345892928) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827023) (lf 8117414146134136815628) (lf 1827023) (lf 1827023)) (lf 141304224719085)) (node (node (lf 103914654638221) (lf 102264782405656) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 1099000914021089292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 120957688315946) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 1597573) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 9298023787849274884120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613957) (lf 860288695038050342) (lf 1613957) (lf 1613957)) (node (lf 8255283307) (lf 12348686392) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3244363) (lf 5033271307) (lf 5033271307)) (node (lf 31338833174537) (lf 138549740404776) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 1062972120223285308) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 101160975990840) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720655664502898824) (lf 3187075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664260750) (lf 123158187999296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (lf 136905775554793)) (node (node (lf 101715094462601) (lf 138548129792016) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399583387) (lf 9150666037728258162766) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 9932832788) (lf 1925349) (lf 1925349)) (lf 1007711))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 100066027552796) (lf 1318945) (lf 1318945)) (node (lf 13289160840) (lf 1099000916034355242) (lf 13289160840) (lf 13289160840)) (node (lf 62129722712109) (lf 134153036005436) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944059559941) (lf 3408215) (lf 15944059559941) (lf 15944059559941)) (node (lf 15637749897) (lf 9150666016837537234984) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056095482002) (lf 1004418178912763974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1098981670956761148) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 7748434226463977652232) (lf 68725987057755) (lf 68725987057755)) (lf 8389615675)) (node (node (lf 6107389979) (lf 9150548910053085855760) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 1004384089891045384) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 1062930883168370708) (lf 16443580645) (lf 16443580645)) (lf 2023615))) (node (node (node (lf 11208417415) (lf 3162419) (lf 11208417415) (lf 11208417415)) (node (lf 12953329817) (lf 8265006121918684200988) (lf 12953329817) (lf 12953329817)) (node (lf 15772246155) (lf 1826896) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 129755928952906) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293082253) (lf 3473761) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064430763) (lf 9297996777246626889772) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7852466197) (lf 1099000918181838922) (lf 7852466197) (lf 7852466197)) (node (lf 136355885498596) (lf 990907372917112912) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85772108734596) (lf 8264825971336519286800) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524816023607) (lf 9150666024534118629430) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 93467883945996) (lf 15101304989) (lf 15101304989)) (lf 68727329235005)) (node (node (lf 85835946946058649289785356) (lf 92369177608216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429847708) (lf 1004403881369075724) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15638257863) (lf 891803991053746214) (lf 15638257863) (lf 15638257863)) (lf 17249050873))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 15302230148) (lf 8855446047466539712540) (lf 15302230148) (lf 15302230148)) (node (lf 1062970471896088716) (lf 16376389748) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194319) (lf 129757136912476) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 130303739125901) (lf 8265123225404600696878) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568553951430) (lf 127550328922200) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577781975)) (node (node (lf 1253401) (lf 6862963493724590800912) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 9150593972437638709312) (lf 136901614297241) (lf 136901614297241)) (node (lf 106390194929471084095537184) (lf 945832893468000268) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 141304224522429)) (node (node (lf 6936696433977169445004) (lf 119856968712216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118368) (lf 1004400583371014164) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136905372803303) (lf 801734197529428010) (lf 136905372803303) (lf 136905372803303)) (lf 3326211))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 8117414157133615890572) (lf 7084369463003828371480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 122605479264276) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 107764085456946) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907717) (lf 3178821) (lf 9731907717) (lf 9731907717)) (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 122607895183416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 8117414167024857743410) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 6510288983) (lf 1098999263142838335) (lf 6510288983) (lf 6510288983)) (lf 66528306077785)) (node (node (lf 31337759285257) (lf 9297933711458680799248) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495894168) (lf 8043744299713359953998) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709958095008) (lf 7231871355800711905300) (lf 123709958095008) (lf 123709958095008)) (lf 9445872513900345131228))) (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 1826977) (lf 8265105198911463276568) (lf 1826977) (lf 1826977)) (node (lf 14430101703) (lf 1004423674323501094) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 129754720993336) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3178833) (lf 11476770955) (lf 11476770955)) (node (lf 1333122668064743462) (lf 7600923341861002149928) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1728595) (lf 122608700489796) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 1062950674377670712) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 3441021) (lf 87970662154376) (lf 87970662154376)) (node (lf 11289920815357025861650) (lf 119860592590926) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 91268592222216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905641238713)) (node (node (lf 6789122479188201341064) (lf 7600923328666862616592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150619963546) (lf 9298140915524447191126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 6936804515414115024916) (lf 1990891) (lf 1990891)) (lf 2105595))) (node (node (node (lf 1613957) (lf 3162411) (lf 1613957) (lf 1613957)) (node (lf 2214797329) (lf 119857237147676) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 14966816828) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 127556503011396) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997286160605194) (lf 3277145) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241804357) (lf 1062958376529264710) (lf 6241804357) (lf 6241804357)) (node (lf 9224480056519836713138) (lf 945863679390908484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 138553498501216) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 7748515291257270468616) (lf 8389402717) (lf 8389402717)) (lf 16980599003)) (node (node (lf 12550627475) (lf 9298167898639304491024) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 122604673957896) (lf 103916399599773) (lf 103916399599773)) (node (lf 1941733) (lf 11140792358) (lf 1941733) (lf 1941733)) (lf 2105473))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 13745036271623) (lf 13745036271623)) (node (lf 8265006124671490523280) (lf 8043708243428550230044) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906611403) (lf 1826904) (lf 15906611403) (lf 15906611403)) (node (lf 15906676909) (lf 15570108496) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988677) (lf 3195235) (lf 11610988677) (lf 11610988677)) (node (lf 33538124898317) (lf 9298023798844391161900) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262711205956) (lf 129757338239056) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8121147479) (lf 1044950569250914386) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 7600761199080276983824) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 9150566947541339553850) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 9395961868) (lf 794719) (lf 794719)) (lf 114852675792889672121417788)) (node (node (lf 85837127663781805736230924) (lf 9150341748868272947224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 945832893937762316) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 101166478721066) (lf 16577781927) (lf 16577781927)) (lf 17249018081)))) (node (node (node (node (lf 90119) (lf 3244301) (lf 90119) (lf 90119)) (node (lf 221207) (lf 7084387477402337886232) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 122605479329812) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 120958225186866) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268844169) (lf 3342661) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1062972119954849848) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 8117414170323392626744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898505) (lf 3539313) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943849737030778894) (lf 123157785346106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348761) (lf 6124949611188743929864) (lf 53332287348761) (lf 53332287348761)) (lf 66527500640313)) (node (node (lf 84626873552489231146975240) (lf 105562780467216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9150449853405433495704) (lf 9298122896727891165262) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 843877) (lf 93468420816916) (lf 843877) (lf 843877)) (lf 9335178535360133824700))) (node (node (node (lf 1409392645) (lf 3473693) (lf 1409392645) (lf 1409392645)) (node (lf 1826971) (lf 9298167903037351002136) (lf 1826971) (lf 1826971)) (node (lf 14430036103) (lf 1004410480452206634) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 111063291478076) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3293521) (lf 11476885643) (lf 11476885643)) (node (lf 11342766217) (lf 8043744278822639026216) (lf 11342766217) (lf 11342766217)) (node (lf 120410953375891) (lf 122608700555332) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 891816086218522684) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (node (lf 133603213598867) (lf 138552290541646) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 103363220307976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153058410315284664)) (node (node (lf 828750302635278472) (lf 9150449830861283524624) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026781) (lf 8855446081551400173658) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 7231970434992514236436) (lf 7315726437) (lf 7315726437)) (lf 2105535))) (node (node (node (lf 4765048839) (lf 3391789) (lf 4765048839) (lf 4765048839)) (node (lf 6509830161) (lf 138548935098396) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 13289119814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 115462009143366) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940491) (lf 3473755) (lf 9731940491) (lf 9731940491)) (node (lf 129204361732267) (lf 136350985551916) (lf 129204361732267) (lf 129204361732267)) (node (lf 5570600981) (lf 1004418179181199434) (lf 5570600981) (lf 5570600981)) (node (lf 8389599349) (lf 1098986069003272260) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321931657363) (lf 1080977167783411747) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 7600923349557583544374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 990866690986934280) (lf 15101305051) (lf 15101305051)) (lf 16846250203)) (node (node (lf 14698373275) (lf 6715317487938654404632) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472877) (lf 122604674023432) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 846767995316830246) (lf 1892455) (lf 1892455)) (lf 8658067521))) (node (node (node (lf 9740061023700435124228) (lf 3309881) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611218053) (lf 8043744272225569259548) (lf 11611218053) (lf 11611218053)) (node (lf 14832672909) (lf 15571083368) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 120960372670546) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3178857) (lf 3154255887) (lf 3154255887)) (node (lf 1351139265865949226) (lf 9298276000423524368428) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1761367) (lf 990907373118521426) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 9003074078436385194076) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 9297861653864642740240) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289750265880) (lf 8043708263219759530048) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423)) (lf 139105067245789)) (node (node (lf 88521223348365) (lf 8855211858086892765208) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 990868890211549196) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 11409162282) (lf 66528037642343) (lf 66528037642343)) (lf 17248821441)))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (node (lf 188431) (lf 8265006119719660945432) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 1099000914557960212) (lf 1613893) (lf 1613893)) (node (lf 16712016041) (lf 107764488110136) (lf 16712016041) (lf 16712016041))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 1035927981128999046) (lf 123156577386536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 1004413780195098684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 7748515317645549535288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389081661512728584) (lf 3449251) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 131403384938639) (lf 113262583201856) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901657) (lf 81372987424776) (lf 8120901657) (lf 8120901657)) (lf 113643491687329514818043960)) (node (node (lf 84628054252200188107194376) (lf 123154966773776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 9298140911126400680014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 107762072190996) (lf 942187) (lf 942187)) (lf 1056863))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 1564815) (lf 94568469331996) (lf 1564815) (lf 1564815)) (node (lf 15637995657) (lf 122606955724842) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 120958896275516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 128104447402121) (lf 9150566937645734903848) (lf 128104447402121) (lf 128104447402121)) (node (lf 981902380672499858) (lf 1098986069003108415) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 990895278289256508) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 133053390676114) (lf 136353804124246) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 120955406614536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056315)) (node (node (lf 1946378251) (lf 9298086833846011674640) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 9150666047623862812768) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 7748515297854340235284) (lf 7315693637) (lf 7315693637)) (lf 2056383))) (node (node (node (lf 13355786375) (lf 3457327) (lf 13355786375) (lf 13355786375)) (node (lf 12953329821) (lf 8855274910680699322396) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 655423) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 13556645962) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082649227) (lf 7600878308063751618604) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241853461) (lf 1004423676739420234) (lf 6241853461) (lf 6241853461)) (node (lf 1135043461982863588) (lf 9003074065242245660740) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85772108734610) (lf 6715299469142098378768) (lf 85772108734610) (lf 85772108734610)) (node (lf 1515577) (lf 9150512902146787754038) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 81373255860236) (lf 14832853149) (lf 14832853149)) (lf 68727732084845)) (node (node (lf 51129237020685) (lf 8855139800492854706200) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730668) (lf 1004393985764278284) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6912794663) (lf 882796792335859750) (lf 6912794663) (lf 6912794663)) (lf 8657969249))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 15302230184) (lf 8265123215508996046876) (lf 15302230184) (lf 15302230184)) (node (lf 120959836651660) (lf 15839518828) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449731119) (lf 15570108504) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3342697) (lf 9731956871) (lf 9731956871)) (node (lf 15906218155) (lf 131953073193006) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 1099000918718709842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130743)) (node (node (lf 14429642887) (lf 7895963147455695224848) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 8043744292016778559552) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555800657) (lf 8707709956493916209164) (lf 53332555800657) (lf 53332555800657)) (lf 141304224719069)) (node (node (lf 103914386137229) (lf 105563317338136) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 1004393986301149204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 127554758180906) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 1319067) (lf 7896134288639582126104) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1004410480183771174) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 115461069619256) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3293515) (lf 2885902347) (lf 2885902347)) (node (lf 57728185999399) (lf 7084369471799921393704) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 1099000917242314812) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 1044936275599687736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 3219847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664227982) (lf 131954281152576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 7748299118475156291592) (lf 51133398278219) (lf 51133398278219)) (lf 136905775554745)) (node (node (lf 88520954912905) (lf 7084369458605781860368) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001394393259) (lf 9298239990318203011150) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 120956211920916) (lf 1990885) (lf 1990885)) (lf 1007679))) (node (node (node (lf 1155205) (lf 3211559) (lf 1155205) (lf 1155205)) (node (lf 2214830105) (lf 102265050841116) (lf 2214830105) (lf 2214830105)) (node (lf 127556637982856) (lf 12819251250) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930661) (lf 13153992772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740152582149) (lf 3424599) (lf 24740152582149) (lf 24740152582149)) (node (lf 128105521160329) (lf 9298275998224501112872) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241853523) (lf 108858027212870) (lf 6241853523) (lf 6241853523)) (node (lf 16577880243) (lf 8560280145480326545468) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 136354072559706) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 801715506368626696) (lf 53332555816989) (lf 53332555816989)) (lf 8255266907)) (node (node (lf 10537361555) (lf 8265123208911926280208) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 12818907144) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 101166210285606) (lf 15638241477) (lf 15638241477)) (lf 1958111))) (node (node (node (lf 13355901063) (lf 3227955) (lf 13355901063) (lf 13355901063)) (node (lf 15100813465) (lf 8855301932278463594524) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 14094426194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 134153975529546) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537279629) (lf 3490145) (lf 10537279629) (lf 10537279629)) (node (lf 1053937981860438154) (lf 7600923344060025405484) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7852499013) (lf 122609640030288) (lf 7852499013) (lf 7852499013)) (node (lf 138554908754148) (lf 127550328864848) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237015) (lf 9150269686876188377104) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 8265006138411358617658) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 101164465455116) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 85837127537679366701088780) (lf 6715371531134182948888) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898615964) (lf 1004410478438940684) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15638257831) (lf 891803991590617126) (lf 15638257831) (lf 15638257831)) (lf 17249050865))) (node (node (node (lf 10268778631) (lf 3473729) (lf 10268778631) (lf 10268778631)) (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 129757137633420) (lf 1004410480989077554) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194287) (lf 134155183489116) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3309933) (lf 13892706443) (lf 13892706443)) (node (lf 12684992653) (lf 102266795671606) (lf 12684992653) (lf 12684992653)) (node (lf 999917328870719638) (lf 129757338239064) (lf 999917328870719638) (lf 999917328870719638)) (lf 16577781943)) (node (node (lf 13745439023113) (lf 7084324422609508073488) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 9298167925027583557696) (lf 106115288604825) (lf 106115288604825)) (node (lf 106390194929471084095471648) (lf 990868890010189836) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 139104664527069)) (node (node (lf 8117288054694580748428) (lf 123155503644696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151800) (lf 882786897200971796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145191) (lf 846770194340085802) (lf 16175145191) (lf 16175145191)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 270363) (lf 8264961083723387158552) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1004418175557320724) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 11946033202) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92919001325701) (lf 3195205) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218610196615) (lf 9150359772062875484200) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 1004418177973239864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 990889780731052082) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852390) (lf 138550679928886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120901719) (lf 1099000919389798492) (lf 8120901719) (lf 8120901719)) (lf 66528306077753)) (node (node (lf 48929945329673) (lf 95667175669776) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780456) (lf 8265105228598277226574) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1153045214564941984) (lf 7748380189865518874644) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445872513900345131196))) (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (node (lf 1269911) (lf 9150548914451132366872) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 1099000915765919782) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 134152767569976) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 1333122667058085896) (lf 8265006128515753967656) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6107619411) (lf 945863680263340100) (lf 6107619411) (lf 6107619411)) (node (lf 140753663525096) (lf 1098979471933505592) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 123159127523406) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 6936723444023752441864) (lf 121510733439179) (lf 121510733439179)) (lf 141303956185273)) (node (node (lf 720660063086346376) (lf 7896071233846752313360) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 8855446079352376918102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 7231952420594004721684) (lf 1990851) (lf 1990851)) (lf 2105591))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1543577607) (lf 1543577607)) (node (lf 4362346521) (lf 123155772080156) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 13154902084) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 129755526299716) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90068884532266470469812234) (lf 119858310889516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852499027) (lf 1062972120894373958) (lf 7852499027) (lf 7852499027)) (node (lf 2007157) (lf 945863679793578052) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 16643981379) (lf 1946361877) (lf 1946361877)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 9002893888271801679880) (lf 6510321693) (lf 6510321693)) (lf 16980598971)) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 945830694914506760) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 129753513033766) (lf 16443547845) (lf 16443547845)) (lf 8658067577))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 13745036271621) (lf 13745036271621)) (node (lf 319523) (lf 8265069172313467502620) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 14765514844) (lf 14832722061) (lf 14832722061)) (node (lf 16980484269) (lf 15838576720) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611119757) (lf 3228003) (lf 11611119757) (lf 11611119757)) (node (lf 59927477723179) (lf 8855364991469339918380) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544200349672228290580) (lf 134155384815696) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8121147447) (lf 1062964968028831826) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 8043483056850111528976) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 9298167921729048674362) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 120955675049996) (lf 778331) (lf 778331)) (lf 114852565098911132447113276)) (node (node (lf 86322065875085) (lf 94568200896536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 1004418175020449804) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 103365502009386) (lf 15503777959) (lf 15503777959)) (lf 17249018049)))) (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 221199) (lf 9297996766251510611992) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 1004423673115541524) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 129754318340146) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342585993) (lf 3162439) (lf 11342585993) (lf 11342585993)) (node (lf 819750800968704134) (lf 105564391079976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 999912930287337614) (lf 1099000916973879352) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946257) (lf 8560136028093227171896) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143082815497) (lf 3252619) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 131953878499386) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882073) (lf 76974940848136) (lf 66526426882073) (lf 66526426882073)) (lf 113643749955258445950943320)) (node (node (lf 84628054144109948558278664) (lf 113259361976336) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1116998273120665752) (lf 8265123242996786741326) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 876645) (lf 97866467393556) (lf 876645) (lf 876645)) (lf 9445872510601273245884))) (node (node (node (lf 4630618117) (lf 3490077) (lf 4630618117) (lf 4630618117)) (node (lf 1237135) (lf 9150666008041444212760) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 1004413778987139114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 12617121852) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3342673) (lf 13624369291) (lf 13624369291)) (node (lf 15637749927) (lf 8265105207707556298792) (lf 15637749927) (lf 15637749927)) (node (lf 133605092909203) (lf 990899676537126980) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 909830484728037436) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3408255) (lf 5570453523) (lf 5570453523)) (node (lf 102266796662930) (lf 119861129461846) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191345281055680184474) (lf 107761266884616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1121531563521933496)) (node (node (lf 828750302635262088) (lf 9298023783451228373008) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723839311931) (lf 9150593986731289870426) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 846758099712180244) (lf 7852597349) (lf 7852597349)) (lf 2056439))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 6510092321) (lf 9150404801462079504412) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 14966898758) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 13288276038) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293049483) (lf 3490139) (lf 95118293049483) (lf 95118293049483)) (node (lf 102815948431499) (lf 138550008840236) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852417045) (lf 111057050468426) (lf 7852417045) (lf 7852417045)) (node (lf 8121131109) (lf 8707854102468317904964) (lf 8121131109) (lf 8121131109))) (node (node (lf 86321931657349) (lf 1117024657037197347) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1044909887320686600) (lf 139103322218715) (lf 139103322218715)) (lf 16846250171)) (node (node (lf 1286173) (lf 6862891440528599253016) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 990866691188293640) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986815079) (lf 8117414160427787976742) (lf 7986815079) (lf 7986815079)) (lf 8658034801))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15369347241) (lf 8265105201110486532124) (lf 15369347241) (lf 15369347241)) (node (lf 15906414733) (lf 15838576703) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 129756465823826) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3211625) (lf 5301739535) (lf 5301739535)) (node (lf 1351139265865949196) (lf 100067235512366) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 48934106587207) (lf 1004423677276291154) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 9003074085033454960744) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 92368640737296) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242289688) (lf 8265069192104676802624) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827035) (lf 828739303156154380) (lf 1827035) (lf 1827035)) (lf 139105067245757)) (node (node (lf 103914654638229) (lf 95667712540696) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 1004423672578670604) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 115460130095146) (lf 66528037642281) (lf 66528037642281)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1138821) (lf 1138821)) (node (lf 778263) (lf 8855301930079440338968) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 12819152934) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063144) (lf 108863999754296) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3162443) (lf 1812045835) (lf 1812045835)) (node (lf 1035927981531652230) (lf 131952670539816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 1004418178241675324) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 882806687940509752) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512712200) (lf 3506553) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 855780147877691534) (lf 117660629778496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769369) (lf 6789068426640514777096) (lf 66526963769369) (lf 66526963769369)) (lf 113643749955258445145505848)) (node (node (lf 84122774184073) (lf 131951059927056) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 9150593980134220103758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 9932767252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1007735))) (node (node (node (lf 1122437) (lf 3490079) (lf 1122437) (lf 1122437)) (node (lf 1826959) (lf 9150359765465805717532) (lf 1826959) (lf 1826959)) (node (lf 15637979273) (lf 1004423674591936554) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 127555966140476) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 3490133) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416524425) (lf 8855446054063609479208) (lf 12416524425) (lf 12416524425)) (node (lf 1089988771729391762) (lf 1099000917779185732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 1044938474623008828) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 9663963152) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376620322962) (lf 138552827412566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (lf 8389615731)) (node (node (lf 3959660571) (lf 8265105194513416765456) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 9298240000213807661152) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 8117450179329202356244) (lf 7852564549) (lf 7852564549)) (lf 2023663))) (node (node (node (lf 11208351879) (lf 3506479) (lf 11208351879) (lf 11208351879)) (node (lf 15100813469) (lf 9297996768450533867548) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 1564752) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 13556711498) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743109) (lf 3408225) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167055019) (lf 8264961094718503436332) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852466245) (lf 1062960575552520266) (lf 7852466245) (lf 7852466245)) (node (lf 1135043461982863588) (lf 1044943972181147718) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83572884127876) (lf 7084234350616960499728) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953558569) (lf 8265123229802647207990) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 9002677717688710758412) (lf 139103053766813) (lf 139103053766813)) (lf 68727329366109)) (node (node (lf 51131384569877) (lf 9150287705672744402968) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 12818939916) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 8707745999584586399782) (lf 16040927463) (lf 16040927463)) (lf 8657969217))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 125355869667460) (lf 8855419025868775440412) (lf 125355869667460) (lf 125355869667460)) (node (lf 129755929673868) (lf 16376127604) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194347) (lf 15838576728) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3178861) (lf 11745239183) (lf 11745239183)) (node (lf 103915460059277) (lf 136351119769646) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215052822) (lf 120952655151192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577880279)) (node (node (lf 14429905047) (lf 9150341744470226436112) (lf 14429905047) (lf 14429905047)) (node (lf 101717107875993) (lf 8265105220901695832128) (lf 101717107875993) (lf 101717107875993)) (node (lf 106390194929471084095537232) (lf 9002893890470824935436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 141304224719037)) (node (node (lf 121506572181645) (lf 113259898847256) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 12819005460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044840) (lf 129753781469226) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 1319063) (lf 8043708241229526974488) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 1004411579695415334) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 12348751928) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3342667) (lf 5033517067) (lf 5033517067)) (node (lf 57727112241161) (lf 7600878305864728363048) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756686) (lf 891820484734795844) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 1098979471933440056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724123619464) (lf 3375485) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 666607517547266056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 136905775456441)) (node (node (lf 101715631349909) (lf 9150404794865009737744) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010609527555859234970) (lf 8265123247394833252438) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 127553281785876) (lf 1876163) (lf 1876163)) (lf 974959))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 2214830097) (lf 105563585773596) (lf 2214830097) (lf 2214830097)) (node (lf 127556637982856) (lf 12819300408) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129722662957) (lf 115461874925636) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 24740957921293) (lf 3473751) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962468488) (lf 102266124582956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973368901) (lf 122608834773062) (lf 5973368901) (lf 5973368901)) (node (lf 16846315731) (lf 8707854098070271393852) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 138553095848026) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 7231970428395444469768) (lf 8389369947) (lf 8389369947)) (lf 8255135803)) (node (node (lf 10537361547) (lf 8855419019271705673744) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187757) (lf 14966390792) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908965) (lf 103365233573926) (lf 1908965) (lf 1908965)) (lf 1958079))) (node (node (node (lf 13356032135) (lf 3309875) (lf 13356032135) (lf 13356032135)) (node (lf 12953329809) (lf 9150449837458353291292) (lf 12953329809) (lf 12953329809)) (node (lf 14832722117) (lf 14966997074) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091565) (lf 14093533264) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 1053944578930204810) (lf 8265006130714777223212) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6241689621) (lf 14965997648) (lf 6241689621) (lf 6241689621)) (node (lf 138555110105316) (lf 134148203937872) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3691192343) (lf 85771570872336) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 8855301948771138011194) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 103363488743436) (lf 16980353181) (lf 16980353181)) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280084) (lf 7084306412609045069848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1004411577950584844) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1044926379995103270) (lf 16040911047) (lf 16040911047)) (lf 17249050849))) (node (node (node (lf 11342520455) (lf 3506497) (lf 11342520455) (lf 11342520455)) (node (lf 30239724216359) (lf 9298167905236374257692) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1099000916571226162) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 129757942218856) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3342701) (lf 11745222791) (lf 11745222791)) (node (lf 15906349229) (lf 105565330604086) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568553951382) (lf 134148203937855) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577650871)) (node (node (lf 48929945346069) (lf 8264916043329066860560) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184553) (lf 9150666030031676768320) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471083827036192) (lf 8707854071681992327180) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 139104664527037)) (node (node (lf 8117414157133615939732) (lf 131951596797976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 1004410478975811604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404841) (lf 990885382684540970) (lf 132506789404841) (lf 132506789404841)) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 270359) (lf 8855256894083166552088) (lf 270359) (lf 270359)) (node (lf 614467) (lf 81369766551572) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 115460666966066) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268778629) (lf 3227973) (lf 10268778629) (lf 10268778629)) (node (lf 127005338443943) (lf 95668786282536) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 105015709204536) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 7231970454783723536440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567594852366) (lf 105565599039546) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973401625) (lf 1062977068226936936) (lf 5973401625) (lf 5973401625)) (lf 66528305946681)) (node (node (lf 48932092846101) (lf 100065222246416) (lf 48932092846101) (lf 48932092846101)) (node (lf 1116998273120780440) (lf 8855401038958056620110) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564941984) (lf 747678907909849108) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445872513900345000124))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1409359877) (lf 1409359877)) (node (lf 1269903) (lf 8265123213309972791320) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 12819185706) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 107764756545596) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 1333122668064743432) (lf 9150449844055423057960) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7718199315) (lf 1004418178778546244) (lf 7718199315) (lf 7718199315)) (node (lf 1990771) (lf 882808886963765308) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 93467615510536) (lf 138003542139083) (lf 138003542139083)) (lf 1153058410315284712)) (node (node (lf 828750302635278484) (lf 8265006115321614434320) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548349) (lf 9150593984532266614870) (lf 1548349) (lf 1548349)) (node (lf 1089999768121016514) (lf 7748461254658811691028) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2105583))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 6509830169) (lf 131951865233436) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 13154115652) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 134153572876356) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816082665643) (lf 123156845821996) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241804309) (lf 1099000917913403462) (lf 6241804309) (lf 6241804309)) (node (lf 8121131123) (lf 8117513256112264724548) (lf 8121131123) (lf 8121131123))) (node (node (lf 1946329093) (lf 16644595832) (lf 1946329093) (lf 1946329093)) (node (lf 135802102669479) (lf 138554572243056) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 945830694444744712) (lf 68725987057693) (lf 68725987057693)) (lf 16846315739)) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 1004418174752014344) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 134151559610406) (lf 2007269) (lf 2007269)) (lf 8658067569))) (node (node (node (lf 22541666230281) (lf 3178809) (lf 22541666230281) (lf 22541666230281)) (node (lf 352291) (lf 8855364982673246896156) (lf 352291) (lf 352291)) (node (lf 15906463885) (lf 14967079004) (lf 15906463885) (lf 15906463885)) (node (lf 9298240007368016167084) (lf 16375513168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 8855446056262632734764) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262711205908) (lf 115455096979538) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986798679) (lf 1098993765584666706) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893319) (lf 8264843985735028801552) (lf 10268893319) (lf 10268893319)) (node (lf 66524279021593) (lf 9298239979323086733370) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 127552744914956) (lf 778327) (lf 778327)) (lf 114852675792886373586534460)) (node (node (lf 103914386186389) (lf 7600833261072361553944) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 76972190007308) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 107763548586026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17248952545)))) (node (node (node (node (lf 155659) (lf 3293453) (lf 155659) (lf 155659)) (node (lf 516123) (lf 7896071238244798824472) (lf 516123) (lf 516123)) (node (lf 1663171) (lf 1044916484390510612) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 134152364916786) (lf 16712081641) (lf 16712081641))) (node (node (lf 11342651529) (lf 3211591) (lf 11342651529) (lf 11342651529)) (node (lf 1035927981531660455) (lf 113260972589096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1071978770998050958) (lf 882808887433527356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856913489) (lf 8707709980683172020280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 3375481) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 136351925076026) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967257) (lf 8707493781512778776584) (lf 8120967257) (lf 8120967257)) (lf 113643749955258445950943288)) (node (node (lf 84628054252200188107210772) (lf 117657408552976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 8855419053356566134862) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 101165002326036) (lf 876647) (lf 876647)) (lf 1056891))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 1564823) (lf 92369446043676) (lf 1564823) (lf 1564823)) (node (lf 15637995717) (lf 1004418177033715754) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 115461338054716) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 101716168335497) (lf 9150548923247225389096) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 1004423676336767044) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 103359999246396) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 133053390700723) (lf 123159664394326) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675162) (lf 9127460872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 7896134284241535614992) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 9298167939321234718810) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 8707709960891962720276) (lf 7047258181) (lf 7047258181)) (lf 2056431))) (node (node (node (lf 10134560903) (lf 3359023) (lf 10134560903) (lf 10134560903)) (node (lf 10805813401) (lf 7084387479601361141788) (lf 10805813401) (lf 10805813401)) (node (lf 14698537163) (lf 13557555274) (lf 14698537163) (lf 14698537163)) (node (lf 132507057873069) (lf 129755660517446) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537246859) (lf 3539291) (lf 10537246859) (lf 10537246859)) (node (lf 129205167038635) (lf 6863008545114027376684) (lf 129205167038635) (lf 129205167038635)) (node (lf 6241853509) (lf 122609103208522) (lf 6241853509) (lf 6241853509)) (node (lf 139104933028083) (lf 8707908145663846449220) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702645114753925252) (lf 5756068777307456864272) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 8855301946572114755638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 1062924286098604040) (lf 123709890977949) (lf 123709890977949)) (lf 16846119099)) (node (node (lf 18143888187405) (lf 7084252369413516525592) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905906333) (lf 1004423672310235144) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274567) (lf 9002857875967457067046) (lf 7047274567) (lf 7047274567)) (lf 8658034785))) (node (node (node (lf 9740061028098951421958) (lf 3391803) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15369314437) (lf 8855401011470265925660) (lf 15369314437) (lf 15369314437)) (node (lf 15906611341) (lf 15839256684) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 134154512400466) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3228009) (lf 3154239499) (lf 3154239499)) (node (lf 12684992683) (lf 105564793733166) (lf 12684992683) (lf 12684992683)) (node (lf 103367511432038939215151174) (lf 1044950569250971730) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130791)) (node (node (lf 14429642899) (lf 6715371526736136437776) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 8855365002464456196160) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 846753701665669132) (lf 1827031) (lf 1827031)) (lf 139105067180221)) (node (node (lf 121506840682645) (lf 100065759117336) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 1062972117002059788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 11409227818) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 516111) (lf 9150449835259330035736) (lf 516111) (lf 516111)) (node (lf 1876165) (lf 14966636582) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 111063023042616) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3195211) (lf 2885787659) (lf 2885787659)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1004423675799896124) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 9002893914660080746552) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 119859653066816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12691900407449987498008) (lf 6936642379230459625480) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 113643749955257345633878072)) (node (node (lf 101715094462613) (lf 136349106503696) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399648939) (lf 9298167932724164952142) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 115458653700116) (lf 1892581) (lf 1892581)) (lf 1007727))) (node (node (node (lf 13221568645) (lf 3522847) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 95667980976156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15570878660) (lf 1062954526829281322) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930667) (lf 129754989428796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740152582155) (lf 3359063) (lf 24740152582155) (lf 24740152582155)) (node (lf 15637881001) (lf 9150593959243499175976) (lf 15637881001) (lf 15637881001)) (node (lf 1089990970752647314) (lf 909835982755938374) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 1062952873400926268) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 9664225296) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 134149546344456) (lf 6510321755) (lf 6510321755)) (lf 8389615707)) (node (node (lf 6107144219) (lf 8855401004873196158992) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 9298276037806919712880) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906709733) (lf 8117513229723985657876) (lf 15906709733) (lf 15906709733)) (lf 2023647))) (node (node (node (lf 13355835527) (lf 3522863) (lf 13355835527) (lf 13355835527)) (node (lf 10805780625) (lf 7600923335263932383260) (lf 10805780625) (lf 10805780625)) (node (lf 14698504331) (lf 778320) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 120959835799626) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940485) (lf 3440993) (lf 9731940485) (lf 9731940485)) (node (lf 837765199746654346) (lf 7084387488397454164012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5973254165) (lf 1062972121162809418) (lf 5973254165) (lf 5973254165)) (node (lf 138555110105330) (lf 990902974870585418) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 7895891089861657165840) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 9150593966940080570422) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 91268860657676) (lf 16980386013) (lf 16980386013)) (lf 68727329366077)) (node (node (lf 51131384569869) (lf 9297861658262689251352) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401632412) (lf 14966423564) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16577798375) (lf 9002893904764476096550) (lf 16577798375) (lf 16577798375)) (lf 8657838145))) (node (node (node (lf 9731907719) (lf 3408193) (lf 9731907719) (lf 9731907719)) (node (lf 15302197380) (lf 9298140883638609985564) (lf 15302197380) (lf 15302197380)) (node (lf 129757137682572) (lf 16375513183) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194343) (lf 16375513176) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3195245) (lf 13892722831) (lf 13892722831)) (node (lf 130304812884139) (lf 138550143057966) (lf 130304812884139) (lf 130304812884139)) (node (lf 118211661586583) (lf 122610311200856) (lf 118211661586583) (lf 118211661586583)) (lf 16577880247)) (node (node (lf 7896026202252887867526) (lf 94567664025616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297257) (lf 8855446067257749012544) (lf 136901614297257) (lf 136901614297257)) (node (lf 106389051217826615441096736) (lf 990868890010124300) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 141304224653501)) (node (node (lf 121508719730837) (lf 117657945423896) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 14966489108) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605860028456) (lf 134151828045866) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 1204363) (lf 1204363)) (node (lf 1319055) (lf 8855364980474223640600) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 1004418176765280294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 120958627840056) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 8264961092519480180776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513262256791076880) (lf 1004411581708681284) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507124990184) (lf 945857082723811384) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87970662170764) (lf 3391869) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289668611578869858322) (lf 138551351017536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104575551798932480008470554) (lf 8707529810309797806088) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 141303956283625)) (node (node (lf 101715094446217) (lf 7084387473004291375120) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 8855419057754612645974) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 129752305074196) (lf 1925351) (lf 1925351)) (lf 974943))) (node (node (node (lf 1220741) (lf 3375401) (lf 1220741) (lf 1220741)) (node (lf 4362346525) (lf 113260167282716) (lf 4362346525) (lf 4362346525)) (node (lf 15570878600) (lf 14966784056) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930605) (lf 13154058308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 7852466259) (lf 990900776048754758) (lf 7852466259) (lf 7852466259)) (node (lf 16846315699) (lf 9003002003250161090620) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 846751502642413576) (lf 6241869853) (lf 6241869853)) (lf 16980599027)) (node (node (lf 12550643867) (lf 9298140877041540218896) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 1004410478170505224) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 107763280150566) (lf 16443613413) (lf 16443613413)) (lf 1827007))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15100813457) (lf 9298023790048298139676) (lf 15100813457) (lf 15100813457)) (node (lf 15906463941) (lf 1564760) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 720976) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064422538) (lf 8855301941074556616748) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852498965) (lf 122610311200848) (lf 7852498965) (lf 7852498965)) (node (lf 8121147507) (lf 1098999263142838352) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838675991) (lf 6862891436130552741904) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 9298023806540972556346) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 107761535320076) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 114852675792889672658419772)) (node (node (lf 85837127663781805736280076) (lf 7895963151853741735960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 1004413776973873164) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1062940778773020710) (lf 16040911015) (lf 16040911015)) (lf 17249050817))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 9298239962830412316700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 846777891391242296) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 134155988795496) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3285391) (lf 13892706439) (lf 13892706439)) (node (lf 15906218125) (lf 123157516910646) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553853078) (lf 134155384815704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2039929)) (node (node (lf 18143619751945) (lf 8855211853688846254096) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 9298239982621621616704) (lf 136902151184537) (lf 136902151184537)) (node (lf 141302345474209) (lf 91269397528596) (lf 141302345474209) (lf 141302345474209)) (lf 139104664395965)) (node (node (lf 8117414157133615939724) (lf 136349643374616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 1004411578487455764) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016103) (lf 101167015591986) (lf 16712016103) (lf 16712016103)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p31397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c10384f2a0af1f3c28785451536090446f81dd105f22044175037849a40da82ac1b90e7a129429050538e8a0e7a828c08b04ae046402a80f5051915f62b1857ca09f143c2828aaca09b144c28785051445412e33b86750b4d412646b89119226244254dc563048215142bc49dda0922a6c4ee835913b52a6e1b2835f153541261b3835d06c6280a823c5db0c294116028803301213f562e48fd4a0871e943d68782896b1b0425a4aa1837a08da50bcaa1142d41060de80cd03f140fe2b786f9085213fa81ec56f1e1a40b437c84fea077391c6d084cb1cdd40e612d81a6896b04fc25a50378ac61f5c2bc8f7f07e540d60db84a50a3d349601d82ff04e916162b5825b0fba16121d0c3e70741344610d822503452d4601a805101212a9e12d858495432a9c1b0835715412a9e553835b16a1342e6928d1103a2342a50bca0913c60d5450b5033826a12da818c01d012140be3d386210f1140b60288292a05715b42b784b0a053178c2ef87c0864309a41905027849e068a812c411026a12d2811c7450741408630e826705ca3d827bac7db1ee9407e3ef83fca03b104425a501b8b9e01242f9806d203323c4401c8d1100522562ed828e909f2254427501781d60c221d1c3e7074540561f387450745404e0df81fea02318c405782dca01f094406c811e86370fac18d500d87ca094c1fc500b8b8e09e27fdcffb200140266ac8d5d05ca35a2803c5af0be5401618b90038d0619fc2d3500184ce025c16245898fce16227ffc7eb08013ff6154834d05293fee42188069ff334a40878d5a9fef363c69481851c393fd67fa8ff715fa0d945814ff786ae0d7c58e4ff593fe27bc1ac89f29fe700fc0a74ff18f5a1e8c3974fef8f8e1d827f6cdbf053a390a7f5c16b09f93fa61f386b30d6e0e92791c4070c3e3c8c7f14fe7843608940d24fe587ce1acc35b839e9fc7099c04e82c49fc30bec7ec488991a222227efc21b044a06aa7eec5c9008609da7edc03b04e13f6601d82789faf1dfc36b481f90e6207a7eac04304e93c362f28f0c9fa7143c2bc4fd187ca1fac13083fc9f9f1fac2c34fcd8fbe1e227e5c7eb04c23c4a7e4c66f07c603ac1834fc781ea047a7e2c3cd1f871f7c7894fc18cde18fc34a4fbf8f960fc27dec5630fa6126c2bd4fbb84ba3c4a7dcc4030b6610527dbcd5f05f6389a7dac0971ec93cae2d88f2a9f673e443ec87c09f6310342b8856f08593e3612f8f8c9f5b1fac7d647258e3a1c943e04859813a0b0a091c91910b10476091821f02393ebe01f82769f5b15ac13085889f57095c0d6c0f7023506a60d4821d035912e609f84b8867f0f8419f4fa98ffa22127d3c5bd04e93dee1ee8f7a9f4b00a420a4fa3881a015c080842c9bf3099c1348df89f430d0c7864f9f80423c5c194834c9f3b00ec13a4f9b90ea3e66495884e9f2f2354414c92110513e5612c8f9382d606aa7c8c7410e7e169a7c7c25d1f1b03d40904f8b8c521a1a7c4c3e508013e1e10681109f0b06dc2914f838cde09f4184448f8ae204042474f818ac609347bd857b1eff21f47bec8dd11b53dee12683f49ef300e479a80209eef0f9c3a68f758cea1f027b9c6c1027e0cc27b8c0f504ba04627b7c6b10b4e080e37786d88403080410d82029ec316547b086469edb174c02584208ffb246c3fe4f6b8cf61a827b4c17900d91cc602e843c8e5b1cc43d2872c9ecf1f6c3c14f65804a043c0604f638b2a3d8647a891911c13d7e3498f5d8c36190a7adc61d05ce190a7acc24f034d3d5e07381e503d608da7aac4150c8e3d4e44388f9921a23e27a8c6fd02ea0d327a7c19b032a08da7a6c6bf0e9e0cca7a5c6fd02ea13f27a4c241043215e4418892b11a5207647f881c9e8f1c6438f87c09e8b208c46e89149e8719e43504f41843e087418d87b5069d3cfe1f0815d0dca0d0438a88611256243a79ec7430a5d05662de827282a7056400b81529e77028c0734f398ad6162279bc5db05620d161a2864980b20a4a322c6490b1a1912799c6a5033a053a352cf35046e065c0a7469f8d3e1e9c35240078c36191a002c007000a3cca79ac131025e08da792c2a904e1123e342848e8f1b0fac18c44938ae21a14249478b8f161e8c3c640098012000c7924f338d5a0c82798c571091d3cbe41e889391a2224a44ac92b1201223648c88948fe31fc444648439232210a796c88f112d3cae3ab86469e5305ac11b4f2780120004476c5cf083d1fce3f988ec911f1fcc4474f258c36112a791c44b0fee212244dc42f1c9120ee48d883a862b0fac18a47f78fee226a41cc91910713c8642d8847921a211a78fc5d10be53c7609a81569e37236440bc907102d3c660b7817300413c5e0b8816d00413c560b3816500413c4e1f283fe9e231d0c0e0852e9e1f03ac0894f0d80ba0a4a785c56d089e123a36ec3bf04a60ffa10bc217041a1ce41ca876310da24ac48e43f387ba0fca040c133066101d603a808100411b5e36e859b0dad2896288850f0a062892784c1331e0f1adc1984f05843a08940ff4f03849e05a40d54f018f561ea40f481ef046d3bfe10f822703fd3bf63d587a3037e0e8277dce370d2638d277cc7ab0f523bde02a8059046d2eb65d6850f0a0a2e725d6cbad0a062e8277ac03902ad36de25e84cf1b6d3bce17482e51ab13bc62d2807d01120082777c24d07e1) (ReplayFast.packedGroup 6 0x13d62b384f4890715a42414449880e1122226c4070899111e20384468af3158c2bc45758ac615d22bbc5630aed36de26b8db6a0670934835502f87ce414a79ec56d1e7916262b5858896a30aac5a8501f87ca407a7ffc2611ffd2a9e2b58aa6a0571ebc8174feb8ade3faa811c3e720453f8e20890329f4317947d04fbd84963ef27e2c7d71ef53db630f8fe29ea309747e344b98d8212e27a5c4051ed93c462aa8f109e4b00fc792431787d60c5a295c56d0a55116e207845a891b15c4246448b8ae2122a248c57109210d2e1f4834a869f0fa41a7435187d20d42258c41109610e961f383a4873f0f9c1cf439d87ce0e72259c411096514062b7850089ff15bc27f44fd8ade13f21a4c3e906910d361f4834c8dbb0f9c36e442d881a10b225bc411096d13e62b784f889f715bc27d43fb87ca0fea1fec3e507f90fe61f283f89e6719e478545338ada14ca297c56d0a5d14b62b6852c8a6315b429845838ad6160a2c0c56b0b01161e2b585869d1f10348384de186f241b2692c5c31a49377e208902a9baf171c7d74d8984a63f126c3c56f1e95360e1f48f509a3b16e436a48db8cf61a8a420c0db1f8d20860908055052110060c7834791ae0d0e489882086330a3414985df06310a8e2a0854716762d042b68aa683170d0c151834703160f944ff8a97080209744cb80671b762d44694418b86860a8c1a3818b13fe0e9c5a48b1d07ba1f2c12283f110f2244c4208a971b1e38740c282a090cb3dac57a434783160e344ff8fdd152e1b5c43282711fb609cc01a834711b621821a3c3471ee2265c0338d3709c234b2432c38d07ee27fc7ee82fb079229240a288651b12360c6c348659fba219446d827700260a442ed85e5006a10f246dc5970b7a1cc4148486593fe3f7454b83471f8e2d421a3cf71132e019c68e8d1909aa34820c5c03f04e20d1c58e83a707ba2d243e589ff048a0fc443c8913104220fc01f82770b7a050c7ee8e1d10ca2c0c0ae818b00c210f47868dba90cb00fc1f489ff02aa141c0998f51166520fe01f8271071a0d1e1e4815285471b5c7ee8343074e2d241a382a307ca09642008fdd107e21866e88d891bc2135c6eb483f874e3f74151837116060f8412c88db1666159c375816306822184432892b11ba209c41f88351d0e0f2452485491bbd3a1e7868fdd02b2417421e4ddf86e22c0c1f083a7152e0bec1de9051161e265c0da823d03be086408382a085472a5c58e83dd0f960fbc43c891310820a8403081a9070a05a415181a5049e29221a3cfdd068600fc13b85bd068e0f9412c84011bab067c22043478b2e0e9c54b8b49163a0f743e583ef10f2244c42082a1068e37267128e1309aa38721a3c061128e0e1421e83471b8e36fc26a8dc2868f0fa40ce81970e620d1c1488fb11a1e055c83a81e7046d343e09a8f351fd63e8a685c5b90c2a31fe2d086d486871b5c1a14aa19226210246dc16b207a069245fc8dd117d218e48988628687342c5a48d0f007e09dc2e18343163a2a844ff838d02a6375412287cb07ba3a4463f8e8f1f7e1d5443e8e8b11ba236c2ac8b410a2215e2550cb491a16343c01f82770b863f745508dc91bab388c3ab8e249b933a1c74884d51d112a865a48d0b1a1e0d0c58e803f04ee16f42cb8fdd128e0e140cb819f033a0fa421e87311f623724524814b20ea2a840104dc9877238c471383ff89aa38e21a1c03f04ee165c1388a9707ca41dc7dd89ff208a265c03383fb07fe0e2410d821f0446094c1a18f33149200741488d17161e0ecc6954da38cf61a7268bc2c70739343e6878b1d1a2e0e346d18acb076e38426d1cfdd13fe37245248a971bbe368c0fc82511ba9368e7ee8dc9149206fc58783ad1b45377e4ff8a9701b237564cb8b511b9f019c6944dc98772368e7438e9109c2368a68bcb1d1a2e05a40b383850526165c13b80350351345e54b8fdd0546292468b80e51fb5345e12787cb07ba07e40df8b0f075a0fbc43c891310820a8403081a485470f7411f83b91f7e21e4489884105460a842f480610881343e1f2907713fe345c68783fa9a2f2a5c56582711fb609cc00980350b2e0a4468b83bb0762292458782531a7b06fc0fc4d179ee2265c0338d2a9a1f41dc1c4834313fe0f947ee8a971f76265c5a883ff00ce086c1298a491a1e05146904d0f9a1e34f42708d169a1f0ecc3ab8b0f073a0bcc1788d1f03a2343a6c0c28d051e004c2cb82769a172d246dd8fdd1a163ebc2e18d811b8e1d5c6ea84d51bbd36068308dce9a173f74685907d163a36041db83b9075a2b2c5248b0f049e06fc0fc82ff20f536066e78dc909c2360283ed0771a1727fc1c6907914922a5c7dd899700ce342c6de907b9b8a1d5c6e34d0b8b86349413b80351a1541e61298f12a0ef0964789507580aa41bc148507384b606aa32ac64b0caa169a398c0510e610c4e3e08313046d41c602e85e5085941be07e80f9004141b61f486f302d20d32835c5630fae15e2834cd9b1c6607446b250678fae14442a2814515363e5c82d4dd38756418a25ac411096937466c18dd309c2361a6c1c4d909aa360a6c2d0671b0a13846e85067899a13246c15065876a418e2a29036a0c3372c26a8dc8a0bf05ac81f505d806a40b42cb8274a0b708fc1d59059836a0772103c7cf0ace415425288c5118e24ac49088d31172)) (q (ReplayFast.packedGroup 6 0x387c3bf8fdd1b91422e2ab8586a1131cd42be4823904621f283dc20d072922061b08880a0bb06dc39b9051894a148281ec66d0d2d3ed62bd87359efa2422364c6850f190cf66988d2d09aa34da151c2fb1fb50a8639b852083172d24150818b20a22c747da9051163a41ec150cb4905421cd41d38a490d922d043e4854704820cf481e8b1d07b60a8c82e821f13fe095c1f9899710fa3df4439857b1f7a125c5a28b290cf23ccc79890879676110c476503d867a1b245a0908702f23e2412e903ca10f20fc4ff5085845a06aa841c57921031d8c499c8ff11a91aa67de8f1b02250cf65248b490d922d042a387c90ac60a8439a83a706a60cf458e83dd110224cc43a887711fe1d8c3b086350d522394334868d0d422d1283fcfdd08811b2680b86c913fd3ffe1f28ffea02f096c79c46c994920a845a481790dae054c36481451b410a865a4818b20a22c74150907f1f6b27fc1278f391682150c1d38b490f9609341f9887d1efa405c0458087132e09dc7de85c31f6941fe1509051163a41ee8388b411692150c83d507d81da2ca283dc3a70f96091454b836107e221f47be9054a0e3095479c42a19692414458e87cb03160e9c1ed8a49047e0a8c10f82a11682151c82e89ff04ae0fcc4cb887d1efa21cc7de857b168a125c5948fcf8cf23ccc7e78f30854308fc54b83a7128a250c12f825b132e27fc033836107e621e455082a1054e17447ee82fb05fa0bbc6ad8e231bc6384c05c85ab0c3a10547dfc88910690a8e524823f16921f2c1d38fbf13fe0a8c1f98f3910fa2d047be82fd202e022c043899704ee3ef47dac5bd1f69405e7ee9017035141b601f906b8b7a09da7dfd05d1f7d41860af818ea0bb0e9c3e5823f152e0d841f8887d1efa151c82ac511206541460c59050a0a7070459d50519f12098412e8259168240f654b89ff132e019c7ee903d006a09dc04885bd208b014c21b503d8a2234c281ac42d0875013e026804f046d40163fa88349ee316dc30a483f84b23e2240dc1110d2a206c48543ef8cf212420c5cb49152e0e9c1a9818b163a0e141c687cb02d20fbc43c8aa1107e093c802806101160a9c4cb85e91e722d042a18f70a00b093c81a483f952e2c741c683a706a62d243e583ef10f22a841c2816907b6292417e82a3107e40d40309004a06b3f740d290179f5e16f4220500581160a9c4cb85e91f7e24cc24b849b16522d147fec6790d353f4e21184fe854714d41514fcf9676110c7e0c73711d93efe79c8b409ee324cc24b849b16522d146f9c6790d4520fe12d82571682265c499849709362ca45a2865f1e85062e0c5833d079220fc6d1c03504e120fe54b83c915960efc139815904e23f6c2cc85c3002a0b7441f4d278f92151c2bc4d0f8992364a41fc3f7053a343469a82e71a4d0fde6b38e7d05ce37ca19eca49031609ec5a48a97107e0dc458183e104fa2bd41fb80610116021c4cb827704e208f42e185bd077a0bbc6d18b0f062a0c5c5a281b50e7203a408086690f8e2ca42b484990226204c3fc833d11c90fde1fb8fdd128e343c177827302b22b2c7ed85c31b463dc45a289970c7e02f46b44d0f862a0c5c11a822d0f6a1a0c0d2803f1f5e41bc2de8d0f08793e9632f8f6a907f29244ff883f1f493ed634f8b449f4b3f7436b81451b323e7e6d084d51b253e1609f86c10665062e1a9818a9f0319ec4834f75802600740ab4f578ec216c43b14d0f87d6343a189c3eb06253d5601c8f569e933ff41484f4187d23e7a79fc5631e913c8e2018f54840f1b8c1034f0f87d64012777c5652069345e3e78fd2942f1f1c7e049dd86be3cfa499c3dd1f012106129884092630f9c68b492f8aca4152496c7411ee924ae04e8f2292430f8c80b491f93ba285a48dc56b1f9d24661ee8fbe9227100c7d248598c3e2162486c2e71f69241e3f486a091db15947c248dd84423d02468c40511d90c7e134831e87eb0f741fa430787c60c1a162c26705890b0e13382c2919b0924787457b8ac615ea20ec40508391086202842086830f841a0428184ca0a0213fc26504fd0c261f183088897101c225430b87c60c2a182c3e306090c8e134832291030f7477743f187ba0fc21f7c3dd07dd10562018414883f101420f451f8aca147a291c5650a4512062b484808a3b159428e4833910220ca43fc88110fd215e4408856904b2204412481b9102206a10cc8dd043122d646e88b4905b237441648a191ba2282439c8dd1199206646e881890472374411401190e60042408c87310212016439880490bf21cc42f47f591a21fd2455c8d11155203e468880e920b241c4824853920e214a426c907109922ce48988b29177244c45d48ff9242247a463c921118d22c649088b090df2484437484b9242212a472c92b11c91fe649587f8918b24ac46248b7925622da44fc92b113d21b6495886c918723fc461486991fe21a2453c90d114d226648688989017243440548a592362292470c91911c11fbe48c87ee8f4324cc3d04929925a1e82474c9310f41239e49787a091cb24a43d0459591ca1652471c8e30b2923864708594906f23a42ca483591ce165210cc835043120ce41b8218906320cc10c47f990620862008c7f900211fd63fa80108fdf1fbc008439387be0e4a1cac3df072914862b2852089df159c27744f38ace13ca278c56709e1) (ReplayFast.packedGroup 6 0x2c74126909b10ea3e6415283d3064a265c24b8b29037e21dc47f87c9206e07c43398aa10c6a1d8c399873721b52a860ac869e8ce70e9c0fb855316761cdc3b187610c6a136426a869f086a364a0f8c3a721de2c746e48b4121f640dc126909b10ea3e6415283d3064a265c0f88d3303ee344c36b84d91a6d07c654b894700ce42644ff81f303e203840678f1503490c9654b894704a2036c08e811f01d208b407a80f101ee03cc57a8b290ce60c24041808b04f609f4010838d16060c941a442a5874e37245a090ef163a093454b90fb213621e45508ec31692039432f818b0d3e1e942f49105132e125c5949103054a14d429c8477089e2cea881c5e922050a9654b90ef163a43ec1d38dc91682093484d887915423b0c072865f03161e9434f85e9220a265c1529099952e019c08789ff1aca093c0fb81a921320692882c11d22070184152510181ea403a87dcdc9168243bc5a48a4907b6151c87d50ff8886113c7e08b3aa1f70e9c6e48b41163a093454b909b10fa20b443c8aa11d8643ec4cb84971652197c7a1869f0f4a17a4152806100ce043c4ff81df03c606dc0a18b3b1e6643f610f822d034943ee1d38dc916822c741268a97213621e45508ec30cbe037434f811d0bd201840c587a505490a9e07480f7060e19cc59442a5854a0a9c13d835306c20d544ff8b0321f305a41a750f7811627fa87ac051052143ce59d874f21b143c616d83a4a1df3b0c3f4818a9f0f3e1c0ef50ed84be422a866cb1d219a2a5a870c5db0521372676187e71b9143762ab85808ab709542ad8586a15b14d42a58b3b036e1cdc29081dd099a1d8283dc30715e93b0e1d38b4520f62c748708b41049a062c3e183f310fa3df486e907b21c22d040c58ec30fda0f1c58783cf01b60944856507b9d8643845a0818b168a0e9c3ef83c9077e41ec5a450df8b8609ca86ac1c10a613b0e8708b4103161e9c5a28ec30fda1de4862c3a714922c7412090a320b70e9c5248b1d216621f44168873093612544cb8b2920b603dc798844f21a93b0e52490e11682062c3ef8b490a8e09043e18b45074e43142bd88d311aa437c462882911fe18d431f8acb077a2c3c7ee82a3036a1ce40ee8fef08ea11ec22188ed1676149427084cd1d8543168708b41218a2d12870d0e121d71564873c2550b0543865a2818b0fd62c743ee8b490f4e0e9c524823f216621f443b8873105a23fc87090e7163a2a5c2c1825b2199439e5248b1d047e42cc43e8873105a21dc47f90e121d6265c24c8b290b06087c8738f30a1d7292458e823f216621f4439882d10ee23fc87090e984be160a873c443089e2cec872c1b70a82438e39b8522a1c314d42a58b3b036e1cdc29081dd099a3fba86fc3a7216143764cb849b1f7a15f428184cf09a212ec29b8b331c76399c72e8b3b082e12a436c50a38a8a4252413c3a714922c74859887d105a21cc24d8495132e2ca4413854520b7292458e823f074e40dc82d83d10e8a428c0d781b721b72cec86cc44f0a61428e1d381df01663eae28889ff01163eaa82dc3c50cca03745878477036a416c221844f1676130428f48278936265c1d38535104e15444ff8b3b04ae022c0db90a2a1af2bd416c82c11bd52136120884ca1ab14ec59d50d384c2161a868c543212943364ff838d06c23862865c0db04a20bb283dcacb161e18fc865907b15ea21044cb85432199433e227848ea19b1f1c8588fbca0f71ce450b866f058224047cc886d20f60c1a865c253093612544cb8b2901ee036c08f42178e721d8c10b891d1f320c1a863c1451b29431624d8495132e2ca486390c513fd432622781cb0e9e14c2863c0f704ba022c09050c5949205e40a98511218705146cc50c18846123285fc54b167606dc84b50bd884612443da84fea177097c79c50b989363eb45a050b7831a209446750b581ba047a859c23f215d42c646a88d911fe24143b187970d2942be3ea83f285db03dc08f418b85da062c1e7855d1fba0a8c13985c308f542b658e83a7049a2b2c3eb83f310ea3e645a2811f215703a407a8af50cde0b0418350a9903221f284dc7d707e50bb61768a491b9215145a04865806a09da176ca491b922d040c5886505da265a426cfbd10573e5c0ef42ed84820e9c8539095163a0f2c1e08acb161e02f40da81df105620a440b884d11aa04441768fbd01da18d484d50a7892e126c5a28b292143196c7a1486590ca022c85050a58af63df442a50a384821f4c24a8b2901ee06b4059846503be1234414842311aa2ccc2818578a1430a8c08e50958fae42541f9509f835242660b48384a12b3dfc2bd488181da1202432ca491b922d042a28a97031629246e48b4113fe21944cb888100ce34cc7ee82a3006a425423d488184821e044408fbd168a14442bb8497213142764828696a1372d1484ccf431651220612083a711aa237c414887f11022c741e08b0f036a425e0a281dc91031f5c440486590ca062c7ee82a3023a11ec04190958cca09c2432c9ff149237245a0818b104f1e0429a8241074e154459d81b7028a14440ee9037104e20a458e886d11aa0f2c1e0857915962c3c3c787d3072a2d1416088649b9337240c58557154d424e3a18530a0fb41f4088509190fe242a6e4cdc90a6a1602847c25f0b0d423601a906a9b93062c4ff8a972116098458e838d06c2))) (q (q (ReplayFast.packedGroup 6 0x6fc85190f3031602ec308867921022c743eb83a70a724282851c18b0176184433c9081163a1f5c1d38535214340dc33990898a06122c2118b32a1031fa4351455b817605f42ad905b8fce41c2550c3f30ec6220647f88768ab7265c2ad8b408ff305340a580208ab7156c3fc8b488ab7156c58e824b074e426c43e88a1103202ec0c587db106e2ca4076811300c2196c308843f0d36106c3348482906f02ec3ed90a08ff3156c58e824b1541156e05d817d03161fa41e483bf15962c3c30886a30cf61fe205dc0bb21d605f21e6c7dd0ab50db6408883681772d145a0817d06da0f3458e824d074e0f3c56590af10ea3e641e38b0f031602ec12880db2156023408d40bb932e2d145a087d3110205f41b683cd163a09341d390af10fa3df42be80bb0a2227fa05dc3a702fa0f3458e824d11020f3c56590950a6a1f4c0c5829702f202ec59489450a6e2cea4a2c7430c7b070486c40bba15e21ec482887d1142206433680ed09061a5434b9105022618f405d901a910305f40c5849b092a265c594825101b602340d6436d86da05f4436c0db1be6062a426d0890d290db65a48b4516820e9c4cb824b06da2c742a1894486db05f41d383c9077e2b2c587863f0e72150c1b648278afa20561a3819086db1f4c8408fbc83e306dc0da8b3b161e1d0c87741d98fe623da0bec1f102fa076418ecf8f168107660f8818b03b20c740be81f103161254594808d01ee048412e88270f4e1de482d431d863a2c745248241074e428a18ec1f1063a2d141b683c1161e1f6c565865b0d423dac3fcc67521ad161618a831b0cfe0b7218eca4904820e9c18e90a316390c7652487d3063a05f40c5894304ba27fc7c4835306de2c0c0ae83930a8a39821c9c2410a6a15ec46b8511028a436a18ec1f10ef243120bec1f1031605f40eccb450cb642fa0bec39303e205f45a08a4906da2b2c4cb80bd047a0e9c24c8b290aae0c742c28b1d07a227fc859874510fa43bc0a2882d167606dc0ec439383e205f45a087dd11010c760f8817d1682155c3ee90d282fb265c0f8884d168a1f6c853899703e221345a287db0cb63d0c59480ed03e221345a287db0ac629241b68acb017a08f40c583a70222204c40a881710da20a446c887b21362c741e08943161e27fc1ef81b50ff207640ad815f02ba05f45998b030afa1bf41b7834d0f1e0c741c9484d94920e9c1b68acb0a8a213278dcf1b0af943160f887a70fbe4312858c22d03450db60f8836d0cba42fc0c548819492155c440507b859618ca7c7c7dd21d93e1e1f88f5790460642335cf17069d0db61b6866b03150db60f8836d1b931f7486e48818b0e096c4ff8153218d0db61d38b45149207c41e58b1d132e08fc5a08545128907c65a48a4911022d041b683db07b22b2c0f88b450fd2062c6e489970fd209744a38611011a1a7c35181211f1e047432b864d0cee03c407980d70b4e0b6c88180209d871d3c2994dc98a8e1f240c58ec3092e3722761c0bd04820e9c2bd88d511b220a440b8f86928709641bd8f8883e3151c0c583a7109a265c12e8943092a2ca404681f092870e9c2a3863f0f920904858857a909b090424d80bd1f7a213446c820d102e04421b6c36d1d862d12374c6eb02c613d2338c65f0d3d0b0e39c81b507be151c3e482410ac6234c46a886d105223fc1ca839303ba077c3b187611eae025c30e86ad024e190c47a88430246238416183210dd219c4472436d94922d244408b410a8e09040c583a706da2c744a18945893642521b6c18b06da250e4cb866b81ba37ca1b6c3bd161e1ce40da83df07da151c3e482410ac6062c14b83a7128a250c24d8fbd11a62354436882911fe0e541c981dd0ec63fbc7ab861d0d5a049c335907b10ce05141b68e18a1ef05a41a6466b8246238419086e90cd6239283dc37b028a27fa440c881168a41ec761d0d10315220683d8b490f8e3b0c52483a71f5a2c741ea823f21ee265c859887d10ee21cc450882d11fe42b4730854116761d3c0e590ef0a622ca4221866d110143de11f87c704be037408f80e901ea03dc57a8b290cde43dc859863510fa21dc43988a1105a23fc24090ad088611da883c0eb220b0fcc8548110a2071d240e1832b074943de33790f6a1f70b1c3c650f7a166424434a4ec383163b0c5a290bf0cbe41ea86dc343031d3b0e761907b9f5a0f6a761cec3132e12645948b490f8e292411e83a705c2436c3d187a70fd62c741ea838f216621f443a887710e620b47cc88ff215a43bc59d85410e6e41ec31a8762a1df113c0e58530a0f72ca487f8e791cae3cc4247868d125603a483d50db8f8e292411e83a71f5a2c74859887d10ee21cc41688ff215a2a9c4ff8153028a15246cd4ec384be3b0c2c48b44a1a3197c85fc6110d3d426622d84749d87097c5a48a4903160e9c3e38df301ba2b2c1ed863f0fd63e2448d837b0a6a152c4ff8b3b04761cdc85f8763124f20bc4934df3811a04726e4cb290c2237ca0f8c0f70241062e76181f10fb6062a0f8c1f11b922d048778b1d049a2d24550c3a721a119ce221844f16761cdc28e84bf0ec1148e0dc8522864b144487b42a5928e10640108511029627fa0f8d0fb1b922d048778b1d049a2d241d3909b10ea3e6415283d3037e0c944cb8497165207c429a853921e507c66e48b4121de43ec1d38ec31692) (ReplayFast.packedGroup 6 0xd42e18278a037197c480c901211a1a7a498ca492102406c4985081848208fc5a08fad1639406e05c80bb01ba3e92498ca491262434c80d8b40a0fb436c3e5887d10ee21cc41688ff2159406e52480bb20360ee4855501b817638b2498c0b90176234c46f8f9910fe436c58e8f5115ea24c47d2cacb077638b2498c0b904ba02ec85a8fbb1c5a0a9c3d183b3057e24c2794c8bb11ad23b612781fe9037231c46a465587e6077c222c82d10f902e64cb80bb128e02e458e84451596316462a8e2d076a0edc1d48a4916922c3c0df8745202a408c47680a3142e0b6c40d867b0fb63dac35187c10d76175c32a481b888a02e458e8997168a02ec5658e2d076a29241d48b0f037e0edc5a4901511da028c50b82db01660f345a087d7220a42540708f290c6a119c2478b290cda03b440d4f29a0161e2a50bc5991fb123b656580bb1c5a0ed452483b716920f345a091051ac20ba473290950cc2442c10044458172265c476844492630e8c587490185721a7a476c0e5163a23b45a083cd04aa02ec7168b49075a2c3c2ac901291db02ec7168b1d128e23b457a8931161e0eb45a48c59017619942ae8e6108f61e2c2e486d90a6e1ad47888b3a91db2c743eb8d61220a02ec0758901168a23b43ed865d0d420c0433487af057e1e241838535214923b66b0910512022d1405d8e2d1692197c73287570dae399a40cc7e71f49204e3ed865d1ed5111652482e101722c744cb9105017638b41dc83ab16922c3c47680b310262bd41638deb202a089c0e581c70f1a2cec334867b0cfe1a145a2845b16521f5472980ed088a3db4088881b1086206447a89090c8e16ac34b4813932e292405c8b1d017638b41dc8b4907562c3c47680b30e8a441486b881711b2285c5a087dd10262d1432e90a6942f1f5c2a2857a91db02ec7168a491ac207446ca803f022b055c0e18133204502e64cb80bb1f962d0405c82531b1244547898b49168a1e8c08a8acb221a18fc7168af51cca0ec458781bf07460b542e18666822b02ec1299115168a36247e58b41220a285c57a8481161e03945a490531f7a234c4628e6116921ce405d8e2d0aa62cec36b81b90a42399c26487571c7611a473240b9932e02ec52480b9168a1fa4789821b022a29244cb8acb017a02ec7168d6107760ebc5a48b0f0cb640547b586a1014619d416d4115968a441405d8fcb16821fa4789825913fe3ca446c881707f623b405981150222019c0768a971652184433c90809e53434c5a4865d214614442bb48ed817638b46b081d11b2a197c34f83938b7a0adc7d740b9949202ec7e58b41132e1f4c05c8acb017a358471683bb075e2d2458790c70fbe27fc78983fb04360d4c80a8f3b006200e46978d9502f607541c98e60890343141638f130436087c79440b9949243bc57a80bb1f962d0405c90ef15ea02ec7e58b410902151c5a486652265120605991051f7a398446c8465102e123c83e40b9817638b43e98a49220a358405c81d703a23ef46ca88d311b2227c4628817120a23b4594866d01da120c24086970d2a044c22185ab0c6a11d47ee8153052e05e480d48ed891e1a140808443089e43ec59d8b0f0e7a23b2877c0bb1f962d043e9910501d643cc059811121de205c31a88d91f7a434c5a491338fbe428a879ce2d0fa6358487981d71f7944c6128807f004206ec0a581f8a25f1fa47dd486d836a21b2896c1bb037a0082436c3b310d944ae1b089fea2530ed45654fc384ba3f0a893c547077638ca42ac8551f323df443a857b03ae426a892c547077238ca891c1c103fd0d1e0df901483270d1c0c951218b8a1b6288fc41b090544363e9824b221a150c7de510d8cde03ac46988d91f32205c4828fc9221a044288ec7a50f5a1e22850c81111f924c6850821f037e24c485081f9026600fc83750958a6a157484a83b71691446e1568dd6a2331bd43e051178d761f0288ac25322271fa4789511184a6404a887c03f201544361738694a21700fc13c50a1837e4282884c7f71069441e01680c4a20b02ec124824b163a242e7e58b409203285c58e87d30cde02cc8828acb220e1a54480890b1f3221fc7e482e32135441e17482e721363e6c7e45105942e2c743e980eb017643cc7de857d0a6a3c142a18b49220a3f2415f86650601441642a8f99103221d40898fc500c20d4c0c489ff049e06aa50bc7d31b122d2450b80b321de18fc0728aca942f36245a482530fa602ec8298fbd11b243cc4828a171595414e05d85350a72414c0ff50f38cde234c46c8f99120a3f2434a82bf0c6a0c02877c0eb0cde206a876c6b10db143760da83ab03bd436e1dc87cb07e5204e05d8fcb163a1f5411e80eb0cde441c86b881b076a0eac1dc8813102e206431a8acb161e2d247cc887b12121d143ee8fc912420fd434b8785057e0a6c7f28a9704da1b62161c3b30585435e0758110a1a7151c3e4857aa18f1f7c83b50c5858e1e8c3d383a3044e43ea855cfcb1639429e2ab8788a14702ec29a853b0f121d0c59d50a1858e3ca687d87af074521b639c8394906f1f9c2c3417d8c4e0b6205dc17d10da02ea0c5c56f1e5102ee05d817d0316416c5a0455b8f962a820c5c55b132e02ec0c583a70496125c59486110cf2420458e909b10fa21dc43988ff214220dc5a450a1831602ec30886710cf242040be875107a6)) (q (ReplayFast.packedGroup 6 0x92c05d89471216038406781af163a426c43e8f7d0ce6089c07f81fd0042052c4ff854320a919ce05c80d303260c9441b8b410496426c43b88ff10fa21cc7be87c9092e2ca433c8f331e622cec29c8673206506be06981af0649242e19280b901a6064c41b8b41092e2ca433c80bb128e080477f81ff20a635c424881bb037a043c21380210066350241bc255106d0c965a283251216265a0d6c0db0359242e4858b2901a609440c980bb128e036c0d6820103fe292601980772259242e0698251032602e424a858316810c960c980d30172126c8738b40854b108c24841938a6a034c05d85590aba2d045a48193054a036c1928b45225e2c741db9088864b034c06d82510f9202e405d8495165215c407b8fab035a022c04189ff048e15e446f887f064a2c741f290b515960ec458781bf03f23cd40aa432592163dea152c19301a615745a486d70ab22d0405c89970936125c5a28b29054a2c741db83ad15960c9458747338066013c010432581a6039432f80bb128e3d0c180869f218a3bf416785bd0c2217ec57a85a7152e09dc7ee86c1064e00fc81d8b03051e09f46c242a58172034c2ac8b41132e126c5a281af817644520c9c0d30ab22d042ae8b490f92154c59d87370a6a02ec0c98b1d049a40dc1f98aa10a06144443e88770c6a2ccc4ff887311fe15bc0b5824f0ec212fc290851d035e06e42218b0f07ce08dc192899701b603c407981f9054a11d2192c0b90936125c5a28b290cf20c76211848a8327034c2ac8b410aba2d242a98b3b0e6e14d405d8193222a2d12153ceb91b5a13847534257833e00cc0f8c04f0121064e12987c90172126c24a89971652036c07b81ad1f5642d40458acb13fe18fc123908281b324cc2bc40d39492034c58e81f11682095c06c825f0b0e1f740c98b4883e30c745a4825701b229240698b1d047e02ec19280b301ba2b2c1da909b10fa20b40f88b450fb6196c3c490a30e8a437458741f181a62c7452480d9064a037456583b50196035c059831d16921f5c12b823f0172125459480f703e2195429d8b3b089e3f0c79887a7054d0c9618e8b4901a62c743eb8257149202e405d8325076a0eac5658b0f0cca1d143c487db168a125459485451f9d0c9618e8b4904ae29240698b1d047e02ec84d887d10e60c945a287db0cb61e2423b90a30e661d0c84343259492151405c84951652034c58e87d71f9d0c760698b1d04ae292405d912484af036412b831d064a02cc0698b1d0fae095c29a80d9149208fc2a880dd16762b2c0db83b50ca90c9683e8b4501b2034c58e8a49064a0ed4844cacb20360472192c53501b2034c58e9037064a047283ec0d3163a1f5412b853501b2292411f80b90aae15445a08b3b092a06dc5948fcf0166037489486549f9f036452480d3163a08fc7d5857911be21fc7bd811d12170234045912b152d095e52480d3163a08fc5a490db10fa20b41dc853501b241f45a09037064a144428189ff1666095c0b581a50286078c059811d01b30364485899701763f3c5a287db0cb61e243c587af0e7e1a6c80fc5b90db13f3e05c849b16821f742c04fc38e864362485c0d9132e034c4854c198cba1a82485cb1d0172155c5a0849b092e2d1459487db0cb619e4420869b07d60fa430885fb15ea2c0c1c2828f152e0d5413e8c1881b32d244cb80d91492034c58e81938772152405d8e3281b303645a08a4901a62c7411f90db10ee23fc43e882d10e61f2c1dc90ac81b329240698b1d047e436c43e88731efa02e424d84970a8e40cc5a28b290cf243fc84440d381a602ec52480d9121602ec0c98fc316912156213848c854f251c29d90a31676119c0e2848d084e00820c9c0bb225e2d1406e8acb077618fc89380bb08de38da06cc0bb121602e406980bb225e2d1412e8a490fa6125459481ad00c2022c4ff80d91692407c1a982410a2205140c98a9a81b3034c05d912f168a097452480b90176125459480f7035a42d40458acb13fe0eec0a98511028a36b2069ca49132e034c1538b4881a7034c5a287e907ca21045a0826101b1210605c80bb128e125c59485710cf2196c34d85fb0c0e3e443c290ed0f810a9e0698b45047a02e406c821f04c209645a089ff092e1f242a38b290cf23f3c24888c50846234c599850b0af103660698b450fd202ec78940d3a17202e2064c169034d02e605c82a704a202ec4a38c5918aa38b406c8acb10822c741db83a916922c3c0df87450742405442a80c901a6285c16d80f5024208dc0278137004121563a281bf0742094408e811f03f2013c0788033026644c40aa484181b22b2c05d8e2d01720a9c1288fc3225e3c4c5a48b450f460ec431f8b0f1cca06fc1d1862701b6210416d80f1023d036605c82a70176251c06c900f023a03c4079913110aa0234866485581760a9c05c80d904a2403c11381f9128e03cc078811d226227fc0a18eff0a6a01847e58fbb07f22d043e18353048e0c940c9857a854f0a9c42a8aca9f4b16642d186d89f1f171c139493184e209cc00a859905b521564988a49017202ec7e18e2d076a2c72153c9310cca02e406e8a491f1e2d0412080bb1f86316462a8e2d023a35841808b1d0756074415f80350fae2c3c6ca8855058e2bd40a98157054e095c79a49319692292405d8fa51262089c10d90b5017142562de8fd8a103) (q (ReplayFast.packedGroup 6 0x46be3a28784a35b17447d551ab8b9e17ca85ac6fd216946a621680530881469616681c70739467e2928fe2a3371f441f889170e21195611f8654a3331dec8cbc5bf0db506160c2806ca2d7003c19151618c3a191a893c3ad157d245e43f89169e5b1f441fa4ad987722b62793c6130e4d36062cc91829a0f0f9c1f483e515f62bf41d58a388b2316441904ce1989631d461b8bf509c2311266ac2f12281330e30e864298970f9c1f49150986f0f9c1f48dac982b30548938d81198633548cb8c1522c2312c61b84610875312e8cb8c68986f30548b08c4f189630dc6c08c55001311fc0048f2d1e4d33568938c14986f360461b8c15224e330e5dd802517a930de0019197182a45848b5846108da338466a8d07198611fc79388911132112c30f8c3705e245728b5cc15224e46626c0d19b22d636048b1cc4508da31ba6c0d16b1b020a5c8cd9197182a45848938c69189631145dd84610092469462a8c4f11d611fc8b1516b9b02465c8cf916b18d1469e06088090ffa01aa8b5cc6f182a449c14b91a711e2200c8d48bbb17aa01248b5806aa35330548b08c4aa34f305414b9161189646962e791a38b5617c43498c54a2ef45dc47b51a18b56173c34985f103b2190a8cfcd812336465c6348c4508be30548938297233e2f5460a9161177645ac03587fb0fe2312c62a8c4f08fe23428cfcc15224e45845dd804918954676796844aa28f451c424880f2291360660a83eb07d236028cdcc15224e30542099199a32e458421d5197982a0fa41f582ad1129465635a901ca3271ad42d35191912620d28c7c29f0052222c44288050fe601b41af9006a31b068c7fa515d87ce0fa41f582d922ba0b5a8a9c2f322a5449e1559126a31704b43f751899e8a063a899d1331511461e024806ca30b1c1405c51838b461b5289fc179227d460635a9024a2ff00b420a81af229145f6009801d02a945ee3be86daa25f0fa41f2912ea2f3025c06051778fe617c28bac631015e0b7a8b9c90b0be545c630e88e0a2df187c225516d85523eba8b5c10f18a945a628685151369459e4dc895b0a1627028b2c3e907ca0e0a4a9c95306b225528b1c7f111a145861f483eb22bf179402e8294a2bb167c00d8294a2b70624036441d8b9e10728acc6930c85455e04c80c4a2ab1ad43694b7d87ce0fa409f86c106692d3e5be835f169d45061f383eb2281454e1f383eb02f9454635b832ea29f170c17f8fd8a29b0eac588514b87222c428a4c0970189451e1c8861d200145160fa8ef4a28728f451d83ad1495450605182d6a27f1bfc1c3513d8092108289dc08f035544e609a8154a26f043c4a8512fa25e0e1289ac6b51fc544ce899835506b627ca899c9d906ae2a32897c7ab0f721c9a895c0352253171c13b512787d20fac028828ca24b19bc34a50c98a1a432288bc87f0f4144562568500a21b1fa44a151058d7e445a3b1c7390ec52a5e010906f152d423e3f3908ea1ff1e3418d82cb050e169a87dc21f1e6143ce0b581a4a1df1e943da869ca1db02a404f8474a1bb036c12881fea1b309641fc50d783961d3c29749338f9224ca854c0f101e6008203fc07f00e60082845c25b0fba422a48dd0a907e90986130891aa1a70f247894ef98f4e3be418d50cd863616143d386dca193057c37184f293cf12544f350c78fca3e227bcc0a31ef142e612081b70a7620ae415857893bb17b44ee50b582ea1402413c247104d42b61238190a1571b8c38850a7837607e2852c13d027208da851c1ff202606f416e509b8e6e14f47f7508987ce06fc11b5087837e0e8a5cac5430a2240da4e2c0db023926c64d88bb3138a125c5cc49b19362126c24c8b949363270424a89b090df1a140808490872b0b041d4873d0372426c1ca886f10ed034e0698414868f0f1c1a35083849a426a83ec73d0a4525162a88944a0a706fc81150058d6e1b627e7c2491f921f547cc887507e93eae023828096931a145a44f7b8c5e0b72799c7370ec521c643881dc82db05b41a44ea781ca0f0c8094dad82660cb26c2c17509fd35ee0b584fe926715e44998760842f0b0410b4b63a0de0c6a5a4c10106352d1622b81c90a612d0600e814e9677113c3d187a70a622cce1138f3096531ce439b8b62963b0dbc7c487a50f4e2102587c92703bd21c6416887090630d0c4184b038b5e105257ac0470ba24012565c9270ec12a8601c80e6952f0b243c64a4982d63f4a4ffc1b70a41265e113853092171fcc471483785060c5c18a87b5106d2106141831b106f08b41a74481877a1202364c1010d910c9606081af9022222a0c9c88b0829034e2f980bb8fe6221205cc0b91216265a05cc1af0172034c0c98325106e2d0405d824b092e2ca433c88411692292454b8b0f043e094c12790c909222c744ff8b3b08460edc29c8b331596142c0af80e52066080446b8143068606340878d7a9083034c0c98325106e2d0405d8840952f034c0c98325035e02ec5248b0f2026039456583b7222a2c72524c3250172034c0c988371682125c5948679035e0ec41d68acb163a251e32f8906835f06bc485c0d304a2064c05d894701b6080477f81ff1492046a0d7c0d303260c9441b8b410176265c0d78b4910831f6c32d88410ce71ecc3c441af932e034c0d7821f04a619cc58e41af8172034c0c98325106e2d044cb84971652) (ReplayFast.packedGroup 6 0x475c65787bf0c3a0b9c2d58403005a331440586a7183a130c6794c1d8b8e473c36d47bfa3ee31ac3df87bb046a08c43db856d0ae2172c2e885cf1846171c8e786db0b461adc22d801b1f6230743c68f48901700b4201861d05ce099c2ca8f61101615248a44cc584ce00fc635856d0ae225cc68285c7239e1b6c35385a30b2a116c405801f198932be65784db099233b2657c61d05ce099c2d58ca723fe32bc20487550d563d828d0c61d04ce16ac20184151106221c47088f90bd6190a66fd1f90f761ec43d4845d0f061a6c2e4803f08ba475c63585ab23ee3f7413c829705c2337c61c8ce52342187434991590ba245da66fd2070c3a489c66d84c519bd489e2d5869322b223dc3f985f112e61d545a35207985e131461a51fb811e10fa8d0cc3919ca308c30e91a0a3f3172401f8231044615b42b88dd708ba473c36d86d70b46116c00f8155070244ea8e7d10f0f621ea43c483cf23f6054a671d1ef23f133168a481cd02ad317614b8fdc98a3007c0ab4c29911620448bc4bb1976214ec5da4647839a03120c9c1f7033e054a05fc133029d002605f8bf7032600b400484691891002663587bb0f521a74012802d0166191c0048bbd805a3122004cc5118b200940048bbd086231324dbc56f0ada26da323d1d719ae33c46588bd119f610c46718cc5240e13b48ed41938c8e064c63948fb98860b8c6144193817e2fdc23481931892475c47d4c2d88fe481247dc4c918b9064e3238bf7017e31ac639846918f2312488782e10b5e064c616464797ee31ac3dd87a90c6a1a7432391d718a2317447d8bc18d26316247dc61b013216ac2b7803f18f2402c170864311ea223422684a51661191e05f8bf7244e314463585ab0ad615b430d9229245623ec40888fd0c8e3cac3a891cf188523ee02080990f761ea431a869d23ae31ac06281cd0b9209dc0a9808f11f62f0462c522b98d616ac20a8c48a453186c04c91ed8ad615b44458887102247b2913c63517ee02cc170803f04f2172423a52258b5633946118f5f244711fc47a888d236547b647c80c50c8e07348f649bd8ba2011c14e827e936f26f425289b6978302642d58f5f21423d9247dc5ab0ad615bc5e08bc71786026430d86931ebe23d447d888d101e46cc22691b5092e12945d252218e1626c2903d1d719e215bc2b88431198a33ec903847f09da286a8f7c1f70ad615b48f7521f99e61c1464252118c4e0b72616c56b0ada1dec2af81cd018a452404c92111859485e19c8c1a979f09343eb83f51efe40ca05fc0bf179e485c606521d8ade15c42e885cf17e62ffe7478bfea42f304c2688c0a979f02fc5e791d7242e12ec2688cf2a4372f1c2188cb8a42f33fc2628ce8991b323438287031911323667f870b191947fe2b785710ba2173c60d8e8f193d334e8eb8ca6998315bc2b88c211d1e32f2611c56f0ae230947478cc6979f02fc68291d719da12fc67b49738ade15c42e885cf18463a3c66040bf97ee02fc8ff41939022064a3ffc6270ccd02fe8ea80b30ad615bc2b8847719a602fc67b8ced19be1ffc4b98431198213b423f8b8492e7337c05982350ad615bc111856d02362f3c08789bb094a26d23ffccdf19ee02cc6358235046215bc11185710a22140c28787ff19823a3c2188c2302362f3c14e810f12e6255c4dc838103551ffe3d4856f0f6e15c420d847f087e286c5c4819f0e5d02fe8ea8c6b243633a466d857319b6026405982350ade088c2b8921d08fe32e47478431183e046c5e38047053a0094087806b242e1ffc29f880b017d48762b58223045615b42b88b8d0a7e14f45328b970efa07fa90dc56b0ada15c428d84bb19ba486c0878bcb086232f423f8b8d0a86126c5c9865b171d486e05982350446485c08d808d1bad485e2b5856d242e15144dd4cd39996333c25d8cd2a433150c59e52178ad6088c115856d12ca26ec0ff85430efa26fa90ac7f30bdd484e0998332a4230bcc887520f856a2192905c5c7241548362df920b806a09e2904c70d1222239a903c4ed08fe15ac2b785710a222e12902c04b0ba6107a6efc56f0ada12cc6ef801d0b423ec244cc8992365480e0fb8152a4030bec8f451ff816611ca8fec2fd04f147ee6eb85c7007e1ea43db856d0ae2055c00f845b0b461b641c0872ea3f30c0488751f78ada15c48fac0af0c62116a8f9c13323e31adc19951ef8efe157a8f6c7510abd47ae00d80e68ebf22043af51e98b8e3f628f3c56f0ada12e28f2c351070d477e0998154a3bb1adc36d4aab811e2aaa8edc56f0ae247748ef8b8723b6125c4db51e38f761ea434e51e190161ffa8edc2350446476a84ec7d50cda092424c8fbda13a0fd239ac7d309363ef439a8696a3bf08d42b782230ae2125424d91db135d477611a856b0ade088c2b88b85174a12644da91db8116046a84ed09d10f547662e18faea3af15bc2b691d2a3ab1ad46ef51d3826a12ca25cc411097147462e18864a39f07dc2af51cd85fa437a5e9cbdd1d1e2f4a8e5c2fd2393170c88551c78e9e072c1d151c587720ecc50551c384b20dfc7c451c18ac6150c3658d1720921c428dfc7e10e5d46f605d85f0a2d316bc385829b0be5459e8b49166a377012c13f480d903a20327b1cf6322b146e63a1852aa36f043c06351b58132030204ac0950fdd46ce04c861b089546c630e82e72001))))) (q (q (q (ReplayFast.packedGroup 6 0x17542eb87c0a1a7094c86951c18a1e470219fc6e5067d46c62de82bca3430b1c8e3517b8146027c3c651778d3e11b408e517185723e9a884c1c10a5d43c6112821d03f542e6314845aa11b18842db85a6a00f015c11b4fb185120d3a7b1ce5f1e4734c40878d629bab0ae48464d05a20a0cca680c57101ee08da67bc245031d14ee29d8578929f08fc1248245129d33b651e8ce3828a27ca5d3c3ab148928a61d58a40944b28945148a250a0e2e9a66fc67d0b4d33162a5844f1676161c10d821f0a621ebc798448381da126433684829983028c16e4cb18f4e1ebc3c14caf8fb21c9a64dc7e52385326612f811e835b09440d64c9784a60ff2619c4c109b2135c6198cb499230d641ab8a28991b237c43f8fc4988717a46218c4d828612e2621c94b17ed30e6349847f09da2e1a61ac1f301460bd45504c33a3aa329a36ac6b70da930ae85588b7121d30762e38c1c984b171c01d8c1d855209da5ccc7cf2171252e5cc91d51296135c606c4cb19d1252e5cc91d51296329c2608caa9733252c5cc8cb509b232aa5ccc4e109ae33fa4a5c7bb183a1ea42f48c0d08d21a6c22e814317f208c42b5856f04461edc2b8894b23aa30942608c1f19b62f4c0d3872f209a332c23f8b990d2633c2612cbed1841252e3dd8c1d0f5217a460684690d3611742358bf9080a25cc3db85710e4e30942d684d9199e2fa466e8cfb08fe1a4c30d91b317321b1c4a59108984b33646128bf11a12489415582e11fa9303660691d51846341426c8cf69847137c2698cfe983b2fe420d8c178bd210fa606cc0d1823134c2638ce8981b33b42608cf698030f1c3c34bff8266055a5fccc4d0ae215bc7478c1697e707cc5504bed855644aa4b9c5cf0ba225cc6604bd385523f725e0c887165323e432049738b9e17445948c2323aa25cc5de84bd23fd2ca62e785d1097e13645e08bbc92e7173c2e885e923aa2ef426084bb001225cc2358b289783475c5fb4bbd8ade15c460f8e8f19712ca62b7857117a5238e05182da901716fc8bd47f3897632aa355c543172516562b5856f2099158628989fa897331ac2b0880b00761fcc90e84b90b8e11ac5fe85af08de30442328c0118061a4c13c827705c20a5c8bb8f5e89731fcc60987f3097231ac2d6921d101615843dd87a908ca11bc6008c110d36300c203861b0d261aac471859524291aae2b7857104ca252c5f9847f17fd16562ca88f90d96190225cc56f0ada1aac3568c0509722fe23f9c80b0ac211bc2b0880b1652475c5de8bc10fe633c42648d08978311ac0fa8dd702a615bc2b8808f176310ec74782bc8fe731ac405856117622ca45de87bb0f521a6c235846523ae1edc3948bc10fe62fb43d487b70e52202c2b0846b007631ac2b5856f0ae2323421b84412352165c4d880dd011a09d25f6ccdb0d5633925e0c56f0ae2172c4a6d1a9086d1fce2018bc119ca3364349861b129a238c3f98c8d0bdd2536646894c97832f0420191d70992487c665894d0bde186c4854bbd8f761ea434d846b08ca31ac5d891d70f6e32c48ff8c81194e328465186930812186c5de8729196a1c14355894d11c22f5e47585ee977b11ac8eb8ca7081207d42b5856d221e47bc178855f192230ac657875120412ec62d585af08d632c2594c561101607d40a9846b1ba923ee35785cf1ec1202e0048bd68b27099c2d591708ac300243d887a90ac2164c3c187890b8e3f845eb459397ee1584004859310162f5c47d8c7318ce1d6c62148fb8f761ec411a87a904560bec0f98fe105463c9418d83db07b216642cd894306de3fcc040801f21e1202e5eb87b70f5223ec397880a960703940a948fb807e1ea4111900b16061ea411188fa90171ea411182fb1f12202c36b89b696070ff440589b79a1234143ad8c9a91f707cc7c483da901723ec3aa875917de202c64c48fb97da34043ab8c9710170bec0f983da8f7f0cc41d2459397ee15840048c6b0f761ea434e87bf0ad615b45eb8c7318ce03942c98c588f7f00fc805910b0b92319c63c84db1891164e3498bb114fd1586004914f17ad0026004856108be2fdc5de856d0ae2189422d809308be118c8fb8c6b18922c0c4458811239623ec0628c4303ae319a2b0c5610b26302a2e6c693021e26da2c9c5610012164c60985cd09a230322e6cc1308ba13545fe4593801215842c991d5180a117425e8bfc8b2715842c991d51809164e2b084bb181915866358c730b5600248fb8cdf0f7e475c2c98c3518d600246398cdf0f7e202c8eb91f70ac212f4617456198d631cc2d5802d0012337c3df8415110e23e444588111106210c20185930a6a47dc3d485610f6e15b4133809705ce187460e91a12362030479191490c86238439383df071e2ca40da83b3047a1a2c34885cd03ba20bc3d04593a3ae16ac8fb85930d4e32bc01684151106210c61986ab0d5e307463e8c39026646c41c78332986716ac0168415110e23e48fb8c2f05ce456466d480ba3ae47dc6198caf198a202c6174cc5a3ee1aac60e880b187132be8eb87b10456329c35586af196a31ec8f783a323e530ce8eb85ab23ee30cc61acc2b23fe329c13382e70c3a10247b18ca2986747dc4058c32983b02cc671480b805a16ac20a861d05ce025c01691ec817702ec80347bf99be47dc3df8c351856475c2618c2e8f7f337c6248c6b19be) (ReplayFast.packedGroup 6 0x34862ef82909a373a042708d9e89ef13dc2994d199a86346468d84c91a41350e6a184e1099635226a1cd45099a350a980c047053a4b0a97fce7709c2366297ece471c7e13646c952fba07613342708e3ca5f317b438952f79a6239cc14e8dc2890b12147c552e79e2a06aa96dc6c125b53bce6f282e71c6d27561718ef31be9272e4e589d48e271f4438983f49923429425949cb86ca272a502cc9125ce0d9450252f58faa0fd2979cd670e0a35aa6cbc7d50d29343e6878d96a5e309140c652ef9c3a39cc3828e76909b1f4c4264f7f849a1f5c2be8f7f2105035e84890ae8197032c06b52ed8dc613ba5b2c40d081610e2528cb65075a0ee45284b6596ca0eac53e52eb81ba11d2526c737036e150429049d5949a0d5c4ea52e9826a1b0a973cc9116ad499e2ee9266a5cb184415e49ad92be26b296ec225045a02c478a50978f7a1eec31582df16b6029c11b499f8d96143c2a189328e27245c38946e180960a0236fc3cf0f5e1e9c2ae92dc86db1b7c370836c92c3152484b495f92be25841d9899ea5c740fc2d3495f875a0ee44af52e1922e42aa74ec2450476258274dce9b0e063a7276dce991dba1c1476d52df849a15f292dd25b10794b763328788a5b704fc25b52d98172262c1b2895091cb262c05c8359130d1d4e47287530e193cce7998f3892a74b644a9836506be266a96cc9ab12b60d5c4ce52d793320ee44ae516782f2459a96ac42700bd4b4e7c4821d069d272e4e78359139503662a380d885db097c1764b7b856a0aac1a74b5b81564b3a1f8c7d107e1296652c8b5b07662dea968c5dd08592dde07b848c96b34b0458d4a158f9e1f445bb4a07940e0d6450a4b4f96b22d3a967c62b05bd4b3600f8332a477087491d42898036004c1448f1700bd2d765bf8a5b07662d72965cfb10b491e4694b87909bb717446ed52c985fe0472963c0dd02394b1618083a105bd4b0e2d9922aa583291c1d58b0ca57f19943c252b98f7a1ebc3dd87a725714af61d283d48143028404f8236a577004c00a8102a57340a414a52b786660d4295ac135029d054600f8150a5030d7c94052a7843a4a9a956c3650a264ab22c2c01b01fa16128c4d1890e294a063e2823b0a26051436592809e7700ec79d5057828a415a959c40d081610da450c8a110f94ac612584970af9246611f83b91232245c94f46878b42168c343418f8476063c1f852af8a9614ba956c145048a0ee42a48919031f21e443e8343105a063a940c15d0dca4a02955c21d09f93e767ce8275006a0472954ca3307562af20b8c34d069605c414852a7845a047a952c21b1e251d8e2a48762a547057420051b7848e46da92fc6210ccd063e92f818e923b24743b052a18ace417439b8929918e24a2273c6c509cd337e3408cdea53f1f1436587109f1b02347c6529d850a017a94dc03902a14a661c087a70f6a4a4a94bc411081a13e294ac4110d82169a58ec36f163a237614188dca527184c39744018a22091c0a28401153506e639e81b90a4149d693a89e48f233c6427f47178d6a1b62389c7170f221c4a948c25b0b114a3e0e084b6a51b1b2c3b0528b8aa214c2944c5c108814a1e045811ca4db13fc93684f8946f029c16d4927828a28da3b1c761124e077206cc0d90ec54a1655f836513c949fe303927ea507181c34f4821a1ea20820f0c14503c14a068c48710a4ff195c34f527d82ea0d4293dc16309e549e60a28a46a4ef1e9c3da8726a4eb051451952738f92150c2bc52718a961602937c4a509e52d661b2835716b149b60b784b6867f057419f526b8a6214ac0e2901ca4d31b8c27a434190c60d0206bc0d71e2d499e2118686906320c40c752658396070c25b4f4583223d14388526382ea0d3a930c9110e1946ee2e991ba9e67087427f41e3836e2c3c79941e183c208140f1525f8416077292ec4a309cd496e0d987f49f473a3c7d18314a47314cc2af4b27964e265424b8b3e9f8f3f1c91c5259811e3fd292bc0b912a20d7c4c3525581722c041af89fca47348e408f4f87848a3e1a929cf8506a1494615a8da2a49f15443c1524d83960e92925c05d05214926023922aa47b03e491e4b6f96de125c5bb5247a48e2cfc28a89fca48f2ecc2888a2ca48b1b948db52438ff601aa8f5c01323d548b601c922ca48320f44498f4aa47f0e6416e523d81460c5291dc22d023148e607b8686a46f09747c45235805a48ce2e880d2a4632b34917c6cb017148b60f9814f01cf007c07340c785060d3a061c0c70006030a915c02924552b9624b8ae4a45701ac7d4cfa9122546f68de8414a45317442f85147807e09c2069c5af01a543fe17491469e83400c87f45a58b4a3d028fcc6f523f147060168414a36f1f148e05159804a46da846c5ab22b1081e28482068bab1754846453b848214ea512d04d144945a62e89168800f16cc0034f5f8b563d7a77cc0fd1df1417629f905c9ddf14fc7774d178ac6345a7c1c3e31f05489e3f48f889f6305c47d851ad853a46b288ac6f52229436e11f90da9f8715447e1522584b63e4a31ec5530c7921661338858a2e300d48b84f118ada3c4290fc21b044e047a6ecc5cf0ba2376290ec3d307b606fc1d252158b5e244a903c5c91fc147fe01f81f702ad47e62d28f19004210ac27f51ed9e6a055a82ac53720a9473e22980fb0919361637e8d84a387)) (q (ReplayFast.packedGroup 6 0x22b67d685670aca2dcc8388a6b077222b4414887721b522b62b28567202e2884108820912c1145e208841d804631dc2b48565083a108c591441d9f5a15a42b2841d043a087c12d825509fe4cbc3da849116d62e4450e8a63028a144c28b441d8fee3ce43d287a70fba13fc9a3841c88234e0c63b85630aca15a45c6938b10de2be42b38b9d1b0a2d5420891cf115a08b409c8f1902e6124425b8419257210e47788033156209f46e848ad90e23f4c3da86f5091622ae22885a6915308b428048a7891612343d78996914714ac29687af166522160e58ec28e97158c2b48b248c8333145c5441d8ad2159420e45ef8e8e1d2c2d345d78cf23cc228bc3650f3e082410a87932311127e2b28563166d127607b849088930d7c6c18b5482a300540a844478bae1bd42d3441d97221b2c5c940a585c24db2011cc770892008c34985690ac60294223849d093e17bc20e8517112117be64e845d196d127634985690ac6127445187f1083a134465d449f8b5a33d45eb8cbe814b31dc2248023014a19042f7849f098a13446734641995212fc65245ef814a112434984470bde117466645ef88921a4c2238c77097e11746644517914e127224fccf5097e33aa052cc770892008c34985ad0ad2158c0528703093a22a445288ab118623dc47885ef0bee163c14b86430c820b843ab8fd50e06159c2b1851702f213642688cad17f6480c64740a5814a31dc224802319521a4c2238ccd2722117467a40a598ee11240118ca9081a1a4c2b485670ac6010409a84311792111c24e9385199a22b44528be708ba204447b890d021e33d461887550c6202bc322802105c210ac21382db1faa26bc7c68b8480471a4c2d6937f088e135445188a50fe2221420e84e11f72244c2648023005a2f9c666840f014a32ec6048bc919ce04d40298020889331842248c7709aa311a224c49f18e211b422f8be7199a112444b888f114a2f345e48431270d2f362b485632719127e638846d08d2117c63b85690ac613445f58cd10892225c44788a5083a127c65f810f08622f329c8c4d109be30229c7c6250b4d4e36087849ea71715a42b285670ac62e742118b8c888f15a42b18447093a229444b53898fc21a6a9c3c41d19754e162b4856308c2127466688a3111a111a5ebc5cf083a1c0c3f88bd6a707105c623938318ed4dfe2b4856326fd4e0e26a8c60889315a42b28448a703029401044478ad2159430d8446883b15a42b3841c88930264224537f8d2612729bec13500414b8e205841725c54dee3f38580a6f3229c47753778d5e0c829bac70b0bed4c6e2ae931aa6e71f7c1fd53718dea35ea226c61b08994dbe012806aa31f17440238883231e20e47d5536d8086172413c536b82b245c42de910b056e06a25bbc42f16ed2a9e3f18aa68af71f4c2bd536990ca165c87a5367893612645925365a2ea3cc29b1c6cf0da2337a7bdc3e90de61f02302c25b0b0517e630285f90b4d3bde77b829490e31be427f486d87363dea35ec1b510e221b235cc6bd0d721f029b0c6f50f821af4280535f8e46407a9aec2ef26b70adc0ac53598d661ac43e052e184921f4497083f4a6af171c36d53558e8a0e929a9c7370a7a1d729a8c3b707e532262b7856d0ae22c842528b22990f32246438236a69f1bbc37685a690470d844114ea585e620da089c24902253a7e1d38fca9d2b3a7c75284c91d294d361bc90f8a6971bc49a4c4231fa64d1e11684909237183c8df41139236044a9a2c679215b1f9c351482380ce42b44118fc4a687057c37187d107ea21e41a188bb122233dc86484cd0e2149a60af850d24d14d063f29236a67f208c97a533d8bfe182c7c8533b8fb21e0a99cc42310dd4cde3ce8696a66b191485080c2a6671e040fd53318d9e32ba997c6f109fd19561dc865480e312bc299406f80e20004037532d8fc61602995ce771cf6133c72353298c4a116a993c5e10f81434e3f590d2a64b0ad47ee53239fce07ea990c14d02960fac8378237037a1fe294ec07925394c7e1ba8f02a5ff09241f9471384921c4a8c1c5bf2306199a97ec6b509614bee97d92ff25f92d5e5ab8e411cf613846cd51278b2e167c3334abd957a449c566531d9c8239ac2658d9aa6370f3c332878a83c708f41dd80bd03c54c663118666a62f1ebc3d1869c8bfb1ebc3d185fd0d394c562fd86071f21494e0ba8d851b0e44c4929531381ca0802988cefb1c594c3e3d787a30d414c3630285f91f2118260b4838c8bfb17f43048f90a617310c635530984b61fde3f18f38894f1024225889d0fee00442538834a4c7074c0eb8d9094ff10349844a59875a29fa528ca5114b12dfe3e987c916fd29d62a2853714e947062d991c0872b09341ca42078a6e081a74ec2431d3928563e68a14867f0d7c19f50bb8fc642ea925c6fd24c544c62f2924aa22b05bc88a5053878e414a039c07322614c262ee85a6a60f1f3c2bc4c2998521052982d2ef0e0e1c2c73f5303806a45ba5bbc45d16ed4bee97e84d509ae368281dc4231b09343e97d8d0f207545be2e1827496af2d5c6d084db1b252d5e26f84dd1c8d2a96552835506c62d5a2efc5df051d3ed63e98fb50d2942466948e21053a36ea0c7c145031d365e0af84f09a9335248574aa596f20d745a64a9f954a2a7c1ac8ab69a9342446cb4d45813a45ba6a1c46b0f05) (ReplayFast.packedGroup 6 0x8bc0d244e98af213a4458c8b111a928761c6834e94371fa41fd49ff8e8a3f324e8c3cb26e5272e8938f709267165c2d086da88171f9420548f786e61bcc397482b8a42147c39d844a8fef1b2c54c479f825a4dda3ccc6010c1a169a3c9c473265211ea3b1c5b30b5e16d4776475f9b0e3c322c1cd852262492a2b4c08f0351159e3f086a08ac73cd401991ed02aa07a47a7454f848a09244ac454da4c6354c0ea8d5c8643174419c829b0be623ac41c8123050200341904517807e3e9a27bc43518d50c9619289128957151c1208932893f14fc4ff42a58de213e210ac8c71171084682586a28413090441540238ac6008c10a82090a9615342e285830b02086c3f191551445082601182150b8a158c15287990ad2159410882090f26159c5c184ab1f5a2dac36285570ab22e4c53184f7093e3ce43fb8a1d0f4a1b4c35a8fea842b158c7d682a500461b143cc85690aca084410487930ace08545c18b6b095614d428b8b9309ee1fdc5c8855914c60ee424f876307e228740a1835302d640e228bc5570ac513de12d8a1d04aa127c53144ab8ad20a942b285631f5a2dac01186c50f3208243c9860521ce160450e8a630fc61f9c3ee8b91171e2e4c1b283b909ee0fd210ac56300462b2c2ce85bf0b72085428b821b043a096c2a7858114461e943d185310ebe12ac27f847b088210ac47b454f8a96158a28bc5170ac508562b182150a2f152c2c1421580462b2c2dc82a50ad2158c2a7844100c23eb452b856714c21b143cf8209042a1e4c10d825b13a2286c6c38517139629a42898f449437159c2b1854f054a15a453084ab0a96008c56585b90ac610dc22080530b7e16742c087a30a6223dc23d475f8ac615347d682a500461b143cc8569042208243c9856716d22e2c24f8a1a89ef13dc3af4acb8ac6153c2a68fad054a008c3cc8569042208243c9856715962c3c5b48b2514c1153e2a790e6964b2e2c362849f14364c2436b4b0f80461ac435a86b30ac613f411292ae9597158c565854d8fba15342c04acb8046158c3698aab8fc649c2511c52f0f461602510c04102ad265e01981568ac7158c2b482a5164907260e4899691ef00c49c048818792444a32ac16b0c7b093c0d24449961e1d82152c2a50e9628842248881054a1e9c3d180230d8a1e6410882090f26159c2b186551676113c31e87731e622b2c53686d31752087c11691810fca1c840d38b75093e288a32aca2108920a940118799042208243c985670ac617142df87a30d8a2cec227863d0a6a1dcc23a8a6d175202cc47b8ba50fd219545ba4a21998a112615284490fba2d1437f888100461b4c01185b90b8a0a9422487eb16662d142b285670e962dcc5108363155611025aacd8325b6361a454c25d07f111261528b45166615942b18567173a0d4c3d387a5084629244548a2725b61122599c5650ac62cdc5a28567054a1f9c2b28b33173e1fac5b984f700462d542df8c7096ab0a943ee8b450dfe2204369802289ef008c362879f04121e4c34984f6968b0a9459985650ace158c5ce87e317412cce3a582a491032ccc5a28b5487e31d8444083f096ab159c2b28b2c968b0a9401186b50f4e1e9421188a89667008c35a82a50f4e1e8c2278aca95f322041f94acb8916107479848a991521242535c44f0846229a4d7c425114d102e1b98c96854b0a944d7840a944315942b38b7306ca28824d7c5650ace3314596491786b2246247bc535089e154c23a8a6d016623dc1d383b316c222b60e58885096a22b247bcb0f1fdd230e0e588ad8e9e0e82455c37f04b20ff2205c2a50815228e3a7863c893f0ee4208431d8de23f4a152c31d093e0a94387c21f1e7113de1fa8489922e1c3a18ec489089e0c72244c2a5045a1ed424484fe882315245658960854b008c20882a509ee1ad4320c423115913de3da842324d9103e20788aa8953103c2df938e88233c2c3d78411044a113c27b848c88231ed47e940238822008c9388641004610449c187a50f464a5c451858304360874298852f207e12a447b48a38822152c011474b8f4e1e949a44641804610442b485670c821d2c3f18cc517111d2e011927108211906011841118ee15a42b3874b0d9619042c08f390a9a087c7858b8a8c8331dc3658023082215a42b387dd0c811d2e01184110f4e49c2205c5670ac62cba011c5670ac61d2c0118423165d008e3a58c770822008c46185670ac6122c24687b5045a3f4c5974023804631dc20588a3086a26ba205cc77270610443a5844f14d6008c57c8b33085e122c24680fb01fe1d2c20584112706337c257841900412cce67c84d9181d2be6227840b008204d457c88a7084e00842f78b4495f304d4020855302ad2ac62118a490f6a122a451cc7708221d2c22780230ace158c451846b15622ccc25f8cef15f22f12599c74b0046159c2b18cf917922be62178b77021e22b44da4ab197c612fc5f34a6b8e9610442128681089e122a4d7ccf9097e33ba4cbc1c5004123de22a85a69187230c26a84d1097e32b42928ca4918732a426484db19ce149467a441d844e121c29944118ad215942b38563082210745ce8b8d271622b627d84f9045a1ed4248441d8aca159c6e4841d115a2e8a28bc7f70de24aaa208c5650ace104428b88c31b922e8a461c4110ace159428b88ad98ee22b43f186cb1741))) (q (q (ReplayFast.packedGroup 6 0x47f637b92ca8b4b1bdc2d251f181fe4b527d1c6c91f4546de71784c31c4d213e90f90dc8d2b19bc3e98fc9109e1a528d7c0dd250d464e1be8ea8a247094c89151899c0a0e446f551818a1e49ca8b5d35507a13ef61b185ed1f79456e1d692fea29b0854497513b885e11c27fec60f1ff91d9e39c855a82271f4408947658ece1e3c3b2511f8482151c98351198bb60acc816511393fa18fc5004bc18b1e2f02873cd9914ae366a871c6ef0bcd17e600c87490e9a17e2764c4d1099e12ec76450698a7e15242a28bae8a9b1534834508f87662c7a838c241047e08f44d35059803208b407d80ff035629a40d3503f8306061c6984fbd8faa3ef267bc245267e33da646c7d719193e363758f8ca07b184c15e50398f5e1e1a807c7e32525139e0a184e68af31f242bc4fef84b20dc43ef83c107f93a660148e989fa71294279820b05413ea63728fa89f9b39ec73584c91c813f063d687869f6b0d8c97c4fa986be46da4cfc739049a267a494c6e3125224ba7d3c365048a4bd20c7c7d106ca063a7c6c4a524f51a5624d8694991b323496f4ec78fbe48da750c3b320b136d66db8db509823b1a6d9c4bb1b65311e62384d5097a3a82191c6af06453e1e12781f9044a069a7a2c4d51c793c861c085689e171f5434b4efd8de61caa778c23f036e07723b0c7370f961d82776c6f306953b0e41c86e096cb1cb405c4323825a0e441918f211ed916760df839c8033167400c827716ca0ae4959436987c20f741b44cc98fca3eea65fccc9197d3aa63f283fa9d333ea40364e978f5a1e8c39546e18ba61b826e8c7ad0f09085e1d882169037151c12087c90a06417440d857899df0efc6774db184963ed2426c24b109936ae3ef83c1254a408a69ec7fb00d933e60b584fa99eb19e424544938202124a677cefd20f133ae8f88f8502763cf2673c37307f5247639b905d0f8a1b2c462891c99a30de40644ccd849e4222664c3b9228532fe8a69142933f0eb44cf4623878634f2104c545041110362068429232601d2310c6210c461f0265dc5bf16e5259624d896496cf198c32985a693a749e44fe46bd96b21af44e94b5d8f461b0a573c7d90e5d2b96292855e94b3123c3af4a5396ba296452983b916cd29661d58a5892ff25fc5728ae6996f023c54a413f979a04fc6c34cad843e1e9c3c64ca98fc641c2652cb0113fa0d5c58d4c9d803e055264cc16f00e9325e39787d90db512de35a84b6991f1ed43d3872e98ef1b3c36885a698e30f2480648f78fca23da537cb31167e142c4fe42a7854e29bc6d584d51b6129be26b84d91d51274e53c89d314b629bc0af850b1f0d1af65a386bd16192abe2878503155d31863ef91ae988f3a4c25f8e9698631dfc9ab45e18bc21bc42164c0f856a44aa604d10f0e592fee216859f08b508463f0821097d722142af457d8c4e15f2165c5a305952f9e0178414895b1034214816f09592f8e1558274895b13f425685a6966700b44eec5af0ba246f24b8c7db0d4525be35a84a8927325c41ac896e913f0bc447148278f4a1ed43514683872245ac162457da4220b64053831a8a7744c478686c91b063a3a291cf851b051456733849d9cbe135471d42f981ea0c6a145c16b00eb1bc427e4073811627cc0468a8d00e602e41c683670a263872039c49d0516022c4f982f916360fac49c90bb0de62c64288807300e90d162ae847a80eb0be458d808b13e642ec58c85110fa6091c2be88d9120a01d428a83450bd221bc81e8b12868b022c4f990bb1632144403a8353068914561a98433068b2fb4396407585f22c6c85d8b19093a1bcc145808b13e6023403083eb127201d41a28073048e1f4c2be882711a6084c0af889f162a0c745898d850cda447a03ac2f9163642ec58c83eb12723a64039c495162615c4247886f00e601d42198cae893b09ec04589f3011a2a3403082f916362bf48168f0d06b605743418515017242ec58c87d30a46209c24a849d1625148e85d8b19011614444f94515811627cc0468a8d16361f3428989dc85f3064405c867b16662c64102808b13e614540468a8d06ce0e3470e4205971e04720d6c62705f233020c8c7e10c1e236a03fc35d15f901d69b186d11f6501ce07b8571163e24e4221844f08a62c5c39b853900e6235c4698343118a14747e090e30a4628f41058205160e09440d6908900c2129458a816b02de05d44f9807515fa06441ad8a8c80e72c7c2278b1708a603dc3e480730a76403c51e4073963e14e407b85710f9224e429d8579147a08e412381ad01b627cc03f807302ca42241e94bd782d21922190c6ad064127561d389d520112f3637e927c817702ec90a4bc99d0235ac1738df685970b2c7874bc5808e2f123afc75f1d1d2f1614c915a974b40642f94ba38526225402a878c9743171436d4b9f84b605a41ba913a973b1bcc9a64b938a0a1c525c8c37b21b12e3e01d914f217e4a0c13b4b8b836a0ecc0ef48ab8fca22aa5c4c5990b461b6a5c1c0e503fd2dde1f3822104520f9417e83d126660f4a5b9c6b50db52dae292913496d30ce46834b618ade44625a2c7e70cbe1a82599c0f519321f9c847846f0d4122061298880964b414c1d087490db52c3e6f18dff07223842516cb4f14592b2e2df91fc94d300cc9be4a618f9a21e443d8911120a4cdc38a4a5789a613446d04a238442) (ReplayFast.packedGroup 6 0x16f413b803b02b22e3428d8c670f6208c43d4856b044608ac2b681f91e2606941c68723257e157a63cc223046a16f413b80131fba2e343dd87a921c21e349ae8f130462088c0d2838d0e4631e45fb84e11891321e15b8fdc98f71adc9ab4ba598d62fe44b982310ad615bc1118bf7034a06148268ba498c70af47ee495989ae318a4abc95912ae14244ad4b4180262d0255bc56b0ade2abe8278aaf156d30be0098290984716e430990049823320411887b7069a31ec88c92170f3d30162de82ad1f5d2ef611887a904461edc6eb911b0c260ae41a781ab1f123fd25d5c5d908591fce11a8231044608ac3f9414f8066053a5c6c39318992ba62768f4a956b043c1924a2194422b12531c56b0ae22c9a510cac70a722b323f9cc871796060c60545678c06169a28dcae90ace298c55a84c709761fcc28d842f086a08c4111856d0ae2302c65e8a2102a6007c0d5872319ba407c23f85a308b6333a28dcae90fe62ad425d84c7171a159c8ea856b0ada31ac00491e319f62fa42308cdd0a361a4c53a8baa8fe72ad426187f2956b2ba48ea8ab5185e329a5c2d18f24292ad657491d51846159c60887a9180a33a40a987bb0ad61edc2b88cdb156a10d4045819f18d625c4397922119092ad657491d50ace298c6088b8d180a1714020815719d2336c2b9801d003e054c67882310ad615bc111856d0ae22f1c0d58c9319722ef45fd8b85085e10b463585a10d260a7436c83811569324e8ea8cdb0ada15c420d847f087e332c391845b0b46407a608cae923aa30425c6c56714c62ba48ea8b8d1926329c236845f17ca332c66d847f197210bc608800899272ba48ea8b8d185f133c6744b8d9846199457484c7221e2fda574cc230a6a1ec43d4856f0ada15c43c18b8d2652117c00f84b315d233cc2618cb495d313145744c238ace15ac2b69069184614dc29e8a7c984715b42b5906914ee150c5394b8d8ace308c5c68c9514c7324c29f8a62971b33642628c2e94c715ac2b6857114c615145c64c9588fe325426284bb19fd30be66591d7185d325664a84d1266630ba64accf31bbe331a649c56b0ada15c4532853714c5308e6118cdb23ae3394617c4df17ed308e2628ce48acf159c61146ab8b3209e22b3c5350456088c35581fb2402159a611cc230d562fda5d7c56f0ada049409484b319e52ea603d80208d571aac17091c495d3136c65349b78a7a2cda355c6ab0ace15ac4db83cf158d26de4db853d0d5615ac5a149b795d21aae2b3856d0a8614dc59e83cf1589159e99b85670a8614dc2b68b3c8acf4cdc2b38ba90a7a2ba22b3c5670a6a088c11581fd23ae336a2b3d3370a6a088c11581fd23ae07fc07290dd0d56159c64a89b715d315ac2b68b36936f15ac2b8853d172e2ba44e18499176a26dc665847f19722e142368ca7099e146a5c2c5350f761ea489d869a936f47dc2338c2f05ca33c22b3c22b0a6a437499b86ab0ad615bc2b685710ace2e342528b848acf4cdc115853521ba088c0ff80cf0d562ea42b5856d0a7a12ec26284c3137612645d58567175e11fc4db846d195526de29a87bb0f521a6c238842f1979159e29a87bb0ada15c4233845b0ace36044db4baf992632843ad846d19ad2ea62b5856f0ada2ea42528bae8d5714dc2b68571137e125c35549bf8a8626fa99bc535044608ac0fe81ff01ca1ec43d4910f0f0d322623f8c88a667475c67451c5a21616f4626451b999e146c6744bf9808e01245fc50f58a1e2a6a7e9c3790de62e7439785db21ea0a440d48f031ee930663ed8c18939b47144e683ad139d248e4928873124622ec7e953318c9a195c2d349e38ca2198494b49e193c2143c28889e293c327842898ab6a64f40140998f09173a0552990c2b71fa94c562e4910aa5674acc0b784fa8c1318241a8524f8e86493a986c6f10e554c161258110a5f33c540d252e78e8e12bc88452df8b721b6a96ec5b70ccd401e02d9006a5ab182c2ff85a683c715040f150d783961d3c86b84b5074118c6057863105b54b2e07f8020a0471dfc35a926520451aa624d824b0d514ace27c8d850dea0cc28c8d191083d4abe3da87a70e514aae1e78200a483010489c45f7a4821b822fac5db0b721c7c7a393590c5e169a2c5c5f70b1617d20c2c027030945362ee9326842345347c640198032084263bc01918ed2d9e00c8b6696c700645b142cb80320b2a534c01914d11e6600c87988bdf00642f744478032111a0e4c019039117f600c85fca25b006489652a580324cf294ec01926194a5e00c934ea5270064990466b803219aa945c01926c54a1e00c9314a507006497340cb8032032a93ec01925b90a2600c828899bf006466f45d58032175254bc019152d42a600c90a89e8300647a047f980321fe27bcc0191ef1400e00c90028e6700643995075803241d2825c01920953c3e00c8f0e9f6700647d94f6f80323dba7c8c0191f213c5e00c8f169e2b006478a4f1980323c62010c0190041169e00c85a69ffb1f847fe4a618bda29823c9c52f0f25036612080d8a2b71f2c8ad4f0b8cde3c2a65fc3ed197d2dde8a78b76a31f0a648c7527b81fa4a72673c7e519cd49e63a1928a8a9f09342a7526d84924bd2837c2ab26d101c60e2807098af1bb49984b7f8fae2dfa011c02318ad1f2600c906e81b31f2406c526386a64c124b0c23b12c1)) (q (ReplayFast.packedGroup 6 0x14825f0c5031a2e3ca49764b738b8a2dca5efc951028a25725eecffb22f12f6e78a8f5897b30d6405c4bd1844208cc08f4b4f8bde14aa516c7a50f6a1a82503cb4f140e28b25e5c7b90f561caa5e3c4050812392a5e1c0ad01521c925dfc67518f12ef63528330977318b422d4baf8bde14c25d2c3e70bf2129a5c3c1c7038600825bac72b0dda0cc255bc21f21612ad61f48169046d2ab61bc86f30fb22b9c39585ff0c16184c63b85550cfe3f4a531c06704860d847ab926c8677152419d49738d9615243b2495980b2015411b494b85e247a2496c0291569246e2d68f1e91db1ccc0f2823682df13f47f5816f02a922663a283c10f0d225e055823689571ce41d984aa9127094c0df83bf03f12246378872e82eb1bf40ba9253027e008485481c7046d223e58c83c1161521a654480b906b22a32004c009200d07c600481f08beb00242fa485d80124532310c0090c4120760048ccc8ac700242b14801801232423f9c00926c11f060048d048f77002494940a18012028235cc0090d711ede00493588f63002477b47a980123dea399c00923d91c960048f4e8e1300248e146a58012441234dc009211117360048f788b2b0024852458f80121cca12bc00904ad013e004804e86270024189457180123d522b7c009125915b600490288ad70024392455580123eca28dc0091e8d13de0048f768973002435244b380123cd2253c0090f8108de004823688930f3c0e0855511d90cee3e2928c856706d439c844884630d8c2878bce84474a5c39541198b1e112a004c009023212e2004c959001104666ea81188367014415990e08023144459740098a36319c0d9846903660464218851b18ce11ac22e8223001232f467d8be9199e11fc8d98897111a223c47a8011240a3082008c61b04620462004c011097e004411181b30a36319c22e8119086200243dd87a90ade15c46638d0919b213b423f843518d61a6c3498b868023088c0d9851b18ce117423581190862002419d8cc71a122fc466c8cf3080a11fc04c91d723ce46cc6098c7d086a2ebc44e802b04d231ac008804b12950cee19d91d709b22fda19dc2230366146c633845d08d604640308cf11996486c5f2847f0c3646cc384888d183e23d4118c2ab1faa0b8484684f6844700246728cdd0462088c66d4231801212fc6724223a3ae300c26c8cdc836732ac0d98009823247542538ca700122f6c2598ca1044610cc64f8c891945088e253822304623204635930b053632ac08c87a90f6e1cbc0478ab68463303c08c42238232303c2538cab094e00245ed84b31942475465381190f5215bc3db85710b2a02e43978433193e13b4590847f1945002605991d5094e329c08c82310ad615bc3db8cab0ada2ff400484330b72327c1118a25200a067c608834d10ba44644498ae91835088e2538cab23aa329c08c8433193e13b43918c8104461edc48d91db1945088e3d482230a36319c8f7872307fa0cec2b5856f0a222dd41b08613155915b62538c331955129e28d8c6723aa0464218846b08d2117421a8c6b2616478c4b982650ada002401587090b9a32f467d8ccf19ba012c30d85ab013211fc25347098232018490d8ccb19b633c434ecc2d08fe226444845cd8232146c633843523aa10c4235846908ba31ac8f1856d098200222b6c56f0ae22fa45f78bdf17c22f9461c8bdc8967146c2328c6686d3143c2828b2e845710e42ec8614840f166c30a41b3986606cc65a8c13097a475c67941b39866135425f8cd317f9046e28480b882330464118822303561ea41118119023631342de803f04ee3e243db8231180a0d3c3098ff50365046e11182310232068c08d87b10f5215ac2b7822b0f6e15b439580b9144a33fc60587f30d9627e44fd89f706d22804270820719d232ac4f891e726da0f141d0411b823606ce08c8c3e823706cc08d8c6b23aa04641188223035633a41b48bbd0fe50da62b7856d13f212944fb41b3823208c411181ab0366062419dc56b0ade27ec11ac50313ed06ce08c811b18d62ef48ea8bc709822ee208dc1190bd212e462684b30a36319c8ea87bb046a1ea4111869d03663214640846b08d22f64641811b0d36173464541b3844608c408c85e9189a068c25c84b30d3a146c63391d5046a060c0d98ca708d62f9408d913719b506ce621829d0bd212e40c18bf9004e01b4400881d0a36319c2b5856d025213040a481b3039a16ac2af877b19f506ce09484090306310c14e8bf9004e09944b9851b18ce1ea42b582230ada01b43fd8801100a20e43f7881d10d223cc8d689bd01de05241b485f306760d640e681b30e12157c79f877f07fa284a34ec5e909723134259851b18ce08d41118bbf08d611a48f1811b1786298c5e844b39886475425985af0bd20a745d28c0c89672f1c2608bca823312cc15b84b912b2312425982b718d6324c63987a90f761a7428d8c67046a088c235811918b2298e3498a6291c70bc450b88e2992b0bc47ed44b39fba12cc2204c938a3611a46334c798c9a1a825c6c5a10db112ce2de82770076005c0ac8fdd171a31e464991cd09661eec3d48c950d42168430a4c958a36319c2b5856d192a32e41e5855e99af0b0c88f4cb98a36319c118856b0f6e15b41c292b7078a157a64ac23104461edc1e48623256e0e12259c7230ade15b42598d0e9927) (q (ReplayFast.packedGroup 6 0x2a348dec365017146d63b690f4a3670eec1da8b1ea33b0b846d14073997e01ca8c7d1771b4647447ee92ea8023141c0085097891a122c437821f045a425a8bbc03520d63f74822516b8c5e18ac38d516794ce02e28aec35d13dd45365c4866692ff25fc9b38976a2771e5c2ad51378eb6075c99a511f9c4638643498e20a08b41140485105a176339287ac7ad0f461c9a86ed0a9023d1b0e3da87af0d86337a858ce3105d2358a639c47518e611ea66eccdd08f5081e2d08206a14b089c3c6509989863b9a847ce251b1e1384709508d9c26363c2658e1aa0ef4cac83b8e3f09b639c2844ce3909a238ca83bc4d509a2390252bca5721ce136473d5059844207e253cc59b0ccd299e93192ef1c421c0c71244a9895211ca4b4ca6712d2125c53c503199be12427d1cd5f0056364a335c6fb0cd53a4e00b90308bcb44c42f28fa284af3a4c0f38256a09f08740fc4059a2ba01625d2c7e117492ab61f48aaca09b05a495b49238a7a248a814c21f20b11eee12787ba9f8f09147e34a3b94764aa2165c599059519c63388c3c9e770bc479d4c7d8f9a31f2693c2411a4d22663ef8898a0371f3c87a4b77a3962dda3a3c16724f501c63a38070a0130e5c2cd82ef0b324b3416e5007811201f4010456d84f615b2206c40d265d104611d8410864b00a41924b25837e2c927e3c5052685144e1028fc6831f144c0c7491d8a7e24727fdc29f26e93f8637e92529fa7093c99149019202406c9814fb3944a39367268def1cbe395430f8dc29d27053c098825695c328d45704da780fe3872195c1c3065536966d38da509823a4a6d3c4bd09ae369a7ceca251c393bce35b8ef29ef727ec1b08a929ef33c5c1a64f778ff22ca21f8c7c507e13d768128532969b0bbc95e4a05940a2d327accb1913f60d5c57f432b86560e8a7abc13b046d19c660a82991775081633882048f7f46d48508f5c8ce3375433841c7803e071c3df4f558fc21ca25d3cb19174e2c2a7a7c37d07a90cae167832b07413d1e8478b069e7f3c6427e4be585e23f949ab4633a09618ca055c0ab05bd2e4e3718b928ce319c45f24f358de22b9a794d28501713c7e307869e96c32d842534e91959a3a4455f40d98766036277bc4650a5d3bce35a81409dd74a5c6574ecd8c0e169a6a7c60f1a9d3b0611f83f495af0ecc56b4eb98f6e407a575c363017128d651a83b915d52b661d58ad89d230ee45194e8d8f5e1e22666c7ad199905d61f481749d1345ac1ed4d0981960d3a561c27b051e15b660a856c82372b1c08d8ac297cb34245f24e4b9bca38b46de8e290c3e38aa6efc22501623c5a5deca3d076e292a0bbc01f015a05da1d7c3af147928ee1d483b514750e7e1d181c3177a0e7a6dcc46325ce4ca26a7c7e1104e1cba68fc331243905de02781768197032c91d46f99a3e02e2214c6f90851347e1b3836313e52a8e058912d038e0f5a54eca9d06b22a8a63fc3e7046d30be6f18e191b76385c30f8e14985b31dc3c24a778a6e29da02dc05b02d610b25afc27304e2165c6174a5f8b2e31fa52ac0ad0392116a30fc61f013a11fc8ce8c2c949f3c5401084b3034d21a65af8a55149e0ec452f407f90d202e41b1807e93ab2754779900894ab0ea41db8a5493af27344eb4b5f876a0eec1d78b5e9a2f309c1728c6e9a1302343089177011a18442204d059bce357c1738e4499ff16bc2d58e4497e7378c71182e71ab502860508bf299f71bec1a64cf3845a087c0d34cf18c220562674c0ab247d3396572847a99bb152c84c4cdb8df60d4266cc253244d18ce31985a6895b47e4256911498fb1f3c3e28bb4924f249c4f643a5874a1d2463e4cd38b7a442a667c7b50f4e1caa645c5bd1fc11d363a4874d0f3113de1f384a709ee322a27fc7b9045e13fa666c633088d331e3d68cc699971884333439b8c5e0e6a663c6330df51d3e3a7924c997b11d423d84550abd32e63f2889087370e6c16c4cb588a63cc2355c2d705b2005435545238a46361a655c01f0205329e8af843a922f1b9448b4ca3a4d612c2649c3eb062e1e3402a8c92994301541494c9f8fb21ea2649c56d052532467b992b298b331647754c8b8e92169a5b0cb610df2169a644c9fb190b0d7c57f4c3f931625441ab898696f3168c16e44298852179a5a6cb4d187e2de24dfc537137d320e12389549903440c1d28c7d8e9a169a63cd103074a1d3c2584c1f983e347c0c38d4e98e714948fa45958b2a4072572cae508e91bee37d86f70b4d0e661f582d307323c5411b4957a2ce255a635c5ef18cf0724298462d8c5a129a38dc71b0e42129a62cc4e109be3b322bec57d062d31363c083da989305043e44c438ede1ddc2534c3f86be284a61cc0a702051c1661c87051d821c1c75a47058e0a1c2c75c4b29849e07e2477cb2911dd30e67488e8d0e063a22190c7050b5a0c822e6c5d10b9930ce3ed92870f0930866058666983f06240c18db898371f643c24c13a29e0472608c7ad0f461ca202cc0a300b22a822e6c02f17f115c63f4907680b3028c2b881eb00b217320bbc177046d30360998bbc86570cac2d34c0ba52e1552601c7710f6d2ff63db85a697f316bc8de4bf78342066411b411f84ba047a5f8d1bf0e5a16fc94b4befa25a08da5f4c13300412f9693f8f9c89e31d543ad8e3889df235c46988bb118a13bc27887950416) (ReplayFast.packedGroup 6 0x262a5a2cb4923e927067a98414937308b46ef49b581722c641b289fa921f10545e08bf89033243c38641518882054430883678cbe21c20a8d2e50d3e183c7ee836710e220640a883671ffe1624948821d145a247c2c1834e82a3181c1b387e710e22d145169291177e3d0c82d904b087226d40a88cdd00724a6c256801d175526d61b38871168a38748258da50d6a423a47ccc471d29221e35c84b08dfb26e44da850513810d9e1b38645a0da06a21b3c60f06ce387437c87e9145a3e0432291311fba10e2322c6f925a60d7a1b3c64506ce02e2322cfdd0c0e3ebc344887105c2388c70985b317ba105444388f90c8a1d4436b86fc98e700ec8354a19803e2a5a506cc732265275e227855e9373143c28189b886d30da405c45618172143c2b049cd939a275c50c83ab1419330e01f916e93d73fdc66189ea9d2711a49bd4e8588d6110270dc0410e6536de02d843c9b6b117c21c4aa19542007c77a4db3885e11d26d4c221045e06aa6d3caaf1b4d361e10f90849acf016c21c4939927225d2161c2c31a4d27ae70e903f1b31279e4f489e713d5357e24880ff21c135667fc8e189a2b1c242d34d018df60d3a5d1c5db1745339637d834a998f391471382e91abd330e0c481871a252f76014802f1a291bf626a84d71b5118be96a862b0c5e146a324cd850c91160e898843883c718fc3e381e284eb00fc13a44f788c2122a1b3c6f90fd2181c2fd89e106ce28942c186fd1b0e360c33d84f71f0921c65ee80b91f1e21c2640c5d1017531fe5d0844098e731cc4f9835513dd31ce1b0835b15f9182e3058bb4985325648704bdd9f1e056439646499e1a19249974bb58e3e1c642aa87b725bd21c60ac8a6689f71acc3b592de851f361c78684f909f6178c32441738b060a34898828f02e621c209bc13706652ece66f848a942b4bd41fa8a15176529de834854314ed2e6e58583ad16852e5e6db8db509a636ca53cc5a314f117de27685f693673adc75a86931d5d18b631689b3138612645cb49b3892a126c4d94b279db237f476b83231d092a260db851e9187230c2af440f884a103a52cc225209d27662478e8e938f11ac2c345a98f4e1602039c0730b5200c48354901839214ca405c72d0de20a945738b728f27070c64047298bde14ba393ca59226116a67ee85a88e3b470c73946bd8f6a331a1afc0b906ce02e4544835f13b117fe4c68e188b5316a403980dd0bfd18b64e38bb5092e2e6a2ffc073006241122d4cfdb00e504de09b8f56885310a47c8456b8fc61f7436b45278f721eac3944513951646fc549436786ce4572285c5bf0c421da433342ed93262544285898e84bb299c5b24257a3ea0c0211cc4b302a9064e78386b7027604dc63f832e810716fc8a640739fba020c039918f1ac238ec0169177020a3d4411c88a9032637ac8e88e650b660b9c614423980e6303c28a42078e4604fa08fc7d90e51020e0418353006a144c37c408380e638ec8c78e1910ca303c2cd8e6709c2136c2648d951cc2467c72e40739fba01ca03ac77d26e501ce03a8073047245da039c07507ca01cc4808257243e4d04454923704ba047c3d1804f01e2020c10385a914d2480c3c94083a3a2095c03a811f00e648dc3d28f5111523b1c953921f1f5a020c21b9131069e368c43290a918e20ef42cb859b19ca0cbc4a6816f0281095e12b8074827f081c80f4075a2ee020c039851322ee04fc07b92a7217a0bb403980748a4b00d4289413fa2ee01cc041813f0a2741ac43285c70e5904fe8bb80730df238747098d5b005a47447118fb9111620448ce8e131ab600b408291791bc631cc25e8e1a80ef387470984d71b1d01d637c8f9c80e701cc8bb8f51027e1f9412e8f13023e0f940788077231e24047ee8074832718c41de917480eb4a9c90f8d0100ea1c7430585ff0326144c22d85ef0ad501d621b85e10e4e064c22d82f9101611ec293852500e90be634387b6832718a4316414f8792448a09fc38900e60f94480813f086610d4103814f243e4a9c03b80831ea2097408f90dd0366340407885a914d204cc1a887a50f5a3c4c0c98792829f2404039820705f2053c2d4d01f25f50be6039825792023eb44c6423981ee047a0bac96d152a126c549414f9d260f94019814f0122094c026825709221e9c83c413f827e463c0ba8073090e047c8bb417580e604fc7d6838900a610c459380831ea2097489881752352165c432413f9fba10da039cdd500e5024e5dc90b90f5101ce1c68073217645da039cfdd071a0e0c37983e906a6463c480806122ee487c95380831b4647444328c0f08f6165c2cd90f5195e1c9c29a87c30126050c8cf8d87129a34048658239017e0d445a6906f0602431415f86bd00e63bea049c38d07061bcc6078caf24ee21942cd85a90b2e474423d8da305c245dc9538083020a10dc029918f1f420d4417c9101198604fc0108333012602bc1c78bdc827f04fc2af844f1299330e7d1802f005a354a5eeccc3082a357c7228de70c3a2f72661c88b110e204447c80c11ace35a46ac86931985440612890cb02ea46a27d0c38d07061bcc6078caf24ee368c8e892a7243e014c8378fa1152e440488281408a4f10dc5fd894d0a4e21728e1c6931ce946fe54c80d9145d2c9e480898d964e4d9c4c6849513252a3e5498a8f092a2a5237cc6f913b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc53940d981b228a47ea80d900e63b2a514c0d91fba0364039866304550366514815301b2137a514d0eb01b2453c5148201007e0f941298238945303648a78201239219943f68a290ca600fc78285c302aa44e40998f5719f628947fa8e1c84733bfc11c82008acf16dc2b34b7b8d0a16d65038cb481b303642da4969856e0ad422045b588d2170c1fcd10b25f503662e1846f08d2118c29a863505c2199432984db05e609ac2da8fad18e20fec1fc8969140a1e943d1821b043a087c1d180b116f602e44c68e9b0c0637545b38439095a106c51280d896f732b45bd8d01855a11022dac26b05e611a426d865305c2170c23784630172299c6ea82ad0b6a3fd4656c9b91a0129d63d38f46940f109c7e94a0587f632b41fc41d79c5a35840eb8e6092d30fec1fc87a721f5259e7d0925e92c725a44b3849b12d2258c4b3496594ea151429b896492a728144a9849b140d40560a98b56994f44b40ff4a3b8c4a4b7251bcca7057916d67098d5b1bc634a471285b51c310cc65a48a37091904ee198832f027640521d7ca3b160e0ebc55f4311862228da108cb0b166e2cbc1088afe8103484c0408169103905c62d086f702e13b868c48e2c95df2bbc05c4ba9810e2ea2762c7a51d893b6e05c8e9b9db63a6c383870b1dc108ae1158440a0df0cc4195832e9b6f36dc0d5499b86c60d744cd504f807e1cca577caef06ca27b24d6ca3d06ca27224d0cb1b06ca27f24b5ca010a0e2cd24afc9ad12be26841d5896a9ee31094340848a9ea306f40584d219be224ac72b4c2b8a9a144c6154a57853a35fa02fc4db08d2017c26fca5721ce39dc26f8e709857365473384df1cc12c2624791311a412a5e66f8f3080ab122c2468055257128a633284db08d211b402f82fd056a4c4c52b906e8b5316a4245450d8a1a1b8c0af8c2b09e910ae5848a2916290bde5838b1715fa084458a42bb9cc234cc0878d6480bf476426d842b08d22a5c302819707020674329846d08be0ac415d85c1085e111c7b8805f05ee0da4726405f9ea23bfc02f4f718856136c2e08a970ca6010421784470c062d9c23486050702199423682bb02ae3dc417b910307a93dc61b4906e952f194c26d842b0b820ac4020904f0c260e1a215c2fd09b611b4020846908563dc454b506f9ec62f047184f71826605540ab819d06ea3a9c196442b8082490409a819f033a055c21f81ff1ea2070421591d2952f194c33284db08da117c02084690b820b845e982f3152e0e043028cbf06d2395254bc04102a605542ce813103fe09548278387193239547b89088937f0a1454b49bb937e26ea82dc6f502dd17de2fb8e5c9cdf2a5c14a4e5b9c1e39bc6fb83231cb539566f78e311caa38241918e68a07f40fc1c2504f8df62db27e9cfa309213d160e48ec6996b00847d18cb489b7136c7a2808f23a126a67218d9d09c239fa4d1c9a313513d1626d8f37856a01ca66bc4bf1e8931f62b181f8811b0234045807298533c3c8818574888f111c6bd4adda2ea425a4d1c9a3134d136e22084db0e460e4c97d44db8882136c15b844093c3004c83549c39e6e0c4c61448bd95ba0082426c951130e25749408998890327842404513948a257424d8a468903213424085128aeb1f2418a40d98172036466b8c7d138622f445b890511a615d48928af0938749a437489ee9377270c29e89ba81b32cd45848b2f01b229027a8cf511fa50c6618c831499573dd43998cab02ad06be0d79214a02709542ac80ab83fe404c05549d993b210ea5cbcb97263a39a42618e3e864b002c1925045819a037c12787f925f102fe01c929b017e04c41ce503f8df61822690c48d091603fc6905039807e45b47e04d2ba34a3b22640ce351a56389c6408dbc98930c54113822d18913fde113821f03f13f3625d8e3c9f830c5c78783150f6a1ebc3e4813325d13d1e3e4878c997f05bc3dc8a7c96db32740aa8f1702660d424d1c4950936268a398ccbf1e8e450a146c28d112a1cc22ecc49916d916d62da85d89f4703ec9654fa18f4e40e27c2c7a51f81258e24a89628c1318241c24f719416140c58a8b09075a2cd27abcec509f93d4e0cb8236846b144411a41ef83de07a411b4c9d802a32725e6cbcd1e5e42d2765c4db088136b63848f708d7f36b404086bf210d3b2678b83508bb3025c49644298f5e10a226dcf710bb210e2176cfcd1d923b2c26d82ec9d973b2484c8eca973714dc90c4a7d82d613f4508c7a51ea5283e4f88a01075a27ca505cb9b1631280e5018a0b142208445074a7394fa14f45394f538f5a1ed45b04f5183fe06f43fc4f2f9e5e4b6a66bcb3f148e25045a38b0d127e335a797d1c71f0921360ba8a95152625b4543866f10993b6696d91a11f09299679786e092cf25a44b3849914c93b163d687b50f722d82176c4c51d89004653782ed0022126c4fd4ed78ff2409a4e0c0b913ea0d9458946439382190a763c5ef0a651fde3fb80b89d2b006c9084aa9857a21c254eca9d1551377e05c8b1906b22bfa6d2c7cf0e191fce0b587f299bb3e443c24c47801208dc0538020974b3574716810f1a552b7678a805e912f029c44b40e7802e039a4ebc47b13ae11d2070c0e1019e3c52350d04b0d4127a61db8b948fc327a456e835715a91f063f08ba50f812fe671c8e370eaa38ca5eecd5b1bc60b8c7084bc1a5ae) (ReplayFast.packedGroup 6 0x1b14396436186c20fd2387c4230e961c3c248420f8dc61cdc25290c9117222ec46388e7041e0a8263cc4230f4e1ed47994c2b964e21c25bcc08b1be62de25f2c08b00e604825cdcb9b08812de6039811c865b0cb4197801f16f10d2e1a586b70b4d2f6630e82c481af035c7854bbd9fea30f25dcc7a71d1904e680e90250272069a5b3c2ad0572054202cc30d00b1207678a82dd05b61f2440e41038aba0802026c04d02052b7e5b38ddb1da92b6e56d849515bd2ec62ae878a96bb1e945ae4b81976227ec1228b1894bb036c04581528ecf11b46a1454f8a9e2e041dd8a5c8bbb1ddc3b78766890b17742424bb1848e09344f94a45948a05144fd4b8d823a03749b6896896ff3bec4e98d9093cf022c10289e689e31d642788e8096df39e43ab8e7a95c70e843d690f523c92b5e56b8ae296cf173c2e98ddc805700940158d12969b2d341ed42818ba20a025b0d24f17721e0a5adc1e71ea52d3e68592df0e3e0be253bc7a70f5e1e12045d1af26d6022c53b4b0fa5f611ac26f4a81844e2d6c9b24a7788824b1c9b64a5f826a451252bcc970e5928de96f876b0a3528d68fa90d722e928a6359832a9427367452b8d12940f3a2c7418dcd1d7e0c8475d4a05875e2b1c5199063157d280e2cb8b8c939f2c6c81b8b3e8a033b1428049bb95822b1c24a8ac88ec71d8c4dd8ed10b623b3a4ddc5ab0b5a3b4a339c7ab0ce5269e5ec8b00929f06a48368faf0b2e36da331c94f1d21142e3d687a30a15153e51a83b7076a2a02121c54f0cc6090c4d349ad9a3639122c1c1b30b05268e01d827693070a7473f46638a9e198c50942fd9c760bf472f49819b0a32424bec613088125ee1418b4892f3043c37e440d92d210324a7d1b317791d9e3288b608ebf108c5d945d993462dbc24d85d88d532c143748b348cc7092c641455b876e156a301c98b179e264a2a6c19f00e5136e4bc897d12f6260c4cf8980881b017c86f43a3802600745034319929e273a17ec4d71b29017e17e805e81d3197c26d405f8cca017c301831901d2023c1d186d72532361c179878c8747023c0d486d70c2640f47f88fdf05e60e8c8f98de10283457c21f40e980be05045b9865f08be0c642a6860301d216fc17982ff0d9211a45c4919712663dbc35b8b4f201e29da0a0c3190a9a184c30180e900be16fc179826b0d92194c8cb814102a605540978c79081a198c64783168cc7184c15589d88283017c301831901d21534179826b232e1adc4998cbb0d92184c7528c4905560a146478bb1193239ba074c3190c06197c02f85bf028232ec074845f08da01042348b890dae465c49991df02a605549968b4f0c261acc77f832b191e3cc453b454d8dae017a074c05f028232ec18c86030cbe16fc17082f305fe00fc5c486d7232e24cc7b791df193a055475486131fca403c8fe801d025e0a54206903d00c21cbc074864f1416153424040e982a6073429a84631e022534074847d0cb232943318e351c4e37946ae85af22fd198e50586a9187d196670b8de3161e24aa327d1b71c651536652854d093630fa2a6cdc11c0a3b8419c8afa8903387c70e85731c31050602f860302822dcc22f85bf05e60bfc23486d7232e24cc9968ea91fca2d3c2a6414180be465c35b83190dae184c30182f305fe09ac0a08eed055611020a0d1971fca1b5c30986b71d5232ec2408a591fee08042318a371ea201f40a044818e620d7e7138d91099638ba195c01f06560b7a18cc60300be16fc179912b05fe09dc7d7801303520d7c1f58b89232e3dbc35b848114b23fdc1a6831889030bcc02f91971fca1adc65d8603225616fc7d78fdd03520d7c50286d70d921cc47088a0d1dda1d7c21c435f80be16fc13b80131fba3ebc89586030cbe18d4499829116ce1ad435b817106be2834846435f9d5231c47e88d0b06be4244240460380be197c26d86d70c060ddc1be838108d24cb422f85bf12662dcc5a7841917123dbc8cb846d08261b1431a82f31fca15340a1816f0ecd1536989854d0e6229cc71946038cbe2f922b3c7c50eb914b61a58ff4895f297c8aa8ec680bf199432f805e845726b405c405f80be3f74327866300be08ac331886480bf193c331865314522e44047805f04d60bcc17f84af08be11a430281a91b0e3f7c50180b11eea055c5f48135073a32fc2968731174a1bf44dd8eb2895f0bfc179826b0c9e28a45c8805f011e198c32981a91b0e3f7c6d484410ace180c83b846324fa41cc0f7855f16fe12bc0ab464f8cbe19643278be59fba136a32cc64f06fa197c02f464f8cb2193c5f2932d25f611b41008c2a97cb2c9c8ec465988d24bec396861320d9193e32c864f0c1e4a5c7aa4b9b975610e253bc9b7131a29da5bfc4631d8e157a501c24f029a3c14653807b03551d9e4db8767046a280a536c50f0a0a29b2593c6130e5926de5cd89b716850506803912d0281280e5bf84e9048e153c5014767932627ec1218b4316322c2c505876689272f948f440558926015242ac4b5164d0d961b28fc681ff03fc42a4db9877e44426bbc7cb26a131861e08c608c57023496343118c560c42551c01b15451d4e3e28752999b17bc7ae44ad8b3612b2656c405232130b63da8ccc97cb0bec5f248ed807223b2552c7d918592a7e5528a9e98f3007c6dc4b27827a31e253bceb11aee37f41718b2694e7)) (q (ReplayFast.packedGroup 6 0x44745dc85548283023c3098141207908e614582388007000c3d582211e7106ae63a84c918b5000e16281ab14be07d400187b30f5608a4232846f0f0a48e20d5c2c519aa06ac670800318ca1eac3d9878707ce31d461d8c2718821d648a542c58356338417d880083571f0c43682c50356000c2308c7508261ecc3de82330f561d9c235916318aa3cc463287550c591f0e62f87c3045e1eac11087b91e72236c27e836891b704d477a80e526d914c62988fe28f87000c3d587b91e4d0b163d58221138d06ae3de87ab0f861a8a001cdd700060adc6ea822f044206ac30983e907ca2ef2001c003181e375c0478c3d0f560fa43dc83e50e5e3fd2001cc1504f6443c6eb82bd052e0bfc4a583e91e1209941f2803918d230ec6138c6f000617442d5861d02f244e41c38c5b0dfe102435791728007443c1708dd7052e0bfc4a5920107d23c2460a8c6918762eec6208c2718de174402383910c3a468c47588f11086200c162800300d921b6045916507d20f945068c3c9003450411483e503e63a2206acec906a2035491d47c18c56017a1acc0b9160a0d6458f46bb87ce086c11381bf209d059e01f91f30b8e477c5ff816720091a1e0468c128bf3260425a43b181ea2f921d4c7e711b50e963598ba0832706540c98f21181e41fa1ccc39909ba135c73843999b32133c6cd4331a08203941278b29214e2ea47f341c7838e2c7c56683a91621071e3a88abd07620edc58341959e42064c0b2872c83273c8406f872302cb44ac0d440df9e423f740b280df0caa18f4511824f01c243c42a988011a1d05960438f2120d5037e87e8cf3010e17c204fc24f013e059406f8dd50349037e0b2809f01be4daa0b3c165013e093c39181a701be06a46689119045a16e40df83e70326414c5c48933164a1b6c1d28bb5086608b430780871e2a0e6405783310d0d0596127809f02ca069c0b380df849e0f0c311904101be3c520b3c09f02ca1cb490581a8814f029c436416582ca059c1e1925082cf093c04f8381037e07e40b390f5192a421a0b3cc0f02cb027c0b3863d02ca43f41bf8381049e33440df8e8704e63f6c7c7859b165243d493b83c71a3e0c6c49841678c7a059c12790450c45027e0df83e7049e052c0a6809f033e065c0ca8c47087e027c0a685f0832b027c1c083790d7e0f0c8a3409f829a052c0df83e7049e26944dc801b156a1c940ca8bc3013e071c5ce8de10de60c9c0d98a570e5a17142df8478838f0f9c0df8ab50e4a2694127814b029a26e404f8eff078636e47d18bc3003606544f08347142210d40e38e970bf21d345a741c787ce071c90e85a10b46166c35b86bb199e1f046108478956b278412783e7037e052c0a689b91e061afc1e188710c2628463968ff11fd2071a4f0c24f07ce06fc0a5814d13720b349b58c089373163c94149a5829a052c0df81f7134a1afc4dc83a11e121cb46678a110b6a2782508c1f503ee05340a581bf07ce093c3e482d318fa4a0a4f0c1f70d7e053412789e10d363c54166936a93c3022c6c380a7009926e61f387af1fe23a5c3a48a368d7f06fc35f839c934b05340a581bf07ce093c0458b9d1e062ad44ac87c91f4630e40d98ff1210d254e7848b748623122c188848c9253022c5c6838c8acb2e1c1d042178cde18fc10b43df87be1592452c7e506e63bf2277c503094a14dc27790328e7b0f7c29f85658e7a1594494484f8faa0f741ac86e5222e49b2404c15f047614fc4638145216d0d9e308820506ce103402f93208ffb183c1c644f9942213e23e1c60f0c220fa41f2838507ca0fa403f8c3c869f26e435e834e8e83011c08292c2855f0abc03944a1a6f2128239fc08b0296039a36fc2ad13c24382321c10f121a47849b745f1856e41aa286c5b30c8507662d585f103b23d6a224c2b517190d163d287e90c11095e017802d1aa9094e07282438cca01ac1a242399f4a1b647b786b51e7d001e04c80072142441a040cb55144901be3a0907a80d719940728103008b15740728477079e010436f80450892052c2da8256808b4c6c2ae80e508ee01041e78eff01023c14339911d0b8a1b7c920815504723c4427e81bb04a601142188301092247d2022cc9d22fa375c14b855d01ca11dc1e7884f04861b7c4b88f050ce644740a186c5079a073421f841b17f611f4228840f0e7e315c3db8a250f86397c05c806b069a254c75180451ad901ae1548b492589011672f82e1008a009403540459cbe0b84022806b9a9634fc6a686931e4644da022c10f22b24b6440487fd114a01ac03784a1008a143467b89a481031adc04091de9933122c798843121f918363ec86010c1a3372121d31b01ca0f3c2ae8f051dfe4aac3328bb9223a32ec1808613055a0adc18d834f1e12414c7d28c988223044498282429a171e946e84103879e040a65fc22920b132ee1e780e52636375c0814b67856e2d9a653c6ef20dd326605582df049e327264bd29d262d2ff650185c717f932463c587891406171c7c84c1199823242144c38705120e323ccc78318221d0439f8798992333a40fd4c79a26a3f8c39f8782982330443c1486d90da0c4425341dfa29242848b04109841a04240ef4c038066069a34ac2c10d291a6603c87f8832b06543dd464b8fb616e43b4864b0d32300c68a470f98f21c3a641c259218d231e0db90509173) (ReplayFast.packedGroup 6 0x27720e9c1d303aa07446be41d39ae6074c75e4091811a0242034c1d11881002e0878025100a2044034800b1ec91a0e3ab85b10c3a458447a884302461ab4341443ba262438421d4341868221423c2cb6108f10b064f889ed0582279239fc66f061108e602482388e6b169c7c886210f111c760c189c88d7b01ac9b646998f462402256c5a3095919661b38bf08763000c476436187622082119cc37181901be204806e814f08cc0534245848a0d82323c53f118d18ce17083ae8b3b023422042478a86091a1e0c3c113fd15e600a8aa28ae30ac44e145558b56243a29ccfc514290e7e1f3839e8143000c05045338e6e14e428e44ff8cf2417c558842314921d2c27f84510fe63b14998860721dd14065329204829f154c072814e842b148410a90c889e331dc99d44c38b4e11543194247848e14442bc42db912e0b6a20fc41f0d3e44347ee8dd50c0e107c3f48f43221a096413b8faf0026130a262ca2d1af5130e8798b9a8903010478e441fa21a47342b8423b847608f411f8954873b16dc944434d88de2de205bc0b70fdd085e3e38216864b02646a2892b113a0e3c40886471e9d04461258f1b02210c8e0e0844f135e2eba14ac5bf00be199a0fac5af03e90a2699092c900bd08e604c8025021e046492141f5864a48aa0f2d0a11eb505b65fa84cb18b5046644687f1009211fc08c841e825f08b41a68ca081c33c6428040cf8f5e442485c40a3a1c20542037c269231501665fc84f116dd015e2ec862d076e25fa027c06f009e3cec8858599113e01647ed8057221e334c15a81eb03e6079466080a3000600e40678133025e1cfc6778ae2819f1f2440e802116c6433400492770511015e027806f1e7607d49b6910f047207ac0f280a3000600e439f89b8809f03840f581f303ca015c0378cd31fb6443c0018039052a0ad4155804f201a1cb470e80cf0d32163c5f4816d1fe90a5607080cf00de07ac0f28cd326da000c14a87f9001210f214ac06f01c2443c0fa936d047300e489c82ec81c301bc550405780de00e402b80e702ad015e0378cd31fb6453c88781f503e61e2c02b80e1047243ac2b04239852e4db437f872d05520ad41be81c7190103860f9803923be167202bc0cf03d601bc6698fdb26da000c3fc80e10d3223b402b843c80df1e1c17d806f17222c0a037c06f160505067198e0b072237c2066c4c31f9a38fa037c0e5000601bc3c3819d070205043c280cd056a0e4c17882ff05f60b8401c8ef517fe32ac09a839d088211f42308605156208e45ac8ba7052a394c6f58ee112550a5624d86fd0e3908e67178e31097638ca0a0c78700de11ac4b440cd8f0e01bc15a82a9072609b417882ff05f640e418b8e8517721b5c1c08b0280df03940a980e5019a01bc3c3826d05e20bfc17d82e1007213143a88bff02ae007c09781350a660a5411c8141207a0ab48af88fa82831b643588feb20e6050214ad1fd1bc21b620a0ce3102820da211cc53300721e1c0728157003e4a0c12d8d8704da033409a823902620bec1788bff073a3dd4262806f05fe0b845d3848108d611845dc8f3d0aaa0c8c798814114060a542168537175a3932240c53300721e1c0728157003e4a0c12d82fb05e22ffc1ce8ba70f0a2d646c3826d019a04d411c8f7505fe0b8422085e9180a184c0b68b9b0cb2119424088e5093639842618e3a8cb311f42388f310cb214d4334873511c9130e26184cf1cd114ce0478786899338bc71884bd1c4d0c8e7058df11cae0c8c73544c581ca0334037878700721b5c5ff8f751266378414a808f20790c562d98e98819b039401c82fb019a38e40598157026a38bc26484c51f6e11ac71940cd80721af417882fb073a0332143c1f50f15033617882ff050e37d47408e0d0f8603341c88a5f16221d6473c428785f60bc417f82e1050e37dc7078391062a1e2c2328a5f1cb50c563988b1103ea1d6c73d42879002033617882ff05f60b843c5846b08ca297c66b8e5480df0bc436483030f0e09b414b82fb05c200e40668fc105963c3c18b8575247a1ad47b785a1003a04c4299845b00de37947158dbd10b2211441d91bb1c523cfc968406f819a48f416582f10d921e1c13680390aea04c478785a11f821ad4299845b18521e1417f82fb05c20a1c0378800850f00e42ba81311e1e16847e086b50a660c5410f801d062e19a4353923d18524c9c41b86c90dae1d445dc853503ea054c5ac85570e8e2e9c5e38c2f11ca1cd424d8db11bb237e449840cd8f0e0bc413682ff05f60ab41558b03050e1b2414b8039019a055c5ff81350f2621b437f828b1d1e2f1c03787311c0238dc6f28e351c5e38a4134861d0b561abc2e7890b235501be0018f91058a2a94232867f00dd21b6066803902ae0a1c09a8bff0f2620dc46d8d870f1a3d045dc905b10d924c62d58f612042185c30d845b1bd123ee5e38e011c6e379471a8e2f1c5209a430e85ab11f5236e39886d71c2238e4917835890db11ac23289d88a6717bc77b85328e8f1b240478f931d1e2eac15e40cd800607940f580cd0ff200243a347878f0e0e4c2a6907e8f0f00e48358dd70e5a1e1a400c0e50e610e7635d839c8f8739b426484c51c8a1ef62358e788f0f375c8b345259baa14948b3478585fe1a7c868803920d51d9e1c3838d05522db235ec0e517fd155635e90f6858b))) (q (q (ReplayFast.packedGroup 6 0x3114110822917ea1374632816d0d6a30c40fc8d071881035e62280bb187a001c60a8321035630ea062c0c518e902ee00385e900d2305400385d1188a16bc1f483e51776011c14e80bb227e3a62062c527230901a615a8c0f225d001e0c080d7188a30541f3822104520fa41f58c691882309c8ba8c4f018a05f48a082d905ae31bc5ea85a3003e0ba419a8c3b000e0ce461e839300d1001e17483e707d20f945678ad107560eb400340c587d60f9c8ba8c4f1882311460a82e10346000c5ea802d0132073c0e680c5100e2044091888d11fa30dc2149153187630f463783390c361134795879f0a3231d489a8c5a839f068c1c98c410346305461e8c3716d230ea0d1c1cf08520b042148c3d17ea08bc1108bbb0ce2060c0d18c151776011c6208c4507ce0f944e68665062a31ba160c22f0442069c15c8072839f039465f4181839e0b8c6348c6f05820bfc0c042c197ea10a461e822f07ce08841f591711776068c0c182c085c7073c06b8c37000630541f383e918d231045ea8c3b18de10a45e882e3072230f419c805f159d073e15f80d70c6a073c001830113aa443c61b8c4118ea1a0c61d406983f228cc0348bf4839f073c2148c68839f18d406b822f07ce08841f483e518d22fd46208c3d1baa073c5dd81a31876060c5068ff522a2183450741cf857e18d46208d17188a30541f383e907220ce40938acf063e1374180885b18ca211c2328787189d06065e8805e81af0e9463483a7182a09ec1f4848701662f440c08ce1187610a461e8dd506722eec0a880d7021e261a0c0cc45030206ae5be8c4b0355060661d8bf5090e073c60a822f07d210a461e8181067228e44f78dd5204d10a615b8428890f322c5ea43a5800631a45ea8c3718762f441d38c45182a0fa41f285bd23960e4c8858faf18de375461e82e105de2d9c2d98bbb0672309c04b892d15fa0e944c344859fea022c4724429845e08841f483e5072637540d28382884f049c0a443a58492035a1c7c61d0a19035e1f483eb07ca2bb457e80d7160102ae3ea8ec0808b011405586b51cea39e4192c4bb1cd90be68c986d68157172436d88010d3e02ac02285c9241e2f4c9b686d9087e1c843c4920705de11dc7878c6f090a1c6a133c62b26d902ae9b6862b17a620042e48ba1262e3f7436c8dc908520e0473280111ce902765a29174808b01143b583a4808b4db423585c9241e20040228c31060210fc63786d922d6109a022c6b50d6e010c9b68fdd21a2172422e846b241e0b845e9804506023f5c3bf83810e42480c6248c6f05f211f46b48df51cb200ac19240458b92483c400843f00864db47ee82ef008a31bc04e4045a6da18ac7ee846b008a1724907837d07021b3c05585590e62054c5d28bdf1b5d02ae71b8e75141e1444505409d8d62168c31590d108d61b5c3b98557094e02ac16484ad013902ae933809d9a6a35a473a89791cc901162e4920f1fba010c9b6880107ce099c17782cf059a0b1c02280ab013a1174868843f071e101c21382f90ee61c842b587ec884f1b6453f871a880f1d243a28ba0871f109c7b880211452169a195cfa3091902762e4936d04ce0b3c1c78749058e0bbc2d0832b013a010c0ab81d2871f20042e4920f26da099c16782c7013a0f9c7ee84490b4e010c21f842503a6054c0ce8caa83a720047ee82970b92483c5e981d2813b4db4035826705de172404e8ba10d6e2c9204ec8010b92483c1f3809d26da099c17782cd037e101c7ee82cf058e010c055829717a60e3c96287ad1a5643d41c34407849e3ddc004843e871f477c0e9ce7503a6367a119c6b71741074e69a8e7d1b8a02fc74040ab813a3f74021837b0156224c8ef8cee81571724022936d04ce0bbc7ee9193015631847e5836f03a611745f541d39ee6230a055c6d7200a36aa022c09d1fba074c022837b1b72054a022c09d26da099c0e982c7059e02ac400869f008902ae9b682ef202618140a94045a6da099c17781d3013a17245e98fdd00862004022838102a606fc78291df164a2b8a022d36d04ce0bbc0e98045059e17243f680ab0f5a1ed437d8233022b1aec1d040ab83a6099c1c7809d10024db416382cf05de0f9c2e4920f00861aec3b3819d015612e46558477090e10fa022c04326da011408a41d3a6da099c17783e70b92074c3a28bb90f161c6c38b840683a702749b6826705de074c5b984079b3e39b42638e7883a7367c0e982011c6e3a043ac8e78871f1724907809d0239099e2e4920f1a6a4db404e8301080e0f141e18bd3071e0b847ee88011cfa35a46fa8dc50ba2009413380970fea212447890010b1a054c14b83811cea17cc38186d71d011fd62408e6d08122f4c6e280471fba0a5c40187f5024a3da47f944079b3e17249078d351bea009c9b6809d17a63f7414b82e11ad2371404b80471cca043c8d340bf808e06143818820813b4db417d82f101ca0274027808b017d02769b68bd30b92483c17882fb071e0b842308d351b3e37d46e28e59004e099c0238407013a3db442487f5024e04a47068f2f1cd9210e06e804e9077011c381936f104340643e147598eb2292a400c801056e3f74722481d9ad2043c73248019002135c73a48018726367a3f9c4d51c890a3e14785e48f870a7448d47bf8a124c1a3c9c693021e1efa3c3c2e5072202745ec41d5853a) (ReplayFast.packedGroup 6 0x93612682311b120f341388ff50cc217747ce4271849a278c26e424d84621574053864b0f163e1406c8613023d08c635e8969014d056634980290aa9029e65d91471976056405341a5886a0692053c2310e120f1c65d8d89014e1e943d387d90eee1de4151827104e6005400b85990b360b7419983f7179246145f9838d0c12093c5af90a503f5029e2ae8cbb04e2005c38483c704e6166c19980150b320b742cb801321be4db412680a721e2410c1a883350d920b62126ccbb1fb5029e65d90df0c5e08c438483c7197636241e6824d0e860a4c0d580a7062e2a345498a8b15220e5454340a78f5a0e6c053831a852732ec743424d879a192c65d8709078e08c4351824d0aba1e0a126c6350ede137412681ab0afa2a4c4b68a9515161a54543424d9586178c1498e95192508c638483a71976192c6c483cd157e25dc5418ac7210621f47be824d01720f3456387d70462143c29b92b1158a2514560424d9976437c3ec8cbb0e120e9c6c48abf0c9625dc2ae83cd158e420c43e8f7d049a1e0c3a18c97158a2b2424d85370af51c2665d90df17610a1e0f982868763065c0ce83b084ab096c12a92b482db05b402746bb8b7e1dc4328844d0b4d13ee38f92df09f60e9463b42a589f20a946c046b9826a47fa1a0c3411241179e2f386d68233026408c463da13e18f2241d26d1142120a352c7c905921a92042cb1f168e2bdc7e7899880f3021403c82288d4b3c5411b468382d6093c1148c031f2519ce234840c8ce31834534464b811a2712321c0c5024114ae230852a8c6347a408e462f8aba32c2055c73f1f3602aa2f3c13f0fb6158a001d11d0bce000c39a462180062fda30ec003137105de0018176858b000c162460d80062f0a305c00317f917d6001864a89f3000c27c45dd800617722d7c00316b516b60018e1a8b2b000c51b458f800636b22b8c0030ae107be00181ee8b1b000c53e4585800632aa2b7c003110d158e0018eb88a4f000c623451b8006182a09bc003026d142e001850a8a1b000c2ca44dd8006310a25cc003149d12ce001871a894f000c605448780062562004c003001107c600181f0889b000c42e442980061882207c0030ac50fae00186b887d3000c3db43e780061ec21f2c0030e65062e001818a8757000c39243a580061c221c1c0030d490d86001858e867b000c2b7433580063d2218fc0030a350c6600184b28623000c2534237800608da051d06b1fba004c051430f80060c3c2fa42e3800618ba16dd06914e50b661518271002a1e1216bc003112e0b7a09dc13b205d0b0600a8c50847721a45198ad915ad08be0018897149d08a6001824f17dd08864df8b6283f3106c97641df8ec638846dd8e251c26356c6ff8e231bc609942e88403005a1054356861d1f7d06ae0ef825d03560a5c89541eb881e2a5a0efc29703561534607932525f5073e34d85848357073c14b8fdd1fda06ac50984d725ed06ae14b8dd70356135497b41cf852e3f7469681cf1a6e375c50984d71a61073e36282971fba0cf20d5cd371306371a0d1c0030b6e1c7c38c86010c4231dc6654155a1ee327205dc0030072013c04580bb02aa054c0f584b2830321bc318831082fb19e44378d5e822f0ab482340f596f2017a079c00305b503c650083b91391035e51c8afd07722c1206ac54b0c0902ee05d803b215204cc08b80f1043e022c5c6914704ee0a8c2cb836101ae0e0c49486f301a9035e0458cc91f760e243d280d481770374001821f007642a409980f3022e03dc07a822726da3f6466980d7017505b606e910e81af165c3d88d832069031617080c5022e3f6c9b68d008177045c7ed8fd90b7a02ea062c2e1022e01a47ed80bb88920af2034c2e12129001e11d8e9d0631000e0018007187a10a40348c6926da2eec17080bb18ea16b4315805f18de0314235845d17aa313c62a80250f250316001936d0c56017c05d87b307ce1eac1f28783018a1cc41ea8c40818b02ec63a8003000e30f49b6862b00be31bc6328755085231a42d682e100d22eec1108229039a03940ff8bd505de00940ef8c268177031405d8c4100064db41f3822104520f94315805f0ce62e0c39840c58006001c61e936d05c210a40348bbb18d211ac234845d17aa31bc627802518aa16ac3c940bb982a001c61e842900d22eec02380031fba0a5c9b68b7724020bbc6378bd5184e190c62a4007800e035c5fa40078006001c63484351776031405d8c7506a630541f48c3718be36a461d870703120ce450440d7800e31a4062814307d20f941178003086a08841a9918c818b02ec1a98bca8177001c63480bb18be000c1a98c1504f60fa421a8c4b0ce22eec6d48c3b03120ce481e89da8177001c634835300060fa41f284351b523fd2003c3e707d2001c61d91510bd20d4c06240078bd20d4c3d587b90e5e02ec00385e906a6305413d83e907ca375c92c82bc817702ec60a4007982a0ce40038bf481770c8463a40078bd20d4c11787ab04420fa43dc872f18be069c38581871411000e60a83e707d2311405d8c3d000e33845ea8c3b0006335419c8bf5184e138463a920118820e4457d4007800e305405d8c3d188a035c5c28bba81af035c63a816d1bae31140168007182a02ec61e829b0ba20fa41f2808f1fea1bfc069416d982a02ec61e80d718ea312c61d83390166)) (q (ReplayFast.packedGroup 6 0x119c10e90171492137408d8a04843b3f9435a8079081a017c10e83fd07521376319864e843b01e435b840d00be087467d84dd07523fd45ee44dd881a4dca26dc76909b912ae4ae8999131248bc25542bb94420aec26d452f944e14f451544fd89fa103402f931489fb29745bc4429a21606a21fcc4690cc219943bd83f887b7258c4bf83b50bb10ea60a992751e52363a1cec6d7245e36821c3c03517c50c36155827685bb006c8704255845a087436b80790b5908be801878c83c7113c55841c39fea0e1c6c7413d8fa21f2c5db4089827a4a3a02dc1fb119d014e875805305ba016c2c087dd0a75016e16e867300a7070c1d480530b1242b49bd821d0cee19d49a287e72522195c2348441129a01cc7ab808904aa4bea029cdc921d6070c1d4872d05ba017c7ff8a7900b617041ce843707b611bc2a5846300a6156c396825b011e021c93e81a714ce3f8c39381e280a70b741ed854b00be016c1ce81c30b8210dc029912721d60ea4396842904b6023c0438a67045e078e0d58a3115722acc4ba8a8503c62aea117cbd722620c34117442985ba43ac0e183a90e5a3ffc2ad43db85ba017c87581c307521cb47ff83da80b70b7402f90eb03860ea43968fff00b611a41edc6050a5d016e16e8fff038643ac1d4872d07b6016c2ba8f3887b70b7402f86670c4a3f64239405b8f4a070c1d4872d21d60b7402f8fff14ce153c53c854b0afe016c25883db0991016e16e805f21d6070c21b912707521cb47ff84230852016c2ad442985ba152c02f90eb14f2070c1d4872d1ffe13f47f181a70ab50ea616e805f03860ea455482dd00be48321d4cdc905ba017c0e18f8f055610fc220805d075211a49969182875316fc0e18827215a16243f383a90852412c95c821d0d6e33ea2a7c54f15c1070e0e182dd869a43a20e1c56d08d210341b38dc900be43ac7d682dd1396070c2ad808f1b0d0b762b68469081a017c3098870838737242db836700be497c3ff8fad0cce1894798856d08d210342378a7921d6272c8c185751e721e942bd82250afa03641eb85790386499480384fd17362d0416e457d811e3f7a2bdc05f224e08dc1ed80d9011e359a2bac05f2306096c62680d88adb37248758fad0c0a4cb402f836714f20f6c68e80d88a77103423482610c0a4cb402f853b1d2610322adc05f0a77460c297c3db01b1148e49c899b0a5d130e4378adc851f20e409185911f5504de00d8607241d006e6ea801b0c22191200dc01b0c22156c3f48191007b1be470e401b8c22156c3f487e70f4a064433d8205026e10bc01e841910e20a3c00d8a18851f01cc3c88522807b156c0c88137085e1f9c3d2867b22f600f43c88a24826f184403988710ab61fa43f387a5040a054421c8f0d00ba0a3c16482c7061a130c07280e304c63de42d28136898718440398151051e06442ad87e708723c343f482050986148e4ab86f91ab1130e43882c70a450a3e308855b00e605442ed84390f460d9c147853b0c0e1b0426192da8ab70d9c7b5452f92ea26ac1aa899c83db215c0f6450d81fe473c24585a9091a008466f8227045a44547798ccf144913763b8831087ef4a5467d43cd86ce1a8a1e3c15f24dd0eae33c894687371d347f843958c7e156a1a8d2231ebd0d1e25a924b1ee502fe14e80be866b106c030843e866700fc9ab807902ad0cbe3e0910e863714bc79e89330bdd0c4e68e85b90fb617d435042dd8a1a343a16cc3991b26134c71f42d3859619aa142c2850f750a8e96d9022850f1b64379837704e2295a049c77d01261dfc3be920108f5024e900877f0d6e17141438333065e33ac00f86d9012611da149c45117650a1e1e2936c84e3184c80f42018ada0a42049c7750eda1ea49458092822303ac08841558ed21dc42fa858e80f3094c03c81550ef61df4887914f0401083e0cb87ba8047008c107426f8046213a126c0230ea508c601188308443008c90442198046239a0fec023043107ee011883283db008c3d041df804623a20ddc7750eda0c420d6c2351eb1055603c825323d215740dd4103863e158a053c0e5020501e698d855d00f21af45ab407980f208c40538d8923921e2c8218293050e0f1c35e910b04de1aac2cd921303be3ec40aa81ac83bf442c2cb85bd03da079c1f391b1011e3fd40ef41bb8d7a11ea0d6cbe91ef101e603c824d049e157405383cf04d63e8411081bb029607f203cc1fb049a157411880a7035a32c403c8271062d01e60538231049a15740fd81ad0f1640441518079049e285c60842a383e611da0fdc24d049e15740df8347078e0b4c15181fd1df21fe20d6c1ad05b206b4126824f0aba08c405387b50f4e1ebc7d081fb03e6079c0a5814d0aea1f24142831307561d1c6da927c83f715741268231014e01e42368b5680f3093c0fd90f1044e01e468842d9849a08c4053857d04e31e34142822d01f2023c76b41ad849a093c2ae8627035a428c67491c903f509362ae8231014e094c12687a7196219fc7d082a304e220dc46e91c9182109c6118824d014e09c430992ae84e308c41268d891fea1a1433d864b079a17fa126c2530aba029c138824d05b217f47b342d984a609c432d824c85471d1460042718aba08c405388410506410c7c283c70af909362ae8231014e093413882938fb21e62138cd891fea08c41e685611c39) (q (ReplayFast.packedGroup 6 0x11da19ccb1b075a2c3215ec2bd011e0ac421f42bd811e093c7c9808f05624c7c15e814b029a3a3c5bd915e8563023c0a5814d049e022c28b82b11fbe187428d8cd3009e017c19c451b885e473a19cc45308e90ac6047819705620ce228bc61121d61456045850d931a000219cc14b029a3e8c8f88228851f049c19c828e89bb054c5ef8d91131625dc1da895c86a332a41a844db811e25f21e3c507078d134633c8cb482fb18440be41d58052075225fc2a9161112b637a84ac822f16f408b42458faa091225dcfdd129d0c8e2a98322804714f401144a987da14e2144d325051105de0548176893b141c4044109847a042223fc595203d11b60ce85ae889729e489384a888934bcc6ad4445a2763522210c7e90799102686d83b9088a25821fec64302390fce6c383ee87a71eb40818d0a87a30f4c03c83d0879b19e41e68f42819b03347358e71097a39021d7cddf09360daa1c3cb1b237a27f21b5c9a7163504f61f990af027908fe11f824912b90d469848152862b010401c89d6861b460c06c42fda5761612152c417086d0a6e2fd8ecc85232c5c58f8a4d14790a1e0cb819d046d07b674b81ed1fe10a06239847507f2157a056cfa3004202b4798421d8b2e16843778a5683db180428d41d78492061a0d9d0ed015b02b411b4189826e06ca0c3c7cb15f21d820b7c4491fb505b62d0859b0522336a0b2c46901d104b6245832b02661b0a01bc08d006e017c8404037882e10d498884350d3e00dc7189325086221940478153248204b435e90eb054a29ba01bce31086a059423685c90d3e4c446c8803702da03944e9808f04ed05b621a816508da172434f931108c211ac6c89325086200dc7ea808f1c5200047158e110a1a11fc0c38a1e82cb059423481679c6236442698e3282cb17249928431086a00dc0b28eaf1d563ad475b8d6f02ce1174756869d06a2372c170838682cf35bc75a8eb713663aac70e847702ce0c346e541678b56173c14d804b245207644758dfb0fe220e421088d1237613ac23e8303146905962e48d91086210d49b68865052e023c868931102ca43ac52c9247265e29ba0b2d3110d3e32dc4e9412d8e0a2d9207acc8f21c503be2b58dc907d22e82037c035007e06a2018c1a91f0e00c45ed40059bae0592000c0f51fba059c6e080051cce03d42e280011b2a01bc9078e19043a136a037c0f5025a398c0b38dc10ba2099414b80051cce17140008d951cbe314c6978027008e06149b687fb100a4b1c02f883911e639944de85ab245217cc34586910dfe1c0480287170db2381472e86a7081201bc470859301de18640f6830682cf04b40028e6701ea17140008d9500860aa41558e1907fa1adc805828726ae0ebc36c40938d6e024c36d412d81ea04b421a8d2e825b00046ca8167025a386403083fd01ea397c1568dc102da1fec3f883471cba2ba444d416d82ce0ab46e080011b2a04b470c8027178a397a0b3cfdd01e904b664380f580020bf2042c43504b900160008d9509b2397a000c16d1b82059c2e4812d1cce000469780f51cca00fc72f8faf221642fc31588431ac200940b78e0509a212fc7308e5d0d7244e409a84811c5a0c045c8824f039a01e40f4875721fe1a94002808482df059c2e4803f1f5e04b473380011cbe2ffc8ef931f1ee612fc72e416d82ce17240968e671cbe45b470c8707180a2d920b3c515025b000469780f51cca397c6eb8297025a398c1c9911b1c3237040c4804702ce0c5471d4167825a398c88d8dc1072638646eb82971cbe059c702842f06d504b60eb8e3b02ce38141998e5d025a1abc20480011a5e05b46b0802504d217a421f80f51cca16ac2e3803f1cbe12ec730845d1ca6186c04c8af51b8205bc23e848f0896457c44e833710be1e7a0b7c05d1d1e416c0b785e10db1075e000841309b9000672f8dd51cc60bcc70c81d71bae0a5c1558dc1093a38ec8b488eb1072145c0008281066e0ce47848e048a2f397c1798e1903ae375c1558dc11baa398c24e8e3b22d223c444480f51f72399224ec1d71bae0aac6e0829705e6386472f8167086238141b5c3331c920ce42fb41d785e6075c70c42f3856a15320ebce5f1baa398c733870302470d4c5b2400585320624383800481eb0cbc73381d70726386472f870701ea184c05c400586720dac433886b0246200c0028bc483af397c1978e671cc61c0c5b285c322160bcc6f5914f1ac20b8472f832f1cce1c0c8e5916d241e370469780250f8612744788469101e075c8a44333826a1ad419940f58a2e349407a453b8b8e268a26ec5e908810ff61fe8e051a5e060c01381271cbe136473384d30982398472e846b08ba11a435a8d611ca639946188e2d03a20ba40a4880d22ad136e7028127052e0ce426d8d2f004e060c023828f1a79136e70282b91cc60a5c19c81431cbe0bf40c3870b08620dac7248ec310cd087615c82b5043a3b6c119c5c72009087601a821d20161adc2e382b9056a0ff41198287075d0ff60a182fc875f3fc435b8093194e2b9a10ec2ab056a399c1a384cd1cb9080e0468b5083471dec0d1918280ab01549b6840c80ab1df49b9877d0ca2080c36780548407198408dc65119be169c10184da80ab017c03c81810cc21adc7f2811b091a08b467d8055075e392a08dc05f03023f9435a86b100f21dc43bd866108be) (ReplayFast.packedGroup 6 0x81e15b8206827f0b3415b8723083e04fa166c2cd0e460adc00b813e85a7168c228875e859b4d6c39182b7071a0f2c36b42c9875e23920c0d25724aa126c0c042c399ca3fd215ed29d063d0aee94581ba8563126c00042af9b921b5a153c16b06390a96309837d19710a663c787970d2d0a2692080510901028621180a0850f1cc401b40f38c4e03ca142c75107390a0634692a080b7042c02d422393f60d6c57f420f93fa0d6c58041cf8dce174c27a41c184b643ca017c02f01d308dc107407583ce1432017c7c110e2420411b80e90d0e1f0403a844100be0d9c51d81c101b200bc239922d16ad00be11b802e8383170c2144075846e01e41fc80750fbe250c80a40e98b863aa4074865312fa30ac20c8aca81d304e402f80e88293175464741398fca0702074c7e5044500be1078fad005e03a423183f9027207dc80641398abe054c86c841f04b20f6453c8885026a04e44cb8f9481d3118c33280e9007e31c42af81531eea055c41f81350d3100be3e0802f0f023eb4231820f0292193432c865719b21fa42af8f8925f6086c2574149805e1e0404192fa805f083c3e083f91d52286c45490d90619003e1cc82d91c810036017881f084e135c7048281001a00bc40f8149001e132c26b8811039e3e3c29d82e1220e35e20e7c2810d6e0034017881f0292049425b82850b8e31ec04986d90bf23c1c7a681cf193d0a1635b8f8f0b8e31ec6188ed90db217e4783807922622e744e4428182860a02036c29d00d90a0620992fa83471ad49ab400d903e135c01784270996003415a82ab034500361408297005e207c0a48125001a132c26b84e1084e2014142806d1aa10a1614b806d1a76351c2e38c7b0d6e465436c8f0706ee3cd2140c297005e207c0a4800d0996138421388050286104c03682b9055a0adc1408e0f068e3462140c281184634e2140c6b504e1068e70483471cd1017e308868700be068c11b832f0502175435a8b9685031844309868700be460c3b88562846f1a1c02f936c83e3089c10f8cf303e108c60ae823082cb08f46938f9702c906560288194843306dc204420197fe01448ef4191a26205f200bc1910c2217c42de86df18e6005400b935b06ce0c043078611145a080420f83850c12086414d82cf209908662d1832705bd08069878301071a0e243f48f13120e086c33a92cf20960c9c9624191846e0644100935b0c2208641b381371ed643141c98fdd071a18f439882a6846f08040c886d684034d6c32e8c330c2231cc10042298c221ff210cc3671f01080618085f1002a004c9ad87db0c2216e43918a2d261e30644098313067a080496786b71b5640fa107c687081907fe5368a7b0a0629c20f9c08700f63c5453481a6832701440c941ef906e0b2416941eb883212b497141e99f0a0d3468541e783d640c20e7d02b14fd06961df840a825b0284312805f025a0692050c05f025a122c33e80a1034b4b7421b40a1891619f40e7812d00be02820c0cc890171028603c848d043e1e042d48227212608b414080a116ad04b602f85c108be03fc7b8848f091a122c0c08bb3044e087c11680fb0f6a1e9c3d7867d24be106423485870042079c88a807903d212fc09681a51c9a3bac0d591fb155d07a62c3845f03d2289472682af0ae210fa0f4c289195d079e07f8021222a123410f8227030216a42d283e703ce1cac7d9412d890204b20f3c48d045a087c0d390290259073e340805f039e169c2ea82a4839f166c53c83f912cd071e3bf8fd71712171c0e0d2970e5d06fe1b185ed1f7a0fd43ce8488837b191c3ca83c682cb151c16180bd171505367f58cf9085e43ba0a5c9110431033e48f838b1c3902a67ee90d126d9027628490ab20921efa02cc051049e0f241984051813a02a402c814b029a43ac127808b20da09dc02791d91bae165c2cc81bf18e201440b2816917ae05ac39681ab1b4d0146054814d00b209dc2cd859923b2022c0278fdd013a052c02881c103ce06f4044830105be2d8c5a480cf08f1070602c81bf029a4764045804f1fba052c127861d08f2114c30684ba80a306fc0a6805904ee165c0a5824f17ae41d411b8229037a014494141bf849e05340a580a9013a022c027805923b209dc2cc819702ca375c7ee907682cb07dc0f783010f920b5a04ec0a900b2052c0a6824f011606fc1e18165033e065c7ee906d009e476404e830082cb02a463880a90116017c05483c301160594027830082cb027c03c86d7015206fc02c814b049e0b343fc83610012121c0e087f702c9070683681aa82cb05e47128d371b8e394403f8299066e02e4370883d10063f748368c95230e391c0168448815301648a3409d8a4e10f202cc08b057a0164339809d26da0af41c080790dae02740a5814d032e01640f4914501520dec0cf83750562093c21e85270d7e27540e392311c7102760a5814d057a065c02c81e9228a02a40cf82b1049e05941808527087d016615e84fd00b20ac434f405981520af412781f300b23a9c07281ff08ee0aa40e0809d060101660f980a9057a0dec0cb819f0702052c0a690eb049e022c03c86d7039e0164000862d1f460a1c1d8869b03822a044ea82ba839f0af40cb814b029a093c3e4820f050a073a0f9c4fd057902a615e846d03ce067c158824f03e602a43fc8009087d07ce0fb81f32396))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4048813302020d140c8869e863310d421783f281230c640564033806602421d7c60705360a4c2288db287532efc14d425984b20dec0478f92850f11ac009844080072ee4001408181020a1a1cec08112c90b2604082c8830302040c041f1810207c2050c08101410e66040850c8727020426e412d810204b211fc081047d015e040805685fb020417e438b81020f6a1bac08109550156040805486cf020461a411181020442003c081000d0a560408294809b020402643638102180a1b0c0810bb1036604080d886bb0204289435b81022132008c0810021039e04080e686ab0204291434d81022f021a3c08112bd0cc6040862c860b02044c64175810205d2172c08112c50b7e0408956859b020461f42cb81022f7a133c08120e1097e04089b084a3020449b422b810224d2102c081131107a6040899882df02044c541598102261a0abc081131d04860408992823f02044a8411d810225b2082c08112ed03de040898481bb020437e40db81022652065c08112b9031e040895a818b2644040c08116f203740b7408d8d961042045c4430a65020608e864b0d0e03dc0828121023e02043d287b503d21bdc1e991210b39020604580c501b622a408f89b5040a0e1c04680cb0c563ca43e9822b0d0e0cc4063827b15de19bc0ab878b0aa2054c0409065153633b44698d911f320c144f982e5183d055e046862b0c61047e06d862b011a184c16f40f7820a055c45481210c560314000808b040a0b347fa8f59194a047c3ec86cf092a1b44448854501ee0b2c58983b5046a40da07bc0f703cd055e06d88a90242022c3098ff4820b1a1c315815704a204840828001040a022c4548efb070d04161288e3502b211f406d829700021bfc77d8001020a12842c5415984a20484000808b040a0564343815316fd056606288a90002022c1028159136a0e1c24a89c084a322a431586628243099c09041598c26036a090c68701b604841568e1301b60a5c0468dbb1c461d046944121823a447c31582051592036c4548001052e02340ac83fd1c220eec1db825114b5036e3158870818b2de4315808d04be048406290bb1ffe022c06d83a886630234684427985de09e201bc037065f364471884d71c4d0c9e308887086373e3c74043178d961b8c282919a8627141c830430d89462a220f0c54903c108c61f0823085970004045820515920b2c4f387e106ae2b6a16fd36d08810b0e1618000809f0bec9b6811d009e480497d41599c26388471181591a510476046811d05f64db40ab859c85bb1a4c2c585ab11dd0b2e56a849515a5047e0f4811e85871a4c4ee41578b7a3f645bc40c9807e080203fc29d02ae03246a7807e81930a7412780510191055e14e82b502ae38746a7836882af014403d8156827f2a7409f835d06c62d2a13cd00904f101fe20f807e856f1f6c92742b5a5220a7608a90bf00e50a2e08a90bf0036160a143cc6721aa47aa051cdd50c22028a141cfa50c1509b608a869e84d7045485f41ed8016054a0aac7690ee2017c1d28c7702a9055e6798682822b0d9c32f81152102110208ac65f26d9002e131826b0082093c0ab801f03de171410d808b05120c6c1458f7517fe066c0ce8259043e2a9c0bc804f1fba443c19784770c264a648fd81ed05c22fec0f386cf05b62d3408a87311d623acc6a08ebd1d7635c474585ab00161a4c4798ffa84d7098c0ce821f03de2a9c045872d199e10bc136426384c607bc553808b04d606a46798431086a323c136c4910a1909ae0ca8041000a361c1f241ef83de098e1c08fdc83df07bc21a81a90082184c83541ef8e5a323c0f7805108ba098c04791fb1b0e3cc4199821d1eea0a2c21642638e5a375c0f7cc8f035211a49c48cf308621244984851483b309ac136828303dd071e365909a835f054c5228d8e82ef06bc06140f5853a20ea049c5db05ba1852042d05b06d101f644a817302e2407203ac03f17d1001600285c9241e0212002c5c9241e01d4047800480eb4db42e487c1011a10c49078435040601f40e3886521a20a1c90380750dae202c0ec8011000101d614392070b92024c9b6886521a2071c03e82030f820234218920f086a1af44e8877f0eda098c23b82b5191e03d44058eed18ae13c418b81770526013403a41d983b2397a15ad20f13a2219415b82b4850f1724021886526da071c03e87c10862483c21a830101a211ac1439373223a2b9c3c882b5944a0ad2143c5c901ca219436b849323260a1a0e3c07d1b9243ac7d685c9241e10d42b582870db616040e38fe480fb010c9b682ef00e600dc03e82c31f5a43ac6e4873118f6101c2b242c38b924db4039807d05de00dc3e084350d3e0234218920f05be464c7f882cb18f60b0c59284c30a190b0e0218731170e0b0a165c5c9241e10c49b6843505be080c07a8c8f0f82023462b84a705960b44149804d0d3e01d216fc07305de483c15b86d7144a4dcc15a42c3850e2d341d041d9835639cc73a8d631bde2b7c34981d8856b3e941369005056a09b410182c31c390a1e1ea828685b300fc89c42c7858e1d3a041cb890cb2020a16bcc7121b2054a166ca3d13920d5c51c42b78db23e9435a84f8840f1b546c082c282db19f4798413f96a60d545b84013840e0b3415b8723027e0e140b4912900261b5c3ed935f0b461adc1f4867b02d9) (ReplayFast.packedGroup 6 0x332001c12d00f2040c0f686d1014209dc79080030eda00e46e4829700321f6437f8751022231dc30b811b1b3a367c16e8000823704b403c89d305960ac45224111889a10fa001c0390da2028409680930d9e1f6488e82c50e5e372460e8003084a0e62081c0930206003c36880a104ee024c03c87d902a62a9c1c0802f1fe21e22081d2010efa024c23d40a18076010c049803908f5006600c86cf0da2412c66f8dc9073100660508c0f003102863ec92a50205006604986cf0da2295c79a821d0de64a5c050902d003206ac0398aa702220334812800e822310c40418a8f0001028603c808f02a6024c002800e81271b3c368811b025e0444049877f0d9e1b445568faf026211fc00980a105c6400c2ef8629035210cc725413183de44ac220412f81261dfc03c81531b22274c09780008223024c3bd877f00f2184c08881531b224c444e9412f82a63644165849b0aae2912088c1ef09b5036624c800081271b44367809319be412c2ab839881271dfc3b584b301261f641fd40938da21dac25980d9012601bc0d440938ed61f64188877f02221b4494b87a90d9e04ec16a812f01b2155c03c877f07261dac3ec83110de20c7c25987a90a6a024c70e8235035d024e03c8f590126126c4b88ca4812706b40498d988223155c3b587d906221bc403c842b063e1ea429a811081b31dac3ec83110de201e43d484b301b21dfc0a98131074210ac18f85350aae04465d385030222154417b411180f20004088849b12e24b02098c21b044a089c0d3840f1fbd01be047806f04ed04be3d48311073e0b3c94b412d8d9e1b4408dd04b057a0062088c0cb1ba6081204ec7cf0139040610f82fc80630144018405380a63182041c59901050116074804481f703a440040f3822a28b2073c1151f01038e01789d681bf00bc57240d98266254a067c3b30565028627d901e80471f1401140898df60d2a041c5a30525020604080510026037a040c01306a643ac0288081086a195400084df08d60da429a8f2306c50206028801325f5015e1bb81d880ab126c564405387f2226201cc053005d00de8878568805f1f0408a8001046e00dc017803900f229e402b80550aa6020497d8fe303ee1322040c1150f8201e453c919880ab045403c8a79224e033483b800f0112142c4b785308073045411b87c100aa119c23780e7019a41dc00784b70a1600e404040558002045401b802f05ca099c3e0838b06c226ec11b863500aa020c29a83f9066235dc43b88ff12e61d9412f86c50c26330c97d4083846e045423990770c4a055451d40558002045401782e504ce1f041c58361137608dc21b8055019a41dc28586b50d76112a02ac11501d218d429a83f9066235dc43b88ff12e61d9445c825e806f08dc3e0803700aa020c83b81150b7e460c35a811a8107015401b82370f8204541fc846314f2460c050902525f5015601b82370f820454074805507f2118c8c1812d25f609743e08115230603a42db92dd02da10cc98c841d1b0e157c0fb80d880ab08dc0664037846e1f0401b80cd0f8203a461580e90f820fe40414037805e08dc08a80e900aa0fe42318a79091e05249a58f31204a12c480e821f045a154c079887110aa25f41eb823b006d01560748c2b022a16fc2858055052a1ad431282d31945015636787690d760152056cb47127e250452381651619024e5c082cb148a33b449385770fae23647bf8c8d0222205c0e8871d119902363e2808c802b00542f84091a00608bc5d186f3025d00f608a8f1e806700cc308801b02e602a40a840338c2201cc3038611022a0c9c00d8173006600f40a88289029900f603d8433033633e46bd844703e619c41688c2c806704540d484330989007e1368091007a4d6c019801f03510246048803d022a4d6c34f40918066007c67983ef086609b201ec26d012600cc00f81a9006613fc08a90bf007a05f42f282ef002d00f601e8093015a168c30380330756045485f9291003e3ff433c903f01220e0c2da87db01c618f44eb40ad8c0e00cc00f90fd03cd024e1d58115217e00cc00f8ffd0cf2021c1368607031210cc1f78cf51fa633cc228829b01230e14194903e807b00f421a826c807b00cc00f90fd01220fba019c26d022a3ff4308803308420e32019c1150cf2241c019937b0c0e04547fe8679007a2894320874b07d60b4c14d403d8c2204547fe803c806700cc217845d19e900ce3038611022a3ff433c83a300e618440498150803f007c0194091885e09b200fc0ad022a3ff41e687e70fb61fa400f809100a21e8c3d286790746134420b8131026a04cc36b8b5d0742079c3988101019e0ebc13640cf8dae19e408a846b09ee14ac85f9131085e0b6c3048a06815b04541e687e70fb6014405d89d68123014418a401f807e02b401983cd0fd21f6c3d186790746033c07d85d7022a19e41d183cd0f461f6c3f48033217e02b4067801f14ea3f4c89880910c1a054418c826c819f01445f4802102624af2056c115079a1f6c019805101221f9c1b3869f0632275a019c0910cf20e8c08a90bf006602b41e687e90fce1e947fe80010d3e181c21780930e960fbc67a822d143a247c06782df08c23fe2056c115217e19e41d181510876006c34f4091879a1fa408a8ffd012209ac1c64091879a04547fe86790746065c0ce90bf007e)) (q (ReplayFast.packedGroup 6 0x35a488782e1103a07d200ec00b1c8a005c05d8d69004a00fc00a8e7d00363a046eb8c1d052e48cc6e2401b9cea1fcc005c017017635a400a8e7d0016388c5e980451b8a3a0473a881d01e9002e00b80c90036005c14485c9007e005473a800b0dae44846e4808480170024144835301b2323c0058b890db603bc64e8f6f0272416c7bc81ac8037048c00ace750036391400a84cf1cf1005600d8e75002e005405d8474802b005c00a8e448037005c2dd842f1c9e000400d846b08ba35a440e8e59004a08e408c8099052e201c06082e104e9006e00b8e75008239e400d860521d64ad4192401b8012000400b801b060a16ec09a842f00820cac22784510a3604048e9401b864a39d200bc017003603ec73e401b803a26b4010801b1a6a007c14b853b1039007e362801d19fe00847228d9f17ce222c40288831072006c201801706a634d40138c6d006637141328047246607548d689bd0026061403687cd066e1b9418180eb1ad205ec0bf801f0e22238c3f789151bea026c0fe4033802e008400d8d35184a207200dc01d1c8a005c6cf80330552010c6b4853b0035010e00b80211a6a007401982a919fe39146cf8be71116204402180971bea138418d82e105de05dc0e88e368087367c00e8e45004234d401380c105c2138418d4033803a33fc01085e91c8a34d46e281ab2491007e09481271cda3dcc706401d802e01140e940179cea00846cf801f002e318c6cf8017003a10bc727401f803e0074727805d085e388c73e870b004234d40d48d9f0306010c01980d91fe2012440e811e80930004230846b18ce39e499685730a5d00ce0108d351b3e031c26987bd103900766cf801718ba00240198e7d004234d4024841b0352367c7118183030a1fec3f8801d227a3d2c2e58dc5055a045c32489de803b008469a80491b3e06143fd80331cfa13ac2768e6d003a1364740401d801216f471180211a6a367c35a9195096a0074706828f1b8a0ab42ed90e1022e0c3c04840338836305c010ce75000a007e72284d71b3d006e2708e80802f135c722401589aa12f47408b6b1cd9004e2e88107021a043c012804704ca31b467f8e450806034c48989dd1d321f344418839235a09fc0ae91251206242443181fd067e04ac04a400984da09ac7ee8009053603cc19e8017252201fc5c781151979002600d8017003e2e3c08a85a3001210d403d8199010e068423a8a55036604dc02640098152006c0098015025e168c00b92910c0e01fc00f8b8f022a11d423d843901be14a42c68b9b0012067406640158b46006c00f8021002a116a010cb8f022a02a423a401b802e01fc00f8021086a06a400d804b0066168c160845a8067006c00f804b23ea008422e8435002e4a44307860700fe00045c781150d12412c01982db0da637c46b28e791a66040c73d403384d63064438401b804210bc00b841f006602046c28169003610d47ef81a908324a442fd860700fe2e3c08a84770146157c3ed83a904d608040b840a39d8e33342d183f68067005c01084352522183c5c78e1d0066356406e407da3a64dc47f1404b80421174135801b002e10d47ef8d87035210bc20c85fb0c0e1ca422b8455026a4a5403e88bc8043028c08a8b8f08ea005c948860f00fe09ac34480f30036160c0a890f9086601ec04380811af638747118d5b1c2a384c6dd80dd03fe470401680b5080a012c13280bd11060e3c3f78de3024a02bc01040a3883e005a040c0172522183c000801f04d62a7c1aa8497027d005e678808104d601cc073860f00fe2e3c0518389002e3eb40a983bd1fc228947b182cb1b31028e04080e701450206307826b071a0204098860f02160ad408841318c1e09ac37c40818832181c135827680ff09ac7ee807f04da0204440935a81030204136822900fd0206136807f083e020203fc26b00fe0442081c5b1020504be08a82b6809b0134310412d87d20a0c0079356823739cc71f8d3103aa370a088c151051609b2085c0331f3900f6001803c8207079448640fd81fa384a080cec50f2103f60028d2881f30e5c19686ab201209cc58e83d081b3000c39640cd8882004c68740238f8a1b8c1e3802312464d4c45b868b1031016e387805a80eb3c84005897c80b7072c047825b21d607040c5810101f203f403a82c6807b00e4007933b254a46d2003c03d1636001c06c816e800f00f458d816f0002126c58c90eb147a2c4c01e8001163605bc24d8b190e1e2c5400380b90dc61f346628b170a0a14fc252805b202e422c2b58b1f05221cdc917892310e61d7467e868d03bd016e589803d00022c6c0b7849b16321c3c58a8cc5162e129429f8007017214140db823d0dc627cc671815f078e0854460879b104a07ec085818c800f00f458d816f0002126c58c8b13198a2c5c3878b15261232a46e4835113e628f40038b1f19da057c0db87370a0e4174603805b093900f606689f302de09ac01e829d151a1be41c68dce819b4a4458c800102de125c24d8b1b003e2c4a050c6690611015656380550209024e57f8b371f1a2cba00cc2f7179e0842007c0030072306c95290f480071f6404980030072003c9528788801f024c05080191fba003a00cc003025a1c6415d81bb0d9e1b4480187d90eda0e947c58039012601e40a98f75007e002c63380188143184c001401998f2) (ReplayFast.packedGroup 6 0x181495689f4804b436c43b88ff07721cdc19d401f8d261a3412640158dc625cc91785050d261c32009caab261243ac12484991b92004c50080f1139227d44fc90af0e1e1cdc43e89f710e6191a009d30921d612640128aab00721f8c87584990026007c10c85e90d2628fc3878a410a0e129400a8ee4804b054c6e48b2b14961c3c0a2896b1b31007e24c8013043228fc3f1870f1482057c28384a514c628bc3098ee3002b4bf493b856e8027290c59190db07720514204870f10f221f41058b2d068620b428381e1021e4bc2005d0eb047d0016002912b052e37545f68039004a0054607806101fa004c0058d5b1b76388401682c2802b00ac00f86ff004a004c00285c7181e00d45f6806f002a3fd47ff86ff015e000200ac34919ca0054112822d0b3e168c1688029016100ae00f86ff0466001200fc01f01720014607912b0572036463d401f800a00d400f9128805311642d3401f800a171c607808f05560ae4014801f005600dc7fa8c8f01b21f8c1f486da806f3bb401b401f803e3bb4026402b80520aac04780050b8e303c01580031fea00de7d28ce4805700142e38c0f040e3bb416682b11eb100a601282b9000a171c60789d101722e2409c4025a4160016002925122e20972002c025000a4bea012c025033e023c2924025804a004c00280390602480c16c82ec804b080c0648005006a0bbc179807305b2327459382d7002a3fd447c401b804a02ec00d4025803600ac01280bd05c23f642de8297009e0b849288028805700941708fd90056029405e82a924a216f46c98e471a5a390c6df80bf1c7d009601580a5211e0d4c012825d0057006c17091e8804b01a400dc2e100364d6c8b88025221e06a4015805f1b310096170801b19a6036a00dc0dd003600ac170808f1b45006e170801b24a2482c12e401b8036097417088710072002c887803713d6033402e401b9ac634c401280d10072002c1738def1ce60b849b68e3f0036100c8e08e091106222413480d31cee443c7c78d990552049c0238dc281a709a4170936d1c7e100c73985ab0d5a13846cc8f251b86034c08d40d1a1620342069c5d10c7220d2015c02b05c200e4069807322e200d410180051e6e0a5c53380df1ab6384c71092351b75037e07380df1c8e34147218dbf04f20c8470140df81be00b426a8e7f2466371a073ccc707fe002c17480df89aa35aa069c0dd0b7a029401580d305c2442c7cf40dd814a1102015c0d305c2443c7c78d530072002c90580a50056344c6c985b3082a222c402844105c24d6c1568d8f178a35fa069c0d30286036e05292fa81a7033426084d70b8e0b849b686db0d6a38f202fc2e11f1e050c066935b00be45c400589eb00b9034601c800a819b0344066807902a637242b0800309bd03466e4807902a636641658a450562021a066c5570002033400780b7000201e40a980810ac2430a066c2e10efe480c9b692fa816f27ec08f849b0081011e9808047016d031e1bc8c82817b004c7ed40ad80f207a2027c41323d202ec4d44029800203a4005869301460aa405691e9017600a469185cd1a2500a601481d50aaa371c02787571b7902b60008693015a07546ab810f004102b66918b331a19002600480ac80ab002402a4075801201d205ac00904c502be00481808153002410740a380122a5204dc0090671025e0048ac8812b002409e409180120daa043c00913a5021600489ce810300241ae407f80122682008c009002101ee00484a880ef0024182406d801205d202ec009222501360048ca480970024523404980122c02022c0091619010e0048af2808300244fe403f80122cc201dc009167d00ce0048b46804f002459c40218012036a00ed1dd1649006e17780f8802b3c5c1a4401385f60bc400d80330026003c00e85c701761b6435a86b7002a11ac013802100020d7c1c8801780122c34102849b1615005605d803b0036171c01982fb001e1b6435a86b3007e1adc89482f1002601e400e82ff05c200545cb84610002005c6c88e33098e38ba00bc009174e0e7400b403f8aa214ac5cb4033803a006c178803b05f600cc01f800101ca157c8e3804105f244a2020c00914a6294424d8346807f00cc23582fb01760cba019c033003631ec00e82ff0016171c178803b05f602ec17080e502ce002400080170eb60b6c1988f7101fe31aa00bc009002e11f41824033803602ec230846503462e5a010c0211bcd009e7018e0709963632010cded0996362a009c00f0b8e004a00ec01d265a0abc00d401f80120e1a00ec0bb05f6006c235801d1f9600ec00f85f100ee44a42b5812d055a09c430987b50d6e14b200fc0bb05f6006c235801d08823f2c2e38f37040601cc03b82b90ad604b46478ff51f4a280c044401d803600ec05d825b003a023c607807b03e2034425c401d81760a1c0d4401b81762c3a00bc1411a4100568c986d70fbe3242009cfe50db1002e73a800b1a6a00147228017097a135473683331d01002e004801700161bfc00d801d221e171c00980450dae09547d28e231b92274467d82c90001004e00b801d0b8e002c00a8e7d002645b4711870b1ce9007600580151cfa3a043818e748037032400b4013802a06ac6e28017017635a473e8e4519fe004c924400b8016006c740400b802a39f40058e45003a388c14f80170176))) (q (q (ReplayFast.packedGroup 6 0x11dc0f782ca802f001c81b83a7075a22b41024015801a02e428c853d002a01dc0908017054e055c281881b0102065404f835306fe0de400c4017802a048403b853d0e6e003405c80b7048e144446b88d31176231400b801f02ae191c7c6892f010205640d28204803f0c743208423045a128c045848c802f005409080b7048e237c43f88d30a2201dc23e853d0e6e003405c800713d20914082811d06c60b341ab805701ee005c81d8156802f23147cc84a509de1484280820d0e7d005600680b91f5a4c246548007023e0864065400d802e00346e481e90dfe48bc8758fad01960d340038549047e4ab408f86050a96061c062400d802e04843e686ff0a1e00540628537001a104c20c8417003e07a439b922f0046055c37184a51246138c2b388b50d2624546d2402380ee108c16991cf1d8a03846bd84a3016e138c4588246803f105c20981210a6e143c03b802f0dfe008c040901b036e090446b88d311aa22cc4628829003e110c01282e100522e640ed83a702860b2c5588c9902ae29dc25286c509c500a62218f712036235c45985370a1e026401581d1005213943d384a50916108c0ab402ba036235441488d3118a09040db853708fa415c0ee811f028e2ac40608157100e1294446882a805309041d381d119ba1b14274402380d60092006c017005202b40068029002e048400a80c50a6e143c03b86ff245e0a1402880b70046091c7d4815711ae056421188b324ba42d2006c02b088600a40e68017002a0314090850f005e094411587cd0dfe00b403c86d703d21cdc91780350d261a3431f863b0c6e00346598d7504420db4061400d8286095c2658fb90a66222c462800d11a6091a01ac7370a6e3b4c2b384cb124a21cc299402d805600a400b8121002a031429b802f0dfe1194072805500f21b5c0f4863f18b100ae014802f08ea03940124029802e048400a80c50a6e143c03b802f0f9a1bfc040901b036e090446b88d311aa22ec7cc88c51052007c221848f08ea03dc059866f03b60b2c55881570dc612945f084f30836084c24580a10c3e0c1a00fc1b7024214dc03b8eef0a3e055c251842319f242d405b80af2546056200ac0170242143c03b802f0f9a1bfc227801f08ea11c42a98551010207a41ba901b110a235c46a8a5f122223fc14282cb1562055c45683a70029007e03b844f01fe3dc4090850f0dfe104c20c841703920c8c5d78f4524f2020429a84a303d2406c91788d71166138a00bc7cd0dfe126c00f8077002e113c7b880ff0052104c20c841703920c8c5d78f4524f214d4251828916860a149178a4515623264597836919be138c03888af065622dc0fc4029805e01dc227847508e202cc29a85530aa202045a1823d245e033c585888514be0a145228ab1115a12d43a782f50049005e00f849b00ee005c99c8af10cde0f8c59b87cd0dfe00a4003802b13f61584016807916861cdc01a8c8515fe1b940a5929e806b007c00b903b00ed00b637f801f0936005c0148007005615844fd807726722bc40758b37010208f40db8a45207632141188afe805701dc99c8af10846473c041816b04b2292467c903b03d601b414687b500fa2bfc21b827d0bce2182014c01f093601dc00b933915e2108c59b86ff07da00a4040853f005605ac67c903b217a01f481490fd011e0e12015c3ed01d61bfc4fd8153148a26d40c781c31f9e02ac1d382bf04f62f32014c01f004a092424d86ff00560394121801f093627ec7d3887711fe1bfc1f689b50ac22cdc5a189b70e6e48bc2b386930e25005e00f80250932126c00f8077166e2cbc00b82490dfe0da40148365016e129401782e10056020429f8eef20ba24bc221892b16862c2c24783c515e23f3c7e4835315d62a4c428808f117622cc976841b0916123453b84e7156d00ae1f68b37049e014407280a70c462d0c4db8a0b245e061a014c4a50dc61bfc46488cb119e22ec429887f09e63e34976807b0426106c575886f0a021cfc57840258036015200bc0070936007c5978b37005e1f3437f8369094a0094362922f16861f7c03c8c610102005c29f83df0cd21a342b78ee4804b007c24d86ff06d2001c59786e3166e1f3401280791686248c0119353016e18fc02c8ac6804b007c24d86ff06d2001c59786e3166e1f34040853f004a2d0c014802b125e0f7c464868f24c100ae24d801f165e2cdc25286ff06d2001c0178b0b0782014c1518ee48053007c24d8b37165e1bfc1b48081004a2d0c25286e30f9a1a4c346870d0e7a245458588bf2192024c7f780b6804b14fc37187cd0dfe1d4449186d70abe4d4c6818280803f00ac87583dd005233140128dc909321bfc36b802d006a181401c8037167a2cb4521922f0dc6141486d8ee910f221d4488801e806f3724016803504921f3437f80371292292c59a86e3094a14140238f2d25c221e443e86c70d9a22ec488887309e64bb438a864702c217ac39d8cac808f0fb46e48aeb06b22e7c54c40378a6a3724016803504921bfc91781d707722904252850525c23b9c7da835323a615a4517403593f203c44e489f7123a2802016c36514822cd410c8b2c805300946e4849916562c8401485590a9628fc591891d077200ae7d680068053009424c8b2104c21814003836513e900966e484990e1e2cac7d6800721d628fc0128b230a96) (ReplayFast.packedGroup 6 0x8400180011b9207a4003800f020a18fc1db800b0889003e00380b9000237240f4800d069a08fc007922f0022004c1a9831707e2055c39b8739018a016c10240138172001c11f80011b9207a49178011069a2e7c0478485244a0c5c0ab4011800e00840008dc903d21f1c00181bf0239003e00380cb0172047c0008dc9255a07a2006d0eb0001002607685e90e16044c19a848280030014006800100ee005400780110092004c00b804b0a8a406c00488d303c62ac432088c5004e110c186401780260044024800f0dfe0034010824b0036025c02c8079012249140194009807e143c01081cd2036235c45d8f8d0dd2009c20d844f115a229c2a8800880270044024804102ba003c37f8001015e00343e78fa9080200cc03c804a802300440098087001a003c28781531b31004e008800d001e000403b80210496006c04b801300f200cc2a186cb013a40ec01f401386a631c403f4011801e000403b801b012e003481d801100960164028824f01ca001c05386230066267c0224011839a0034007850f002a000403b8021005e00fc0098027089e22b400480110aa22cea009c00f0dc6003480d88d3118a3e6446b88bb0a8a143c0108001092e01dc00d8647125e3bbc2528797088624ac279848f04260c1c021400f802a02e4009800719ce005405c8013000e22ac02080212326028c033800f0066003412580490152057412385111029004e00a80b9001e00cc010800d0002125c03b801b07da005c1dc809b075a004c02588a30082009c4db873720aa144446b88d311763e64462801f007e057c7c684a509de0f1c41180490a3a0a84280879d014625ec495820d0616010a00bc0b9002a003c019800100ee0034841887d1efa00841259273172a140c02082a7007d005600080770036025c00683a7002e001c00c83cf078a012c0228015017200f429a906700820a9c0428503007d00560068017000e1f5c1d38021002a21f497f40158036025c00c83cf009600540064019802e0e9c0068021049600cc00c80b9003a21f47be9180803b025400340198066005c00383a7000201dc0068019054e420c01f887d1efa00a402585031a4d006600b8007074e00345ca8040802f006c04b8021001a0ef41e583c90012005c05c8c9b0a22010200bc50f001900567be901a80270fb41d3800f00660ee404d809f009500462278fc3249e15448dc81c514d64652006c03b000b0004001c01300ee004407f8f71091e005c00680b9000a0dcc45288f700062e242dc861321c20222002c0150026126c03b8011091e2bc4337800d01720064597801715fe1bac0b1801d001a02e400a8013002e126c03b8011091e2bc43378aff00322cbc375816300461f94002402386a60df41a0827d00d90016397800501b21cb43768c7e803b184c036827d0682326c1114011801a02e400b801300ee005424d844f003a232446788bb0022003405c80150936004c00b8077003a232c4299339054a40ec578806d15fe03ac7c1401180460dfc1b980110125008e597882f166e008c45580c7032a0e9c57f808107c2058c11e81b70a7e04240fd402380ee2cdc01580110126229497e8e68803b003405c80150936004c00b8077089e2cdc22183ed003a26dc0098015093601dc2278b370886003405c801707da00745a190e501021f9483e86dd16150076007803d111e14d483e4017803a21f40118873002d008e00e88751f32004c00a849b00ee003405c848f00462bc4337892104f62e7457f827d1526023c03a40178026005c0408015093601dc221844f166e14fc0158a888047005424d8013001a02e400b8a4513f6007443a8f9910f222ec1a1887d0102001c12483dd127624f403b848f15e219bc075892100322cbc008815f0626298c0e792f103fa0d5c03280631f5606c492d401d8026005c04080150936001c00680b921b642cc5a183a7001d005e009800d0172005424d800700ee00bc24c8017091e2bc4012802905c2094c0728b4308ee11d429a85530832105c59b87370056008c28e81b9161624ac1e1801d1f9e0d4c5938f7a804719bc01788cb119e214c43f8fc9124249b415f827b06a60d3c7ac4017801a02e400980150936008c0148af100ee113c59b801704a62d0c39b89b70886001c124802b0a3a232c467885310fe3f248ad926d215e0afc58583531ef60e9c1cd90868057128c2528641165d00a60c9824f00a202d497d40238026005424d8077089e2cdc00b825316861cdc4db84530886001c124886f2672106c59784a50a3a232446788bb10fe49b4857802306a60e9c0184023965e27ec0088d96802f004c00a849b00ee113c59b80070492015403c8b43136e1cdc1ca4013802a003405c8fad0026001a00ac00d017200e400a81e91b92000c3ec803d00ee0484927855d0fa60314040801702ae0c74153930d02b602dc1a98400802f372409085031536235c46988bb118a3e340de8159155a047a00ac00d017200540628aab002a031400680b900ee113c00b8019863a08b48604017802a031403b81210a86113c0ab8503002e006410288a3110a22b404084b5074e0ef4693874f00aa235415f863f10960baa00cc015018a048403b844f219e150c0ab8503002e03dc3e38751001a02e401c8217020a053c04082411a4e0ecc0da88d5041220a40598ea101c6)) (q (ReplayFast.packedGroup 4 0x3c37f800b049200046e480030012280459a80470e1e2cac336909d09063ef42f4841b23f62a62004c003001e1f44006800b04920fb40008dc9002200243658a410c0a06fc38785350a9628bc51f8a43173e19b439b81d704de035a004d0db10ee23fc1dc80010c0a152c0e3800b21b621ec482887711fe0ee400186ff0002372436b8b2d245e0cec3878edd05320024591401180061bfc0008dc90dae003400589c901e21b2c2a481d71dbe152c4fc400f8dc61bfc00680011b92003c01980410096141448b891900922bac5cf80a2801f002c007926d10f2244400886e30a0a4a7a008c00b001e49b443c89111176000c27587d1000237245008505172629842f48a99173e1aa420d91fa801f1bfc0008dc9001e011c500400f8dfe000c0008dc90dae48bc2828edc80170004005800f1952032a007c00b00023eb4003800f0fc637240f4821924e20312007c00100161f8c80b811e801700048758001001637240f485490195002e000800b1f96004405c80130002002c6e481e9002e0dc400d811f020a003c1de80cb040a1ce40da808c8023002c0008fff002a000400587eb00220e2200ac0b9001600540008dc9002e0dec00d8105001e0d6a00bc00b1ffe000200ac00106de3ffa009c00b1d3e0002008d0170001003e86980008017) (q (ReplayFast.packedGroup 2 0x4cb495680b8801321f441683b90a82021c77840038002372400180b90fc6002480b8a008013000400180b90fc600340058dc90012272407890db10fa20b4439932d24e214d44fc873703ae3bc4266849e80134c240004003801a002c12480011b921bfc00180330082012c91785490772061c06a80268007) (ReplayFast.packedGroup 1 0xc0038fad0001000e002800300023724019800d21b6012a001c001001a012c6e48033000605e400480270a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31397 : (runProg 6 (evenMask 217) (s31397,get4 s31397 0) p31397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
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
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,(R (R Z4978 u26 26) u90 90),Z722,Z722⟩,⟨(R Z1657 u88 88),Z6140,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2682,(R (R Z7490 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨Z179,Z3620,Z179,Z179⟩,⟨Z941,Z5192,Z941,Z941⟩,⟨Z2001,Z6456,Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R (R Z7566 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1126 u88 88),(R (R Z5518 u26 26) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2241,Z6696,Z2241,Z2241⟩,Z3079⟩,⟨⟨Z577,Z4797,Z577,Z577⟩,⟨Z1440,Z5752,Z1440,Z1440⟩,⟨(R (R Z2501 u104 104) u108 108),Z7057,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3223⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3434,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z745 79),Z5042,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R Z6276 u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5245,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6540,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7677,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3875,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R (R Z5560 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z6747,Z2318,Z2318⟩,Z3110⟩,⟨⟨Z608,Z4848,Z608,Z608⟩,⟨Z1496,Z5855,Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z762 15),(R (R Z5109 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z6358 u24 24) u88 88),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2774 u38 38),(R (R Z7527 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3724,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1025,(R (R Z5332 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u42 Z2140 42),Z6588,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2958 113),Z7731,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R (R Z4411 u26 26) u90 90),Z455,Z455⟩,⟨Z1366,(R (R Z5582 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2358,Z6835,Z2358,Z2358⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z648 79),Z4899,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,Z6000,Z1530,Z1530⟩,⟨(R u113 Z2573 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨(R u79 Z794 79),Z5166,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1957 102),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1076,Z5371,Z1076,Z1076⟩,⟨(R u42 Z2156 42),(R Z6646 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3023 63),(R Z7831 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4757,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1411,Z5694,Z1411,Z1411⟩,⟨Z2401,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2401,Z2401⟩,Z3200⟩,⟨⟨Z696,Z4933,Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6076 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7391 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z730 15),Z4989,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6151 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2686,(R (R (R Z7496 u24 24) u88 88) u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u100 Z183 100),Z3639,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z951,(R (R Z5222 u26 26) u90 90),Z951,Z951⟩,⟨Z2022,(R Z6476 u108 108),Z2022,Z2022⟩,⟨Z2859,(R Z7638 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z357,Z3831,Z357,Z357⟩,⟨(R Z1154 u24 24),(R (R Z5526 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,Z6712,Z2248,Z2248⟩,Z3089⟩,⟨⟨Z585,(R (R Z4814 u26 26) u90 90),Z585,Z585⟩,⟨(R Z1444 u90 90),Z5826,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2505 u104 104) u108 108),Z7067,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3227⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z749 79),Z5052,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),(R (R Z6296 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3692,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z998 82),Z5290,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2121,(R Z6551 u108 108),Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z7696,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z5564 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2330,(R (R Z6794 u24 24) u88 88),Z2330,Z2330⟩,Z3119⟩,⟨⟨(R Z615 u108 108),Z4856,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1502,Z5859,Z1502,Z1502⟩,⟨Z2541,Z7117,Z2541,Z2541⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z766 15),(R (R Z5113 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R (R Z6364 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z275,Z3737,Z275,Z275⟩,⟨Z1052,(R (R Z5337 u26 26) u90 90),Z1052,Z1052⟩,⟨(R u42 Z2144 42),Z6607,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2971 42),Z7758,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4417 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1388,(R (R Z5586 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u42 Z2367 42),Z6873,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z4907 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1540,(R Z6011 u108 108),Z1540,Z1540⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7343,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3585,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5170,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,(R (R (R Z7552 u24 24) u88 88) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨Z1096,Z5414,Z1096,Z1096⟩,⟨(R u42 Z2162 42),(R Z6656 u108 108),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u63 Z3036 63),(R Z7848 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4765,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1415 u26 26),Z5726,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6957 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3208⟩,⟨⟨Z704,Z4948,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z7403 u24 24) u88 88),Z2647,Z2647⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z734 15),Z5007,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2692 100),(R (R Z7501 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z188,Z3645,Z188,Z188⟩,⟨(R Z966 u81 81),(R (R Z5230 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2028 u104 104),Z6496,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,Z7642,Z2870,Z2870⟩⟩,⟨⟨(R Z377 u24 24),Z3860,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1171,(R (R Z5531 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u42 Z2255 42),Z6732,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3094⟩,⟨⟨Z590,(R (R Z4821 u26 26) u90 90),Z590,Z590⟩,⟨Z1452,Z5830,Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z5071,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),(R Z6331 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1005,Z5303,Z1005,Z1005⟩,⟨(R Z2130 u106 106),Z6564,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R Z7714 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5574 u26 26) u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2345,(R (R (R Z6801 u24 24) u88 88) u108 108),Z2345,Z2345⟩,(R Z3123 u108 108)⟩,⟨⟨(R u15 Z619 15),Z4881,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,Z5867,Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z7127,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),Z5134,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),(R (R Z7538 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3756,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1059,Z5341,Z1059,Z1059⟩,⟨(R u42 Z2148 42),Z6615,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3002,Z7767,Z3002,Z3002⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4737 u26 26) u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R Z6877 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3177⟩,⟨⟨Z688,Z4913,Z688,Z688⟩,⟨(R Z1547 u90 90),Z6024,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2598 49),Z7356,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3595,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5181,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6395 u24 24) u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2824 63),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3799,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 Z1108 82),(R (R Z5427 u26 26) u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2211,Z6668,Z2211,Z2211⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z555 79),Z4773,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1426,Z5730,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6988,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3214⟩,⟨⟨Z711,(R (R Z4967 u26 26) u90 90),Z711,Z711⟩,⟨Z1629,Z6100,Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R (R Z7407 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z741 15),Z5011,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6246,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2705 49),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3665,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z978,(R (R Z5234 u26 26) u90 90),Z978,Z978⟩,⟨Z2040,Z6528,Z2040,Z2040⟩,⟨Z2886,(R (R Z7668 u104 104) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1179 u88 88),(R (R Z5538 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,Z3099⟩,⟨⟨Z599,(R (R Z4825 u26 26) u90 90),Z599,Z599⟩,⟨Z1481,Z5835,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3239 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,(R (R Z5102 u26 26) u90 90),Z758,Z758⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6348,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2757,(R (R Z7521 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z258,Z3718,Z258,Z258⟩,⟨(R u82 Z1012 82),Z5310,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2135,Z6580,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z7726 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4380 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5578 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2351,Z6812,Z2351,Z2351⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z634 15),Z4892,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5960,Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R Z7165 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z790 79),Z5144,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1907 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2792,(R (R Z7544 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z287,Z3761,Z287,Z287⟩,⟨(R Z1071 u81 81),Z5362,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u42 Z2152 42),Z6628,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7819 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4747,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1401,Z5650,Z1401,Z1401⟩,⟨(R u102 Z2389 102),(R (R Z6932 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3196⟩,⟨⟨Z692,(R (R Z4923 u26 26) u90 90),Z692,Z692⟩,⟨(R Z1551 u90 90),Z6056,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2623 113),(R Z7363 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨Z175,Z3616,Z175,Z175⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5187,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u102 Z1975 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2840 127),(R (R Z7562 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1112,Z5499,Z1112,Z1112⟩,⟨(R Z2236 u108 108),(R Z6679 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3061 127)⟩,⟨⟨Z565,Z4787,Z565,Z565⟩,⟨Z1430,Z5748,Z1430,Z1430⟩,⟨Z2477,(R Z7022 u108 108),Z2477,Z2477⟩,Z3219⟩,⟨⟨Z718,(R (R Z4974 u26 26) u90 90),Z718,Z718⟩,⟨(R Z1653 u88 88),Z6120,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2678,(R Z7416 u104 104),Z2678,Z2678⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z723,Z4980,Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2683 100),(R (R Z7491 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3632,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z948,(R (R Z5194 u26 26) u90 90),Z948,Z948⟩,⟨Z2002,(R Z6468 u104 104),Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z7584,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3828,Z349,Z349⟩,⟨Z1129,(R (R Z5519 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u42 Z2243 42),Z6697,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3085⟩,⟨⟨Z579,Z4798,Z579,Z579⟩,⟨(R Z1441 u90 90),Z5823,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z7058,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3224⟩⟩,⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨(R u79 Z746 79),Z5043,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),Z6280,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5260,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2083,(R Z6544 u104 104),Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7680 u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3876,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R (R Z5561 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R (R Z6765 u24 24) u88 88),Z2319,Z2319⟩,Z3112⟩,⟨⟨Z612,Z4851,Z612,Z612⟩,⟨Z1497,Z5856,Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z7107,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3517,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z763 15),(R (R Z5110 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z6360 u24 24) u88 88),Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R (R Z7528 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3729,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1046,(R (R Z5334 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u42 Z2141 42),Z6594,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2961,(R Z7748 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z459,(R (R Z4413 u26 26) u90 90),Z459,Z459⟩,⟨Z1369,(R (R Z5583 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u42 Z2360 42),Z6842,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z656 79),Z4900,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,(R Z6004 u104 104),Z1534,Z1534⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3264⟩⟩,⟨⟨⟨Z146,Z3575,Z146,Z146⟩,⟨Z810,Z5167,Z810,Z810⟩,⟨(R u102 Z1958 102),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2798 102),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3767,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1084,Z5372,Z1084,Z1084⟩,⟨(R u42 Z2157 42),(R Z6648 u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u63 Z3024 63),(R Z7834 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4760,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z5700,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3201⟩,⟨⟨Z697,Z4935,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6079,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z731 15),Z4991,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6152 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2687 100),(R (R Z7497 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3641,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z961,(R (R Z5223 u26 26) u90 90),Z961,Z961⟩,⟨(R Z2024 u104 104),Z6488,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z7639,Z2860,Z2860⟩⟩,⟨⟨Z360,Z3832,Z360,Z360⟩,⟨Z1155,(R (R Z5528 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2249,Z6715,Z2249,Z2249⟩,Z3091⟩,⟨⟨Z586,(R (R Z4815 u26 26) u90 90),Z586,Z586⟩,⟨Z1445,Z5827,Z1445,Z1445⟩,⟨(R u49 Z2509 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3228⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z750 79),Z5053,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z6312,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3694,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z999 82),Z5298,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2122,(R Z6552 u108 108),Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z7700 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3881,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1280,(R (R Z5565 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2342,(R (R Z6795 u24 24) u88 88),Z2342,Z2342⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z616 u108 108),Z4857,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1503,Z5863,Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z7118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z767 15),(R (R Z5114 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),(R (R Z6366 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R (R Z7533 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z277 102),Z3738,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1053,(R (R Z5338 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u42 Z2145 42),Z6608,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2977 42),(R Z7762 u108 108),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z486,Z4637,Z486,Z486⟩,⟨Z1389,Z5600,Z1389,Z1389⟩,⟨(R u102 Z2376 102),(R Z6874 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z660 79),Z4908,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1541,(R Z6012 u108 108),Z1541,Z1541⟩,⟨Z2594,(R Z7348 u108 108),Z2594,Z2594⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3586,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z902 82),Z5178,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u102 Z1968 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2811 63),(R (R Z7553 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5417,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2189,Z6659,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7851,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4767,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1418 u26 26),Z5727,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6958 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3209⟩,⟨⟨Z708,Z4949,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6087,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2652,Z2652⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z5008,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z6168,Z1712,Z1712⟩,⟨(R u100 Z2693 100),(R (R Z7502 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨(R Z967 u81 81),(R (R Z5231 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,Z6504,Z2029,Z2029⟩,⟨Z2871,Z7646,Z2871,Z2871⟩⟩,⟨⟨(R Z378 u24 24),Z3861,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1174,(R (R Z5534 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u42 Z2258 42),(R (R Z6734 u24 24) u88 88),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3095⟩,⟨⟨Z591,(R (R Z4822 u26 26) u90 90),Z591,Z591⟩,⟨Z1470,Z5831,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),(R (R Z5074 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),(R Z6332 u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2750,(R (R Z7518 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1006,Z5305,Z1006,Z1006⟩,⟨(R Z2131 u106 106),Z6565,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),(R Z7723 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5575 u26 26) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R (R Z6802 u24 24) u88 88),Z2347,Z2347⟩,Z3124⟩,⟨⟨(R u15 Z620 15),Z4882,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,Z5869,Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z7131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z787 79),Z5135,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2789 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,⟨Z1063,Z5344,Z1063,Z1063⟩,⟨(R u42 Z2149 42),Z6616,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z3012 u106 106),Z7768,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4738,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1394,Z5630,Z1394,Z1394⟩,⟨(R u102 Z2383 102),(R (R Z6887 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3182⟩,⟨⟨Z689,Z4918,Z689,Z689⟩,⟨(R Z1548 u90 90),Z6040,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2610 49),(R Z7357 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5183,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6396 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3800,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1109 82),(R (R Z5428 u26 26) u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2212,Z6672,Z2212,Z2212⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z556 79),Z4778,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,Z5738,Z1427,Z1427⟩,⟨Z2465,Z6990,Z2465,Z2465⟩,Z3215⟩,⟨⟨Z714,(R (R Z4968 u26 26) u90 90),Z714,Z714⟩,⟨(R Z1630 u24 24),Z6108,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),(R (R Z7408 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z5030,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6256,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3668,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z979,Z5236,Z979,Z979⟩,⟨Z2050,Z6532,Z2050,Z2050⟩,⟨(R Z2906 u104 104),(R Z7670 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z401 u104 104),Z3868,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1180 u88 88),(R (R Z5539 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,Z6742,Z2300,Z2300⟩,Z3101⟩,⟨⟨Z602,Z4827,Z602,Z602⟩,⟨Z1482,Z5836,Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3240 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3500,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z759 15),(R (R Z5103 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6350 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2764,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z259,Z3719,Z259,Z259⟩,⟨Z1016,Z5312,Z1016,Z1016⟩,⟨(R u42 Z2137 42),(R Z6583 u108 108),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2953 113),Z7727,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4405 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R (R Z5579 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2352,(R Z6813 u108 108),Z2352,Z2352⟩,(R u63 Z3138 63)⟩,⟨⟨(R u79 Z645 79),Z4894,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R (R Z5974 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2570 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z791 79),Z5145,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R (R Z6378 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u102 Z2793 102),(R (R Z7545 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1072 u81 81),Z5365,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u42 Z2153 42),(R Z6632 u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7824 u104 104) u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z512,Z4749,Z512,Z512⟩,⟨Z1402,Z5659,Z1402,Z1402⟩,⟨Z2390,(R (R Z6947 u24 24) u88 88),Z2390,Z2390⟩,Z3197⟩,⟨⟨Z693,Z4924,Z693,Z693⟩,⟨(R Z1552 u90 90),Z6064,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2624 113),(R Z7365 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3617,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z917,Z5188,Z917,Z917⟩,⟨(R (R u102 Z1976 102) u104 104),Z6412,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z7563 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3816,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 Z1119 82),(R (R Z5509 u26 26) u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z2237 u108 108),(R Z6684 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3062 127)⟩,⟨⟨Z567,Z4788,Z567,Z567⟩,⟨Z1437,Z5749,Z1437,Z1437⟩,⟨Z2478,(R Z7027 u108 108),Z2478,Z2478⟩,Z3220⟩,⟨⟨Z719,(R (R Z4975 u26 26) u90 90),Z719,Z719⟩,⟨(R Z1654 u88 88),Z6131,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2679 100),(R Z7439 u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z726 15),Z4987,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2684,Z2684⟩⟩,⟨⟨Z181,Z3633,Z181,Z181⟩,⟨Z949,Z5206,Z949,Z949⟩,⟨Z2015,Z6472,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R Z7614 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨(R Z1151 u24 24),(R (R Z5520 u26 26) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2245 42),Z6700,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3086⟩,⟨⟨Z580,(R (R Z4799 u26 26) u90 90),Z580,Z580⟩,⟨(R Z1442 u90 90),Z5824,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2503 u108 108),Z7062,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3225⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),Z5045,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z6292,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z5264,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u42 Z2084 42),Z6547,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7681 u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨Z1273,(R (R Z5562 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2326,Z6768,Z2326,Z2326⟩,Z3115⟩,⟨⟨(R Z613 u108 108),Z4853,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1499,Z5857,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z7108,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z764 15),(R (R Z5111 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R (R Z6362 u24 24) u88 88),Z1885,Z1885⟩,⟨(R Z2777 u38 38),(R (R Z7529 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1048,(R (R Z5335 u26 26) u90 90),Z1048,Z1048⟩,⟨(R u42 Z2142 42),Z6596,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2965,(R Z7754 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4415 u26 26) u90 90),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1375,(R (R Z5584 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u42 Z2361 42),Z6847,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,Z6007,Z1535,Z1535⟩,⟨(R u113 Z2575 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨Z152,Z3578,Z152,Z152⟩,⟨(R u49 (R u1 Z827 1) 49),Z5168,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3769,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1085,Z5394,Z1085,Z1085⟩,⟨(R u42 Z2158 42),(R Z6652 u104 104),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u63 Z3025 63),(R Z7835 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4763,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6955 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3202⟩,⟨⟨Z702,(R (R Z4938 u26 26) u90 90),Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6080,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),Z5001,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,(R (R Z7499 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u100 Z186 100),Z3642,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z964 u81 81),(R (R Z5224 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2025 u104 104),Z6492,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2862,Z7640,Z2862,Z2862⟩⟩,⟨⟨Z364,Z3854,Z364,Z364⟩,⟨Z1167,(R (R Z5529 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2252,(R (R Z6717 u24 24) u88 88),Z2252,Z2252⟩,Z3092⟩,⟨⟨Z587,(R (R Z4818 u26 26) u90 90),Z587,Z587⟩,⟨(R Z1446 u90 90),Z5828,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),Z5054,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6320,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3696,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1000 82),Z5299,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2125,Z6555,Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R Z7707 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5572 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2343,(R (R Z6796 u24 24) u88 88),Z2343,Z2343⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z617 u108 108),Z4858,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1504,Z5864,Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z7123 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u15 Z768 15),Z5125,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R (R Z6368 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z281,Z3739,Z281,Z281⟩,⟨Z1057,(R (R Z5339 u26 26) u90 90),Z1057,Z1057⟩,⟨(R u42 Z2146 42),(R Z6611 u108 108),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2979 42),Z7764,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z496,Z4721,Z496,Z496⟩,⟨Z1390,Z5604,Z1390,Z1390⟩,⟨Z2377,(R Z6875 u108 108),Z2377,Z2377⟩,(R u127 Z3165 127)⟩,⟨⟨Z671,Z4909,Z671,Z671⟩,⟨Z1542,Z6015,Z1542,Z1542⟩,⟨(R u49 Z2596 49),Z7349,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3589,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z903 82),Z5179,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u102 Z1969 102),(R (R Z6393 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2814 63),(R (R Z7555 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5418 u26 26) u90 90),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2191,Z6660,Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z7852,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4770 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1420 u26 26),Z5728,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6977 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3210⟩,⟨⟨Z709,(R (R Z4952 u26 26) u90 90),Z709,Z709⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨Z2665,(R (R Z7405 u24 24) u88 88),Z2665,Z2665⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z737 15),Z5009,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6238 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2695,(R (R Z7503 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z199 1),Z3661,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z969 u81 81),(R (R Z5232 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2038,Z6512,Z2038,Z2038⟩,⟨(R Z2883 u24 24),(R Z7647 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3863,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1176 u88 88),(R (R Z5536 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2261,Z6736,Z2261,Z2261⟩,Z3096⟩,⟨⟨Z593,(R (R Z4823 u26 26) u90 90),Z593,Z593⟩,⟨Z1471,Z5833,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3465,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z755 79),Z5086,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1860 100),Z6336,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2753,(R (R Z7519 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z249,Z3713,Z249,Z249⟩,⟨(R u82 Z1010 82),Z5307,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2133 u106 106),Z6568,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7724 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3993 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1287 u81 81),(R (R Z5576 u26 26) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,(R (R Z6804 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z621 15),Z4890,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,Z5870,Z1514,Z1514⟩,⟨(R u49 Z2549 49),Z7133,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),Z5137,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z285,Z3759,Z285,Z285⟩,⟨Z1064,Z5348,Z1064,Z1064⟩,⟨(R u42 Z2150 42),Z6622,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3013 u90 90),(R Z7788 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4740,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1399,Z5643,Z1399,Z1399⟩,⟨Z2384,Z6900,Z2384,Z2384⟩,Z3194⟩,⟨⟨Z690,Z4919,Z690,Z690⟩,⟨(R Z1549 u90 90),(R (R Z6046 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2621 113),Z7360,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨Z173,Z3614,Z173,Z173⟩,⟨(R u82 (R Z913 u81 81) 82),Z5184,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6398 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3810,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1110,(R (R Z5429 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2214,(R Z6675 u108 108),Z2214,Z2214⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z557 79),Z4782,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1428,Z5739,Z1428,Z1428⟩,⟨Z2475,Z7000,Z2475,Z2475⟩,Z3216⟩,⟨⟨Z715,(R (R Z4971 u26 26) u90 90),Z715,Z715⟩,⟨(R Z1631 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u36 36),(R (R Z7409 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),Z5031,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),Z6260,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z980,Z5239,Z980,Z980⟩,⟨(R (R Z2051 u36 36) u38 38),Z6535,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R Z7672 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3873,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1235,(R (R Z5540 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2316,(R Z6743 u108 108),Z2316,Z2316⟩,Z3106⟩,⟨⟨Z603,Z4836,Z603,Z603⟩,⟨Z1494,Z5853,Z1494,Z1494⟩,⟨(R u113 Z2528 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z760 15),(R (R Z5104 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6354 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2766,(R (R Z7525 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z261,Z3721,Z261,Z261⟩,⟨(R Z1021 u88 88),(R (R Z5328 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2138 42),(R Z6584 u108 108),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2955 113),Z7728,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4407 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1361,(R (R Z5580 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u42 Z2354 42),Z6829,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z646 79),Z4895,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1528,(R (R Z5976 u24 24) u88 88),Z1528,Z1528⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7309 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z792 79),Z5146,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1955 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2794,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1074 u81 81),Z5369,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u42 Z2154 42),(R (R Z6636 u104 104) u108 108),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7826 u104 104) u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4754 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨(R u102 Z2394 102),(R (R Z6948 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3198⟩,⟨⟨Z694,Z4926,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6068,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7389 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3618,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z922,Z5189,Z922,Z922⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R (R Z7564 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3817,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1120 82),(R (R Z5510 u26 26) u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z2238 u108 108),(R Z6685 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨Z569,Z4795,Z569,Z569⟩,⟨Z1438,Z5750,Z1438,Z1438⟩,⟨Z2479,Z7032,Z2479,Z2479⟩,Z3221⟩,⟨⟨Z720,(R (R Z4976 u26 26) u90 90),Z720,Z720⟩,⟨Z1655,Z6132,Z1655,Z1655⟩,⟨Z2680,(R Z7470 u104 104),Z2680,Z2680⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z727 15),Z4988,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6149 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2685 100),(R (R Z7495 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3635,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z950,(R (R Z5208 u26 26) u90 90),Z950,Z950⟩,⟨Z2016,(R Z6474 u108 108),Z2016,Z2016⟩,⟨Z2855,Z7633,Z2855,Z2855⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨(R Z1153 u24 24),(R (R Z5521 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2246 42),Z6702,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3087⟩,⟨⟨Z581,(R (R Z4813 u26 26) u90 90),Z581,Z581⟩,⟨(R Z1443 u90 90),Z5825,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2504 u104 104),(R Z7063 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3226⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),Z5047,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),(R (R Z6294 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5266,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u42 Z2093 42),Z6548,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z2912,(R Z7692 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R (R Z5563 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2329,(R (R Z6779 u24 24) u88 88),Z2329,Z2329⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z614 u108 108),Z4855,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1500,Z5858,Z1500,Z1500⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7112,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),(R (R Z5112 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),(R (R Z6363 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7530 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3735,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1051,(R (R Z5336 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u42 Z2143 42),Z6600,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2968 42),Z7755,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z4416 u26 26) u90 90),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1376,(R (R Z5585 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2364,(R Z6869 u108 108),Z2364,Z2364⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z6008,Z1536,Z1536⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7319 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z158,Z3581,Z158,Z158⟩,⟨(R u49 (R u1 Z830 1) 49),Z5169,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1960 102),(R (R Z6388 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2801,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z294,Z3773,Z294,Z294⟩,⟨Z1086,Z5412,Z1086,Z1086⟩,⟨(R u42 Z2159 42),(R Z6655 u108 108),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3035 63),(R Z7836 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4764,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,Z5706,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6956 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3203⟩,⟨⟨Z703,Z4944,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z7401 u24 24) u88 88),Z2645,Z2645⟩,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z733 15),Z5006,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2690 100),(R (R Z7500 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3644,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z965 u81 81),(R (R Z5227 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2027 u104 104),Z6495,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2865,Z7641,Z2865,Z2865⟩⟩,⟨⟨Z366,Z3858,Z366,Z366⟩,⟨Z1168,(R (R Z5530 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u42 Z2254 42),Z6729,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3093⟩,⟨⟨Z588,(R (R Z4820 u26 26) u90 90),Z588,Z588⟩,⟨Z1447,Z5829,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z752 79),(R (R Z5059 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),Z6328,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1004,Z5301,Z1004,Z1004⟩,⟨Z2128,Z6556,Z2128,Z2128⟩,⟨(R u49 Z2932 49),(R (R Z7713 u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5573 u26 26) u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2344,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2344,Z2344⟩,(R Z3122 u108 108)⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨Z1508,Z5865,Z1508,Z1508⟩,⟨(R u49 Z2544 49),Z7126,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z785 79),Z5127,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1899 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2783,(R (R Z7537 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u102 Z282 102),Z3741,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1058,Z5340,Z1058,Z1058⟩,⟨(R u42 Z2147 42),(R Z6612 u108 108),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2992,Z7766,Z2992,Z2992⟩⟩,⟨⟨(R Z506 u90 90),Z4733,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1392,Z5605,Z1392,Z1392⟩,⟨Z2378,(R Z6876 u108 108),Z2378,Z2378⟩,(R u127 Z3166 127)⟩,⟨⟨Z682,Z4910,Z682,Z682⟩,⟨Z1546,Z6016,Z1546,Z1546⟩,⟨(R u49 Z2597 49),Z7352,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3591,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z906 82),Z5180,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1970 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),(R (R Z7556 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3795,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u82 Z1107 82),(R (R Z5420 u26 26) u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2210,Z6663,Z2210,Z2210⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z551 79),Z4771,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,Z5729,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6987 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3212⟩,⟨⟨Z710,(R (R Z4966 u26 26) u90 90),Z710,Z710⟩,⟨(R Z1628 u24 24),Z6096,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2668 u36 36),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z738 15),Z5010,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6240 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2700,(R (R Z7504 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3663,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z970,(R (R Z5233 u26 26) u90 90),Z970,Z970⟩,⟨Z2039,Z6520,Z2039,Z2039⟩,⟨(R Z2884 u24 24),Z7651,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨(R Z1177 u88 88),(R (R Z5537 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2267 u36 36),Z6737,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3097⟩,⟨⟨Z594,(R (R Z4824 u26 26) u90 90),Z594,Z594⟩,⟨Z1478,Z5834,Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z757 79),(R (R Z5088 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6342,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2755,(R (R Z7520 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z250,Z3716,Z250,Z250⟩,⟨(R u82 Z1011 82),Z5308,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2134 u106 106),Z6571,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R Z7725 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3995 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5577 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u42 Z2349 42),(R (R Z6805 u24 24) u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z622 15),Z4891,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,Z5872,Z1515,Z1515⟩,⟨(R u113 Z2568 113),Z7159,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),Z5140,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),(R (R Z7542 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3760,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1070 u81 81),Z5352,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u42 Z2151 42),Z6624,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7799 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4745,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1400,Z5648,Z1400,Z1400⟩,⟨(R u102 Z2388 102),(R (R Z6918 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3195⟩,⟨⟨Z691,Z4920,Z691,Z691⟩,⟨Z1550,(R (R Z6048 u24 24) u88 88),Z1550,Z1550⟩,⟨(R u113 Z2622 113),Z7361,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3615,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5186,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6399 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3811,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1111,(R (R Z5430 u26 26) u90 90),Z1111,Z1111⟩,⟨Z2230,(R Z6676 u108 108),Z2230,Z2230⟩,(R u127 Z3057 127)⟩,⟨⟨Z562,(R (R Z4785 u26 26) u90 90),Z562,Z562⟩,⟨Z1429,Z5747,Z1429,Z1429⟩,⟨Z2476,(R Z7018 u104 104),Z2476,Z2476⟩,Z3218⟩,⟨⟨Z716,(R (R Z4973 u26 26) u90 90),Z716,Z716⟩,⟨Z1644,(R (R Z6116 u24 24) u88 88),Z1644,Z1644⟩,⟨(R Z2673 u36 36),(R (R Z7410 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z5033,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z6272,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z990,Z5243,Z990,Z990⟩,⟨(R (R Z2052 u36 36) u38 38),Z6536,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7673 u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3874,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),(R (R Z5541 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2317,Z6746,Z2317,Z2317⟩,Z3108⟩,⟨⟨Z605,Z4838,Z605,Z605⟩,⟨Z1495,Z5854,Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3242 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3508,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z761 15),(R (R Z5107 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z6356 u24 24) u88 88),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2768,(R (R (R Z7526 u24 24) u88 88) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z269 u38 38),Z3722,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1023,(R (R Z5329 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u42 Z2139 42),Z6587,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2956 113),Z7729,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4409 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5581 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u42 Z2355 42),(R Z6834 u108 108),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z647 79),Z4897,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,Z5992,Z1529,Z1529⟩,⟨(R u113 Z2572 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3262 127)⟩⟩,⟨⟨⟨Z139,Z3561,Z139,Z139⟩,⟨(R u79 Z793 79),Z5147,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1956 102),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨(R Z1075 u81 81),Z5370,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2155 42),(R Z6640 u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3019 63),(R Z7829 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4756,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R Z2397 u106 106),(R (R Z6949 u24 24) u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3199⟩,⟨⟨Z695,Z4931,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6072,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7390 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z178,Z3619,Z178,Z178⟩,⟨Z940,Z5191,Z940,Z940⟩,⟨Z1978,Z6451,Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R (R Z7565 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z1121 82),(R (R Z5517 u26 26) u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2240 u108 108),(R Z6688 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3071⟩,⟨⟨Z576,Z4796,Z576,Z576⟩,⟨Z1439,Z5751,Z1439,Z1439⟩,⟨Z2496,(R (R Z7054 u24 24) u88 88),Z2496,Z2496⟩,Z3222⟩,⟨⟨Z721,(R (R Z4977 u26 26) u90 90),Z721,Z721⟩,⟨(R Z1656 u88 88),Z6136,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2681 100),(R (R Z7489 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31397 ok31397)
