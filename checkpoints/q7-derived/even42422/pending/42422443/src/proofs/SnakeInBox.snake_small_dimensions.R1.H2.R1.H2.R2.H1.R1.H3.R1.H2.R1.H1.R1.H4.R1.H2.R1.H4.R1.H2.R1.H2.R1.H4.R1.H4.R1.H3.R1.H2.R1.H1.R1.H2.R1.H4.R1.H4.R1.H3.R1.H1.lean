import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s36714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 882796791798988838) (lf 57349)) (node (lf 1941645) (lf 9298086840443081441308) (lf 1098999263142838352) (lf 1941645)) (node (lf 120410819158163) (lf 1004413777510744084) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 7453286321284087955464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 9664004112) (lf 1098976173398310960) (lf 1171471)) (node (lf 1499191) (lf 8265069182209072152622) (lf 1499191) (lf 1499191)) (node (lf 189124053745748) (lf 6375997488) (lf 189124053745748) (lf 189124053745748)) (node (lf 2072701) (lf 6789149493632830849036) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 8855401004873196158992) (lf 9002857882564526833714) (lf 14429642887)) (node (lf 1564735) (lf 8043735292514105196622) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095471648) (lf 891820491177246788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 1062926485121794060) (lf 17249018097) (lf 17249018097))) (node (node (lf 1318945) (lf 119859653066816) (lf 7453367414664683094076) (lf 1318945)) (node (lf 1053962173398212802) (lf 1004411577682149384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 1044957723861254236) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 8117414150532183326740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3375473) (lf 882798990016774186) (lf 872488965)) (node (lf 1071961176664227982) (lf 837765192095219752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 105014500917286) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 7231970428395444469768) (lf 16980549845) (lf 16980549845))) (node (node (lf 44531361882121) (lf 7084252365015470014480) (lf 990895278289027120) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 9298239972726016966702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 860288695843356722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 909804095509233676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944730714125) (lf 113260167282716) (lf 1044932977064804402) (lf 15944730714125)) (node (lf 1153027620231151800) (lf 9298239990318203011150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1062957271447494724) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 8560036929110215540756) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 136353669906516) (lf 8117477222917199183932) (lf 417827)) (node (lf 7315529797) (lf 860280996711710732) (lf 7315529797) (lf 7315529797)) (node (lf 7584211023) (lf 6936606350433440595976) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 8707773011286746021908) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 7305757423382114566186) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 1008911876090232872) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510330785989) (lf 1004423674323501094) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 7748542312855034740744) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1134986279256391696) (lf 111056043720752) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 860290895269298232) (lf 8389369941) (lf 8389369941)) (node (lf 115457138689183988937637950) (lf 6936804511016068513804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 15033172008) (lf 8117414170323392626744) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 9298167937122211463254) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 1098987168514957382) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 882786895388868628) (lf 3375389) (lf 3375389))) (node (node (lf 31339370061863) (lf 783712100156768284) (lf 8707755023276515573828) (lf 31339370061863)) (node (lf 100949364644899552838074382) (lf 909804096918732812) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 9002677715489687502856) (lf 62129722695729) (lf 62129722695729)) (node (lf 3375437) (lf 7231889380094826070054) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10403029131) (lf 13087719478) (lf 1062942977796210730) (lf 10403029131)) (node (lf 16443187379) (lf 1135030259721961512) (lf 16443187379) (lf 16443187379)) (node (lf 5839151127) (lf 1004423674591936554) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 9003074032256896827400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981046450943836164) (lf 7822284257551779889168) (lf 1062970465587003440) (lf 10182981046450943836164)) (node (lf 106115557187741) (lf 9298086860234290741312) (lf 106115557187741) (lf 106115557187741)) (node (lf 1008927827197329564) (lf 1099000916973879352) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445859000902036996286) (lf 8707709956493916209164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 119858981978166) (lf 8707773031077955321912) (lf 86441664369572614215221262)) (node (lf 15570878660) (lf 105015977697340) (lf 15570878660) (lf 15570878660)) (node (lf 13282196222757368004648) (lf 120952655151184) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195179) (lf 9002812830075578630164) (lf 3195179) (lf 3195179))) (node (node (lf 10994736874783047434250) (lf 7084387479601361141788) (lf 8560199086184591867974) (lf 10994736874783047434250)) (node (lf 7584096337) (lf 860278798225293332) (lf 7584096337) (lf 7584096337)) (node (lf 140753663525096) (lf 8117333079141820743688) (lf 140753663525096) (lf 140753663525096)) (node (lf 3178841) (lf 8707664934791293583398) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548869) (lf 3342691) (lf 891803991053746214) (lf 548869)) (node (lf 26941189349415) (lf 8043744272225569259548) (lf 9003002015344788996178) (lf 26941189349415)) (node (lf 133605092909203) (lf 1004418175557320724) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724918087124272316500) (lf 8560090965708674318344) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956875) (lf 105562780467216) (lf 909828284765110320) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 8855392014166615818286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 122609640030256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 747674509326467084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 8855419019271705673744) (lf 8707746006181656166450) (lf 6107389979)) (node (lf 516143) (lf 8043744299713359953998) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 909834883244310596) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 9002956940865608237068) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 138551351017536) (lf 8560172059089269456956) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 945830694914506760) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 1098999263142862940) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 7453367392674450538516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 1044928579018031146) (lf 4630618117)) (node (lf 62125695688745) (lf 1080959575597105192) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 860288695038050342) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 8117414143935113560072) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849072140) (lf 9150287701274697891856) (lf 891820483057057840) (lf 82209907429036952849072140)) (node (lf 66524816023607) (lf 8855301946572114755638) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321755) (lf 882803389875388466) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131228) (lf 1044912086343614476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 123155772080156) (lf 8707809056576439468082) (lf 51129237020685)) (node (lf 565315) (lf 8855401042256591503444) (lf 565315) (lf 565315)) (node (lf 133056612319426) (lf 1099000917779185732) (lf 133056612319426) (lf 133056612319426)) (node (lf 3244301) (lf 6567806583544469602324) (lf 3244301) (lf 3244301))) (node (node (lf 56628540153895) (lf 131955757547606) (lf 990895278289190972) (lf 56628540153895)) (node (lf 7315529741) (lf 801717705861644300) (lf 7315529741) (lf 7315529741)) (node (lf 16175194343) (lf 630578719991365640) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 1044916484390387732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3441021) (lf 7453367404769078444074) (lf 1122313)) (node (lf 12550856883) (lf 954876376337989672) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1098983323579875366) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131065) (lf 945830694042075144) (lf 8121131065) (lf 8121131065))) (node (node (lf 10134659219) (lf 7822203192758487072784) (lf 1062960569982206000) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 8855401027962940342330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 1004411580903374904) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105567) (lf 828739302619283468) (lf 2105567) (lf 2105567))) (node (node (lf 8117288054694580748428) (lf 100067235512366) (lf 7453367412465659838520) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 8855446081551400173658) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 945837291111579668) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999399) (lf 1008892084880736284) (lf 9002920942854914785348) (lf 57728185999399)) (node (lf 131405532684431) (lf 945860934504169484) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184944) (lf 6936723444023752441864) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3408207) (lf 882796790993518630) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13624369291) (lf 14228676692) (lf 8707908131370195288106) (lf 13624369291)) (node (lf 2007219) (lf 6863008546213539004462) (lf 2007219) (lf 2007219)) (node (lf 135804116066455) (lf 105015306240048) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 6567707499954620760076) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243039678521843716) (lf 9150449830861283524624) (lf 1099008059235991600) (lf 1243039678521843716)) (node (lf 12685107357) (lf 8265105220901695832128) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232471708) (lf 1004411581171810364) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067553) (lf 8560172032700990390284) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 138550679928886) (lf 1062950674377605176) (lf 1564833)) (node (lf 15570878600) (lf 860264503768612872) (lf 15570878600) (lf 15570878600)) (node (lf 16175145191) (lf 129749620613200) (lf 16175145191) (lf 16175145191)) (node (lf 3326251) (lf 7453313349478921994260) (lf 3326251) (lf 3326251))) (node (node (lf 15772016811) (lf 9150422815860589019164) (lf 990902974870585418) (lf 15772016811)) (node (lf 12396716473473078771728) (lf 105013292957716) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 801715503818473480) (lf 7718199347) (lf 7718199347)) (node (lf 3342681) (lf 7453313359374526644262) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3260777) (lf 1062940778772955174) (lf 286739)) (node (lf 91277957943850287122169870) (lf 8855419025868775440412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 1044957719029415956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 7231952413996934955016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222795) (lf 119856431841296) (lf 1044936275599491120) (lf 11745222795)) (node (lf 101717107957911) (lf 9298122879135705120814) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 127556167467056) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 7231889365801174908940) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 9298167898639304491024) (lf 7748524321546269409330) (lf 14698127515)) (node (lf 1564847) (lf 9298122896727891165262) (lf 1564847) (lf 1564847)) (node (lf 827427) (lf 122608700489796) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 123159127523406) (lf 891816085681651772) (lf 12953329821)) (node (lf 5436432397) (lf 1062924286098661384) (lf 5436432397) (lf 5436432397)) (node (lf 7584194667) (lf 1099008064269221996) (lf 7584194667) (lf 7584194667)) (node (lf 3244349) (lf 8560172037099036901396) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 7231925411090868355114) (lf 4764803079)) (node (lf 35737416572945) (lf 864791188308672552) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820693) (lf 882796792805621798) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 7453367386077380771848) (lf 16712130775) (lf 16712130775))) (node (node (lf 720655664502898824) (lf 837748699420753936) (lf 990899676335603760) (lf 720655664502898824)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 8389369947) (lf 122607492530226) (lf 8389369947) (lf 8389369947)) (node (lf 9335178535360133824700) (lf 7231925394598193938444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 11677319208) (lf 9003001997752602951730) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9298167936022699835476) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 122608834707526) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 765693305882492948) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 136354072559706) (lf 8117513251714218213436) (lf 127005875364007)) (node (lf 7315628045) (lf 860290892316508172) (lf 7315628045) (lf 7315628045)) (node (lf 16040943791) (lf 9002641686692668473352) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 8707809040083765051412) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292932182022) (lf 3359103) (lf 9002893906963499352106) (lf 1188972292932182022)) (node (lf 16308986035) (lf 1135020364117164072) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 860288695306485802) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 1098953083654373384) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 127550328799280) (lf 12013723795)) (node (lf 35738222026781) (lf 9150593969139103825978) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 122607895183416) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615890572) (lf 123156980039726) (lf 8560172056890246201400) (lf 8117414157133615890572)) (node (lf 14430036103) (lf 9298276025712291807322) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1044957722653294666) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 1098959680723877908) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128457) (lf 6862972507520915324956) (lf 1062957271447371844) (lf 57727649128457)) (node (lf 1071978770998018190) (lf 1004423672578670604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279994892218925104) (lf 8560036922513145774088) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178833) (lf 990883183661023270) (lf 3178833) (lf 3178833)))) (node (node (node (lf 15944059559947) (lf 16107724912) (lf 846774590507466800) (lf 15944059559947)) (node (lf 16443220153) (lf 9297996778346138517550) (lf 16443220153) (lf 16443220153)) (node (lf 1108007568553853078) (lf 105015977410608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 7453151215494289850380) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295474325) (lf 8265069165716397735952) (lf 9002839868166017318962) (lf 14295474325)) (node (lf 16980123837) (lf 9150566950839874437184) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 945860937725395004) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 9002902897670079692812) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 119859250413626) (lf 9002956965054864048184) (lf 1564827)) (node (lf 7181295691) (lf 105012487651336) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 990907373118521426) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 8560117993903508357140) (lf 3211569) (lf 3211569))) (node (node (lf 1053944579064422538) (lf 8265006121918684200988) (lf 8560280153176907939914) (lf 1053944579064422538)) (node (lf 102157552558725185994768402) (lf 860290892853379092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 74772159791112) (lf 16443662515) (lf 16443662515)) (node (lf 3244381) (lf 8707691956389057855526) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 9003056034351061729318) (lf 1597575)) (node (lf 131403384971431) (lf 9298167905236374257692) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 1098983322371915796) (lf 6241820755) (lf 6241820755)) (node (lf 16443662549) (lf 8117396129536604045320) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892968591) (lf 138548129792016) (lf 891816085010481200) (lf 13892968591)) (node (lf 135801968320663) (lf 8855446057362144362542) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 129757338239024) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 828739301008605196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 95667980976156) (lf 8707773027779420438578) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 8855446074954330406990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942115) (lf 1004423676336767044) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 6789149498030877360148) (lf 3326211) (lf 3326211))) (node (node (lf 15101075617) (lf 117661971955796) (lf 8707755018878469062716) (lf 15101075617)) (node (lf 7315628107) (lf 666609717040283660) (lf 7315628107) (lf 7315628107)) (node (lf 16980484331) (lf 6272523563778688778248) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 909808493958610964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 6936804527508742930474) (lf 11208302727)) (node (lf 11215908654132681310224) (lf 1116994970222805032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045637) (lf 105014501179430) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 8707745983091911983112) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170760) (lf 981863889644093456) (lf 909835981346619440) (lf 87970662170760)) (node (lf 136352328261814) (lf 7822284280641524072506) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057749) (lf 1062947375842844722) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 8117369110137863028748) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 13825065000) (lf 7231970454783723536440) (lf 88521223348365)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3227925) (lf 9002776801278559600660) (lf 3227925) (lf 3227925))) (node (node (lf 126456052433063) (lf 138553498501216) (lf 9003002003250161090620) (lf 126456052433063)) (node (lf 44535523139655) (lf 1004410478438940684) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 666607517010395144) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 9003001981259928535060) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 954870333050617872) (lf 8707773023381373927466) (lf 1138699)) (node (lf 1089973376620322962) (lf 1008923970718318632) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1098995421161226388) (lf 1004410480452206634) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284712) (lf 8707854069482969071624) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 7084387473004291375120) (lf 1044950569250865200) (lf 14161436819)) (node (lf 1423205656265465914) (lf 7822347334334842257472) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709890928797) (lf 1062954527768805432) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 846753701128798220) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 102266795671606) (lf 8117459206319666413624) (lf 778267)) (node (lf 15637995717) (lf 9298276037806919712880) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642341) (lf 1098989367538212938) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424553) (lf 801722102901522452) (lf 3424553) (lf 3424553))) (node (node (lf 10920940896786848227336) (lf 8855220867485170778140) (lf 9003002007648207601732) (lf 10920940896786848227336)) (node (lf 5436465169) (lf 1062972117002059788) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731837160) (lf 7231889363602151653384) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3195219) (lf 6936777503711955402790) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9731940491) (lf 1008923977362178134) (lf 945853783786012720) (lf 9731940491)) (node (lf 1548437) (lf 8265006131814288850990) (lf 1548437) (lf 1548437)) (node (lf 8120967255) (lf 122608700391472) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 8707529812508821061644) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 7896161305839299887120) (lf 7748479285549995622450) (lf 5838921751)) (node (lf 1548445) (lf 9150666030031676768320) (lf 1548445) (lf 1548445)) (node (lf 1827031) (lf 1062954528037240892) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 8707773006888699510796) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 138550948364346) (lf 8707908139066776682552) (lf 1826967)) (node (lf 129207314800843) (lf 1004403881100640264) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 7305757411287486660628) (lf 3277107) (lf 3277107))) (node (node (lf 12684976269) (lf 7822347314543632957468) (lf 1062964968028782672) (lf 12684976269)) (node (lf 120410953392339) (lf 1004410478975811604) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 1098953083654111240) (lf 16846315699) (lf 16846315699)) (node (lf 3440993) (lf 846767994779959334) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 8560172046994641551398) (lf 90117)) (node (lf 15906349197) (lf 8265096193911231774748) (lf 1062977062656868432) (lf 15906349197)) (node (lf 133604958691475) (lf 81370236452884) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 801715505831755784) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 95667175669776) (lf 846777889042399280) (lf 3154255887)) (node (lf 31339772796967) (lf 8855364992568851546158) (lf 31339772796967) (lf 31339772796967)) (node (lf 189124053827668) (lf 14965932080) (lf 189124053827668) (lf 189124053827668)) (node (lf 68727732084845) (lf 6936723446222775697420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 9150548910053085855760) (lf 7305793456577180106802) (lf 14429905047)) (node (lf 532543) (lf 8855392031758801862734) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 891820484734795844) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018081) (lf 1098955282677628940) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 123158187999296) (lf 882808886426894396) (lf 2214830097)) (node (lf 981897982089117834) (lf 1004413776705437704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 1062970465587003455) (lf 16040943787) (lf 16040943787)) (node (lf 3473719) (lf 8560136008302017871892) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 909820588183650346) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 864786790262095912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 122606686961702) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 7305757404690416893960) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 44533509398541) (lf 7895909104260166680592) (lf 1044938474622779440) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 9298276001523035996206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1004403883919212594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 76971183046668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 116558702215196) (lf 1062947375842721842) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 9298276019115222040654) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990891) (lf 1062972120760156228) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 8707610881700160389140) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 138552693194836) (lf 8560199080687033729084) (lf 1368103)) (node (lf 5436383245) (lf 105012756086796) (lf 5436383245) (lf 5436383245)) (node (lf 7584210991) (lf 7231754255613330292744) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 9002920916466635718676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 7748479281151949111338) (lf 13355901063)) (node (lf 11289920815357227327522) (lf 1080969471201902632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134705007206611) (lf 1044926379995160614) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147509) (lf 8560199052099731406856) (lf 8121147509) (lf 8121147509))) (node (node (lf 3422724115) (lf 6862972500923845558288) (lf 945866977925742640) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 9298086856935755857978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 882810542673657912) (lf 6241820701) (lf 6241820701)) (node (lf 2105595) (lf 7231952416195958210572) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 16107044904) (lf 8560136028093227171896) (lf 121508719730837)) (node (lf 12027664488512300269574) (lf 9150666042126304673878) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 1099000917913403462) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 891794094777827348) (lf 3391773) (lf 3391773))) (node (node (lf 26940786663433) (lf 837755296490520604) (lf 909834882237677636) (lf 26940786663433)) (node (lf 131405532717255) (lf 1004413776973873164) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 747672308155727880) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391821) (lf 8560054953404329705510) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11476770955) (lf 13087752250) (lf 1098971775352045610) (lf 11476770955)) (node (lf 1548467) (lf 1117024657037197352) (lf 1548467) (lf 1548467)) (node (lf 5839052823) (lf 1062954526829281322) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410180968632) (lf 6124985642184786214924) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1243039678521843730) (lf 7896071233846752313360) (lf 1098999263142838320) (lf 1243039678521843730)) (node (lf 1548475) (lf 8855392024062220468288) (lf 1548475) (lf 1548475)) (node (lf 9298167940976811344028) (lf 882810542942093372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105473) (lf 7453367388276404027404) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 123157516910646) (lf 945857082321141816) (lf 1319067)) (node (lf 13289160840) (lf 107764958093380) (lf 13289160840) (lf 13289160840)) (node (lf 13282196226605860044840) (lf 122610311200848) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244331) (lf 6936804515414115024916) (lf 3244331) (lf 3244331))) (node (node (lf 10994736881380117200906) (lf 7822257242551085383708) (lf 1044943972181082182) (lf 10994736881380117200906)) (node (lf 6510223377) (lf 1004393986301149204) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 8560054936911655288840) (lf 1990771) (lf 1990771)) (node (lf 3211609) (lf 9002812839971183280166) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 909818389563260966) (lf 90119)) (node (lf 26941189349391) (lf 8265105201110486532124) (lf 8707908158857985982556) (lf 26941189349391)) (node (lf 133605361344659) (lf 990873288258060308) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936101522781798484) (lf 8707664918298619166728) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956871) (lf 113259361976336) (lf 101160438923312) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 9150539919346505515054) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 120959097602096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 8560036924712169029644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 9298140877041540218896) (lf 9002893911361545863218) (lf 10537361555)) (node (lf 1581247) (lf 8265105228598277226574) (lf 1581247) (lf 1581247)) (node (lf 140752589668512) (lf 1004413780731969604) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248821441) (lf 8560280119092047478796) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830161) (lf 116562057658446) (lf 8707746011679214305340) (lf 6509830161)) (node (lf 5436432453) (lf 1004418174752014344) (lf 5436432453) (lf 5436432453)) (node (lf 9224444023324234301610) (lf 1099000919389798492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 882786896194338836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 1062942977795948586) (lf 4630683653)) (node (lf 35737416622097) (lf 1116988373152940072) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 1004403883113906214) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 8560136001704948105224) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072136) (lf 9297861653864642740240) (lf 909834881834975280) (lf 82209907429036952849072136)) (node (lf 66524279136297) (lf 9298023804341949300790) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 1004410480989077554) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 1062926485121531916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 131951865233436) (lf 9002956961756329164850) (lf 51131384569877)) (node (lf 581699) (lf 9150548947436481200212) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 909835982755938374) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 6936741465019331723284) (lf 3260685) (lf 3260685))) (node (node (lf 88859811084653856798556166) (lf 136353804124246) (lf 1044938474622943292) (lf 88859811084653856798556166)) (node (lf 7315628101) (lf 1004400582834143244) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 7748263089678137262088) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 1062930883168305172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188959098322862084) (lf 3473789) (lf 882798990822244394) (lf 1188959098322862084)) (node (lf 12282388627) (lf 1008919572671741992) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 1099000915765919782) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121032761) (lf 990866690986868744) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403094675) (lf 7895990169053459496976) (lf 1098989367538040880) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 8855419042361449857082) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 1004413779926663224) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105535) (lf 7748461250260765179916) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939732) (lf 105564793733166) (lf 882806687403638840) (lf 8117414157133615939732)) (node (lf 15503843527) (lf 9150593986731289870426) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1004418179181199434) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 990873288056373268) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 1080949679992406044) (lf 945863679390908484) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 945832893937762316) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225344864161882050265136) (lf 7231871349203642138632) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3457359) (lf 891803990382477350) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624500363) (lf 14362894422) (lf 9003056036550084984874) (lf 13624500363)) (node (lf 16443138197) (lf 7084387489496965791790) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553951430) (lf 105015708942384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 6789068428839538032652) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 9298023783451228373008) (lf 7231952437086679138354) (lf 10537312403)) (node (lf 16980091067) (lf 8855401031261475225664) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 1004413780195098684) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 8707745985290935238668) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 105565599039546) (lf 1098979471933440056) (lf 1826977)) (node (lf 15570862216) (lf 666607518017028104) (lf 15570862216) (lf 15570862216)) (node (lf 16712016103) (lf 129757338239056) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 828743700665794580) (lf 3359023) (lf 3359023))) (node (node (lf 12550758539) (lf 9297996768450533867548) (lf 1044946171204337738) (lf 12550758539)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 828753596270444582) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1098969576328790054) (lf 77978150488493595035746308)) (node (lf 91277957943850287122137102) (lf 9298140883638609985564) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 1062954525352886292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114419) (lf 7453313342881852227592) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 123154966773776) (lf 1062950674377408560) (lf 13892706443)) (node (lf 135802102669491) (lf 8265123225404600696878) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 127558314950704) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 765688907835981836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 9150666003643397701648) (lf 8117459203021131530290) (lf 12550627475)) (node (lf 1581121) (lf 8265123242996786741326) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 9003056020057410568204) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 131955220676686) (lf 7748524327043827548220) (lf 15100813469)) (node (lf 6241738821) (lf 1098953083654496264) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 1099008059235991647) (lf 8389533805) (lf 8389533805)) (node (lf 3277117) (lf 8707745989688981749780) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 801734197529428010) (lf 4765048839)) (node (lf 62126769446953) (lf 864793387331960872) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852433477) (lf 1004410480183771174) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 882780299124572168) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 864770297587630096) (lf 1044942872669356080) (lf 720655664502898824)) (node (lf 16711622839) (lf 8855446061760190873654) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 1004423675128807474) (lf 6241869853) (lf 6241869853)) (node (lf 9445872510601273245884) (lf 7305712370893166362636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86322065875085) (lf 12214255656) (lf 8707908135768241799218) (lf 86322065875085)) (node (lf 1630403) (lf 9298239993616737894484) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 945864779774967878) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 7748398204264028389396) (lf 3522833) (lf 3522833))) (node (node (lf 127005338427527) (lf 138553095848026) (lf 8560235109484052758588) (lf 127005338427527)) (node (lf 12249124504285802479684) (lf 1004406080392364044) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040911055) (lf 6789068426640514777096) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 9002956945263654748180) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292932182020) (lf 3383707) (lf 8707755008982864412714) (lf 1188972292932182020)) (node (lf 16308920467) (lf 1008922871206674472) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 860290894329774122) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 8707809033486695284744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 9150368766067990708240) (lf 129749620490288) (lf 14161207443)) (node (lf 68723839311931) (lf 9298167921729048674362) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 945860937456959544) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 9002839847275296391180) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 131953073193006) (lf 8707746009480191049784) (lf 270359)) (node (lf 15503777927) (lf 9150666047623862812768) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1062960575552520266) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 6936777493816350752788) (lf 3211559) (lf 3211559))) (node (node (lf 57728185999369) (lf 7084333436405832597532) (lf 1098986069003206724) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1044957718492545036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 9002758780282980319240) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211601) (lf 1044926379994775590) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1946296333) (lf 16644595832) (lf 882803388063301680) (lf 1946296333)) (node (lf 1515669) (lf 7600923345159537033262) (lf 1515669) (lf 1515669)) (node (lf 9076798001593970114710) (lf 122608163455024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 666609716033650700) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558702747794) (lf 8855364976076177129488) (lf 7231970451485188653106) (lf 116558702747794)) (node (lf 12953559197) (lf 9298140903429819285568) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 990895278490615868) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 909804095912099852) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 123157785346106) (lf 8560280143281303289912) (lf 1826971)) (node (lf 7181393995) (lf 122604673695752) (lf 7181393995) (lf 7181393995)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 8707691946493453205524) (lf 3244337) (lf 3244337))) (node (node (lf 1548459) (lf 8855301932278463594524) (lf 9003056054142271029322) (lf 1548459)) (node (lf 102158438002440724053245970) (lf 1004406080929234964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 9002839861568947552294) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 9003074048749571244070) (lf 1204363)) (node (lf 855780147877691534) (lf 9298239962830412316700) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933445) (lf 1098959680724262932) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028053) (lf 8560117987306438590472) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187857) (lf 702640709391581200) (lf 909830483788398640) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9150593962542034059310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 134153237332016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 846753699786522636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 100066027552796) (lf 9002920932959310135346) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 9150593980134220103758) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106994141370981130044981282) (lf 1044942878508122180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 6936723450620822208532) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880453062800) (lf 119860995244116) (lf 9002902924058358759484) (lf 1008911880453062800)) (node (lf 6241738765) (lf 1004384090159480844) (lf 6241738765) (lf 6241738765)) (node (lf 16980517101) (lf 630578717843881992) (lf 16980517101) (lf 16980517101)) (node (lf 3375425) (lf 7748542319452104507412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 7231952432688632627242) (lf 13355786375)) (node (lf 11216124826914795094032) (lf 1135009369000722472) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 91265841102886) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662154376) (lf 1008885487810969616) (lf 108857020432432) (lf 87970662154376)) (node (lf 33539064487979) (lf 8265006138411358617658) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 1062972119552196658) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 8560090967907697573900) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 14227767336) (lf 7305757431078695960632) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 9298140915524447191126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1044943972181205062) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 801722100888240148) (lf 3277077) (lf 3277077))) (node (node (lf 126455515504774) (lf 136355548954736) (lf 8707908141265799938108) (lf 126455515504774)) (node (lf 100949364644900102929465414) (lf 891789698409218060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 7748299118475156291592) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 8707908119275567382548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885787659) (lf 13087506460) (lf 945849385739747370) (lf 2885787659)) (node (lf 12685090995) (lf 1008926169741606952) (lf 12685090995) (lf 12685090995)) (node (lf 1098999269653250196) (lf 1004411579963850794) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445854497302812360888) (lf 9003001974662858768392) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 9150422809263519252496) (lf 1062964968028782640) (lf 7748434236364146507923)) (node (lf 1423205656064114716) (lf 8265069192104676802624) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103322218653) (lf 1062950674377728056) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 7748479264659274694668) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 105565330604086) (lf 8707755016679445807160) (lf 188431)) (node (lf 13356277897) (lf 105014501302310) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 1099000918181838922) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 7748434233061047418900) (lf 3457321) (lf 3457321))) (node (node (lf 1400875) (lf 9150368772665060474908) (lf 8707908145663846449220) (lf 1400875)) (node (lf 62128917192783) (lf 1098983321835044876) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 7305676339897124077576) (lf 132507124990184) (lf 132507124990184)) (node (lf 3277139) (lf 7231925408891845099558) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10537246859) (lf 1008926176385433690) (lf 990889780730806320) (lf 10537246859)) (node (lf 2007229) (lf 8855301942174068244526) (lf 2007229) (lf 2007229)) (node (lf 8120967253) (lf 122608834625584) (lf 8120967253) (lf 8120967253)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 8855391997673941401616) (lf 8117414167024857743410) (lf 12282159251)) (node (lf 2072765) (lf 9298239982621621616704) (lf 2072765) (lf 2072765)) (node (lf 1827023) (lf 1062972120223285308) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 945832893065330700) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 113262583201856) (lf 9003056044246666379320) (lf 1564815)) (node (lf 120410416439435) (lf 1004406080123928584) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 7453331363877431509012) (lf 3309875) (lf 3309875))) (node (node (lf 15906201741) (lf 8043708243428550230044) (lf 1098993765584617552) (lf 15906201741)) (node (lf 133605092925651) (lf 891794096455729172) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 6936777487219280986120) (lf 16309182643) (lf 16309182643)) (node (lf 3473761) (lf 8117414160427787976742) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 8707745999584586399782) (lf 155653)) (node (lf 129754989936780) (lf 8855392004271011168284) (lf 1099005860212703312) (lf 129754989936780)) (node (lf 133605361377491) (lf 122605479264276) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 7748434226463977652232) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 100065222246416) (lf 882806686598234160) (lf 5301739535)) (node (lf 31339772796951) (lf 9150512897748741242926) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 115461539381296) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 7231871351402665394188) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 9298122862643030704144) (lf 882803388868755506) (lf 3959660571)) (node (lf 516155) (lf 9150539936938691559502) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 1004411581708681284) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018049) (lf 8560235083095773691916) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 131954281152576) (lf 7748515319844572790844) (lf 4362346525)) (node (lf 1053955576127045770) (lf 74773166686216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 1062970465587028060) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 8707709960891962720276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 93463857463338) (lf 4630585349)) (node (lf 35737416622121) (lf 954858784151683112) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995624981) (lf 860285396503117862) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 846751502105542664) (lf 2023543) (lf 2023543))) (node (node (lf 44532435656713) (lf 8264843985735028801552) (lf 1062952873400696880) (lf 44532435656713)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 860290894866645042) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 945832893065068556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537319477269) (lf 117658213859356) (lf 1098976173398556722) (lf 33537319477269)) (node (lf 1153027620231151776) (lf 8043744303011894837332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 1098986074036666436) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 9002758786880050085908) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 119861129461846) (lf 8707773033276978577468) (lf 30239724216359)) (node (lf 7315628113) (lf 122604942131212) (lf 7315628113) (lf 7315628113)) (node (lf 7449731119) (lf 7305541231908302716936) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 945837291111841812) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 8117414162626811232298) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 1116998268757737512) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 1062954526560845862) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131113) (lf 8707773004689676255240) (lf 8121131113) (lf 8121131113))) (node (node (lf 5570207763) (lf 7084333429808762830864) (lf 990902974870536240) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 9298113878533520130106) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 882806688410271800) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 7305739392490930634764) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730829) (lf 16643981352) (lf 8707709980683172020280) (lf 121508719730829)) (node (lf 12027736546106338197510) (lf 9298239994716249522262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 111057050402890) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 909808493555744788) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128487) (lf 864776894657396764) (lf 8560199085085080240196) (lf 57727649128487)) (node (lf 113813078204559) (lf 76972189941772) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 6567788562548890320904) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457357) (lf 828753594659766310) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624254603) (lf 13087801408) (lf 8707809052178392956970) (lf 13624254603)) (node (lf 16443220147) (lf 1135039055815114792) (lf 16443220147) (lf 16443220147)) (node (lf 65426780905495) (lf 1062972119015325738) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315))) (node (node (lf 1243039678052057092) (lf 8265006115321614434320) (lf 1062977062656868400) (lf 1243039678052057092)) (node (lf 12685107357) (lf 9150539929242110165056) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 882808887433527356) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 882782498147827724) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 131953610063926) (lf 990893079265935416) (lf 1319063)) (node (lf 127556637982856) (lf 115461539487826) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196226605860028456) (lf 127550328922192) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260715) (lf 7231952420594004721684) (lf 3260715) (lf 3260715))) (node (node (lf 12550791339) (lf 8264979100320919928860) (lf 1098987168514834502) (lf 12550791339)) (node (lf 7583965201) (lf 860280997248581652) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 8707628889501600137224) (lf 7852679251) (lf 7852679251)) (node (lf 3227993) (lf 6936804525309719674918) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 8707773021182350671910) (lf 155655)) (node (lf 61026184060971) (lf 8855401011470265925660) (lf 9003056064037875679324) (lf 61026184060971)) (node (lf 8929206034056162730178) (lf 1004423673115541524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250566740) (lf 9002812823478508863496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745239183) (lf 116557896908816) (lf 945857082320945200) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 8265105211006091182126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 120952655151152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 8707610877302113878028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 8855446040869469945872) (lf 7453376416366379712562) (lf 10537361547)) (node (lf 1564859) (lf 8855401038958056620110) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 107764957970500) (lf 843877) (lf 843877)) (node (lf 9482761497348356702400) (lf 8707854071681992327180) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6510092321) (lf 117661569302606) (lf 9002893916859104002108) (lf 6510092321)) (node (lf 6241787979) (lf 990866691188293640) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 1099005860212703327) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 7748515297854340235284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3178869) (lf 1098971775351783466) (lf 1105927)) (node (lf 62126769446959) (lf 1135002771930857512) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820741) (lf 860290894061338662) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 8707709954294892953608) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724190736521) (lf 783705503087001616) (lf 107757508788272) (lf 79724190736521)) (node (lf 66524816023593) (lf 9298086854736732602422) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 891810589130145842) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 1098955282677366796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 136349911810076) (lf 8560280139982768406578) (lf 51131384569869)) (node (lf 614467) (lf 8265123246295321624660) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1004413780866187334) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 7231889370199221420052) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120682653817520134) (lf 138552827412566) (lf 1062952873400860732) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 860288693293219852) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 8117197971152999383048) (lf 16175194287) (lf 16175194287)) (node (lf 3227973) (lf 1098959680724140052) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 8560172049193664806954) (lf 9740061023700435124228)) (node (lf 16308953267) (lf 1080977167783411752) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 105014769352746) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950943288) (lf 1044909887320621064) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 8043564121643404345360) (lf 115454224498736) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 9298140900131284402234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 105015709139000) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 8117396131735627300876) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939724) (lf 116559910174766) (lf 7748515317645549535288) (lf 8117414157133615939724)) (node (lf 13893165191) (lf 9298167939321234718810) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 990902975072010314) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 1044916484390125588) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061833) (lf 1116978477548240924) (lf 990899676335702084) (lf 31339370061833)) (node (lf 999912930287337614) (lf 1004418175020449804) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 747672310303211528) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490127) (lf 909818389160394790) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 9003074050948594499626) (lf 7453250302387237781643)) (node (lf 1548473) (lf 8264979110216524578862) (lf 1548473) (lf 1548473)) (node (lf 999917328870719638) (lf 122607894986800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 6936642381429482881036) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 7822347307946563190800) (lf 828760193340211250) (lf 117108525670547)) (node (lf 1581245) (lf 9150548936441364922432) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 105015977574460) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 9002893890470824935436) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 116560715481146) (lf 8117513249515194957880) (lf 1269911)) (node (lf 1663051) (lf 1004384089891045384) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 134148203995216) (lf 16712081641) (lf 16712081641)) (node (lf 3457327) (lf 7748461254658811691028) (lf 3457327) (lf 3457327))) (node (node (lf 15772115115) (lf 7600923335263932383260) (lf 1062960569982255178) (lf 15772115115)) (node (lf 50033618231379) (lf 860288693830090772) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 846751500763267080) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 8117396146029278461990) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 8560280133385698639910) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 8855446047466539712540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 1062930883168428052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 828737103596027912) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 131951059927056) (lf 1098979471933243440) (lf 11745222791)) (node (lf 101717107859607) (lf 9150566940944269787182) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 129755190755376) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 8707628891700623392780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 9298239956233342550032) (lf 8707755013380910923826) (lf 14698111123)) (node (lf 35738222010417) (lf 9150566958536455831630) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391))) (node (node (lf 12953329809) (lf 136353267253326) (lf 8117459208518689669180) (lf 12953329809)) (node (lf 7315480645) (lf 1099000913752653832) (lf 7315480645) (lf 7315480645)) (node (lf 13429788193594314408036) (lf 1099008066416705644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309885) (lf 9002893894868871446548) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 8707664936990316838954) (lf 9597689991)) (node (lf 62125695639569) (lf 1008908577555300392) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704818709) (lf 1004411579695415334) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 7748515291257270468616) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724123619464) (lf 927820693310341136) (lf 1062957271447273520) (lf 79724123619464)) (node (lf 136902151184567) (lf 9298239977124063477814) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 1062947375842582578) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 801717704855011340) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 12482723880) (lf 9003056040948131495986) (lf 121506572230805)) (node (lf 1663171) (lf 8265123247394833252438) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1004418178912763974) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 8117333085738890510356) (lf 3178773) (lf 3178773))) (node (node (lf 127005875298439) (lf 131956428636256) (lf 8560280145480326545468) (lf 127005875298439)) (node (lf 12249052440094292082700) (lf 882810539720867852) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040911023) (lf 6936642379230459625480) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 8560280123490093989908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9002902914162754109482) (lf 9731907719)) (node (lf 133602945163411) (lf 1080980466318344232) (lf 133602945163411) (lf 133602945163411)) (node (lf 990909030104334484) (lf 882810541734133802) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641238713) (lf 9002956938666584981512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 9297942718657935556624) (lf 134148203872304) (lf 12013756563)) (node (lf 68723570860061) (lf 9298239979323086733370) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 1004418177973239864) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 136351119769646) (lf 9002893914660080746552) (lf 778273)) (node (lf 127008023109831) (lf 9298240000213807661152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1062960569982378058) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 7231925398996240449556) (lf 3227943) (lf 3227943))) (node (node (lf 10920724719606218145800) (lf 7600842270470639566876) (lf 8117513256112264724548) (lf 10920724719606218145800)) (node (lf 6510223439) (lf 1062954524816015372) (lf 6510223439) (lf 6510223439)) (node (lf 141303419347177) (lf 765686706665242632) (lf 141303419347177) (lf 141303419347177)) (node (lf 3244369) (lf 1062940778772693030) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9887580933094851559428) (lf 16913031292) (lf 909824986230177840) (lf 9887580933094851559428)) (node (lf 2007225) (lf 7822284274044454305838) (lf 2007225) (lf 2007225)) (node (lf 6510272597) (lf 107764957872176) (lf 6510272597) (lf 6510272597)) (node (lf 16846315739) (lf 7748299120674179547148) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 9150512881256066826256) (lf 7305757427780161077298) (lf 1237015)) (node (lf 16980123837) (lf 8855446067257749012544) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1004423675799896124) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 8117477196528920117260) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 131953878499386) (lf 8707854095871248138296) (lf 1237135)) (node (lf 6107521035) (lf 1004400582565707784) (lf 6107521035) (lf 6107521035)) (node (lf 7315742763) (lf 1044950569250971730) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 9002839851673342902292) (lf 3162419) (lf 3162419))) (node (node (lf 1400973) (lf 9150449837458353291292) (lf 990907372917112912) (lf 1400973)) (node (lf 102158438020455122562727954) (lf 882810540257738772) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 1044909887320358920) (lf 16577880243) (lf 16577880243)) (node (lf 3375457) (lf 7231970444888118886438) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 828755793683021866) (lf 1597579)) (node (lf 1071961176664260774) (lf 9298275991627431346204) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433491) (lf 1099000914557960212) (lf 7852433491) (lf 7852433491)) (node (lf 16980582645) (lf 8707691939896383438856) (lf 16980582645) (lf 16980582645))) (node (node (lf 44531361898505) (lf 6420169578360718196752) (lf 103359462211632) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 9298167915131978907694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 134148203995184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 882782497342357516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 945853783786258482) (lf 8043618171440365453450)) (node (lf 96718788228421268019740704) (lf 9298167932724164952142) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 123159530176596) (lf 909830484191166524) (lf 319523)) (node (lf 7315480589) (lf 860278797688422412) (lf 7315480589) (lf 7315480589)) (node (lf 138554573168874) (lf 6567671468958578475016) (lf 138554573168874) (lf 138554573168874)) (node (lf 3408193) (lf 8117477200926966628372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 828755795293700138) (lf 11208351879)) (node (lf 11216124835161333628944) (lf 927847081589604392) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327672045589) (lf 122606687223846) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 8707754990291166740488) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1080943082922639376) (lf 1062958370958917680) (lf 1204243)) (node (lf 32439015923739) (lf 8855301948771138011194) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 1098983324385181746) (lf 6510321693) (lf 6510321693)) (node (lf 974943) (lf 8707664920497642422284) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 14362001448) (lf 7453331383668640809016) (lf 121506840682637)) (node (lf 14228693186) (lf 8855446079352376918102) (lf 14228693186) (lf 14228693186)) (node (lf 7449927751) (lf 1062958370959122502) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 828743699055116308) (lf 3293461) (lf 3293461))) (node (node (lf 126456052375686) (lf 138554572243056) (lf 9003056046445689634876) (lf 126456052375686)) (node (lf 100949364644900102929465358) (lf 1004411577950584844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186217) (lf 8117233999950018412552) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 9003056024455457079316) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033517067) (lf 1597480) (lf 990885382684540970) (lf 5033517067)) (node (lf 1515699) (lf 1080987063388209192) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 122606955659306) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 8707908112678497615880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 9297996761853464100880) (lf 1098993765584617520) (lf 1220629)) (node (lf 1423205656265465884) (lf 8855365002464456196160) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053717661) (lf 1062972119954849848) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 8117414146134136815628) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 116560447045686) (lf 909828285167910968) (lf 778263)) (node (lf 15637995657) (lf 105015306608690) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044900) (lf 115455096930384) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506473) (lf 8117369114535909539860) (lf 3506473) (lf 3506473))) (node (node (lf 10994520702000933650442) (lf 9297942725255005323292) (lf 9003056050843736145988) (lf 10994520702000933650442)) (node (lf 53331750412305) (lf 1098955282677751820) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 7453250292487068925960) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293523) (lf 801731998506172454) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10537279629) (lf 1117015860944044099) (lf 1044932977064558640) (lf 10537279629)) (node (lf 2007189) (lf 9150449847353957941294) (lf 2007189) (lf 2007189)) (node (lf 1549304248956272724) (lf 122609103093808) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846119099) (lf 747674507178983436) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 9298113855443775946768) (lf 8560136024794692288562) (lf 14429642899)) (node (lf 16980091037) (lf 9298276011418640646208) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1098983325056270396) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 990868890010124300) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 116561118134336) (lf 9003074058645175894072) (lf 1826959)) (node (lf 129206509461643) (lf 882810539452432392) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 1098993765584724050) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 846758099175309332) (lf 3326259) (lf 3326259))) (node (node (lf 1548429) (lf 8265069172313467502620) (lf 1044956066809086032) (lf 1548429)) (node (lf 118211795902611) (lf 1004411578487455764) (lf 118211795902611) (lf 118211795902611)) (node (lf 9224480056519836713138) (lf 7231925392399170682888) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490145) (lf 8560136018197622521894) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 9002893904764476096550) (lf 286725)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1099008059235991632) (lf 1433647)) (node (lf 120410953375891) (lf 945837291984273428) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681428) (lf 8117369107938839773192) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301985295) (lf 102264245534736) (lf 891813885987192880) (lf 5301985295)) (node (lf 65424767508531) (lf 9298086850338686091310) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 115455096930352) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 7453232280287582666764) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107144219) (lf 8265123208911926280208) (lf 8560172053591711318066) (lf 6107144219)) (node (lf 516151) (lf 9298113889528636407886) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 909834889686761540) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 8707809035685718540300) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 136352327729216) (lf 8117450201319434911804) (lf 6509830173)) (node (lf 1053962173196812426) (lf 122604673957896) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 1062972122370768988) (lf 16846250155) (lf 16846250155)) (node (lf 3309881) (lf 9002857866071852417044) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 990885382684278826) (lf 1409392645)) (node (lf 26941189333009) (lf 1008901980485435432) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158341) (lf 1004400584578973734) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 7748479262460251439112) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398537) (lf 8855139796094808195088) (lf 1098981670956531760) (lf 44533509398537)) (node (lf 35737953558569) (lf 8855274924974350483510) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817045) (lf 882810542271004722) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 990868890009862156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 119857237147676) (lf 8560235103986494619698) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 8265105231896812109908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 1098986069003329604) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 765693303735009300) (lf 3195149) (lf 3195149))) (node (node (lf 30239321546759) (lf 123159664394326) (lf 945859281344397372) (lf 30239321546759)) (node (lf 6241787917) (lf 860285394758287372) (lf 6241787917) (lf 6241787917)) (node (lf 16175194347) (lf 7453115184498247565320) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 990873288056635412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 8560136020396645777450) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 1135012667535654952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470319301) (lf 1062972118746890278) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077753) (lf 9002920909869565952008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 7600842263873569800208) (lf 1044946171204288560) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 8265105217603160948794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1004410481391730744) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 7453313345080875483148) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 16912449576) (lf 9002857885863061717048) (lf 6936696433977169445004)) (node (lf 12027736550504384708614) (lf 9298276023513268551766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 122609103142986) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 81369229557780) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174537) (lf 927827290380107804) (lf 8707773037675025088580) (lf 31338833174537)) (node (lf 131405532717199) (lf 122604942393356) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184976) (lf 6789149491433807593480) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3359055) (lf 846767993437683750) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624270987) (lf 13826023502) (lf 8707854088174666743850) (lf 13624270987)) (node (lf 1466517) (lf 1135043453861691432) (lf 1466517) (lf 1466517)) (node (lf 135804116164807) (lf 1098983323848310826) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 666609713886167052) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 8855301925681393827856) (lf 1099005860212703280) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 9298113881832055013440) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 1004410481660166204) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 7748515293456293724172) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 136351656640566) (lf 1044936275599687736) (lf 1319055)) (node (lf 127556637982856) (lf 129755190755423) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803303) (lf 127558314950736) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 7305739396888977145876) (lf 3309867) (lf 3309867))) (node (node (lf 11745452171) (lf 8855274910680699322396) (lf 9003074066341757288518) (lf 11745452171)) (node (lf 62128917192721) (lf 1004396185324437524) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 9002776794681489833992) (lf 7852679219) (lf 7852679219)) (node (lf 3277145) (lf 7231952430489609371686) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 1044926379995037734) (lf 155659)) (node (lf 91277957943850287122169894) (lf 8265123215508996046876) (lf 9003074085033454960744) (lf 91277957943850287122169894)) (node (lf 8043744303020015894674) (lf 1044916484390510612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 6936804508817045258248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 117657408552976) (lf 990893079265738800) (lf 13892722831)) (node (lf 101717107957927) (lf 8855401021365870575662) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 122610311200816) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 9002758782482003574796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 9150593946049359642640) (lf 891810588123512882) (lf 12550643867)) (node (lf 1564855) (lf 9150548944137946316878) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 107758515519556) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 9003001976861882023948) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 119860592590926) (lf 7453376421863937851452) (lf 10805813393)) (node (lf 7315529803) (lf 1004423672310235144) (lf 7315529803) (lf 7315529803)) (node (lf 68727060930667) (lf 1099005867393450088) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178813) (lf 8117450179329202356244) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 6936777505910978658346) (lf 2617319431)) (node (lf 62125695688721) (lf 837769590141796392) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852499029) (lf 846767995786592294) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 9002857859474782650376) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520417976457) (lf 819734300642836496) (lf 945863679390810160) (lf 88520417976457)) (node (lf 1405189058732695592) (lf 8265105215404137693238) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725718605909) (lf 1004411580500721714) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513899808129212) (lf 6936777489418304241676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 138548935098396) (lf 8707854092572713254962) (lf 85837127663781805736280084)) (node (lf 680003) (lf 8855446078252865290324) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 108858027147334) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 7453250299084138692628) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 123159932829786) (lf 1098981670956695612) (lf 100617059360903)) (node (lf 7315431437) (lf 1004403881369075724) (lf 7315431437) (lf 7315431437)) (node (lf 16040943823) (lf 8707493781512778776584) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 8117513229723985657876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188972292462395396) (lf 3539325) (lf 8707746001783609655338) (lf 1188972292462395396)) (node (lf 12550824083) (lf 1117005965339246632) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 860285396771553322) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554793) (lf 1062924286098538504) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 120952453726256) (lf 14161191059)) (node (lf 1548349) (lf 8855446063959214129210) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 101161445752888) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 8560117989505461846028) (lf 2056431) (lf 2056431))) (node (node (lf 8117414155484147122316) (lf 117659421818926) (lf 8117450199120411656248) (lf 8117414155484147122316)) (node (lf 15503909063) (lf 9298239996915272777818) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1004423676739420234) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 1062930883168043028) (lf 3522847) (lf 3522847))) (node (node (lf 57728186064937) (lf 1134992876326158364) (lf 1044942872669454404) (lf 57728186064937)) (node (lf 1071978770998050958) (lf 990868890211549196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991730552880) (lf 8117315064743311228936) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539279) (lf 91264834207782) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1155085) (lf 15033983072) (lf 828760191729549360) (lf 1155085)) (node (lf 12685090965) (lf 8855274920576303972398) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951382) (lf 103358321360944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408787) (lf 7896134284241535614992) (lf 8117396152626348228658) (lf 14295408787)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 103360469008444) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 8707754992490189996044) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 117660227125306) (lf 8707809059874974351416) (lf 1269903)) (node (lf 6107553867) (lf 1004393985495842824) (lf 6107553867) (lf 6107553867)) (node (lf 136355549880550) (lf 134155384815696) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506479) (lf 8117396136133673811988) (lf 3506479) (lf 3506479))) (node (node (lf 15771984011) (lf 7822284264148849655836) (lf 8560235117180634153034) (lf 15771984011)) (node (lf 102158438020456222141603906) (lf 1004403881905946644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 882780298319101960) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 8560118003799113007142) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 8707908129171172032550) (lf 1204359)) (node (lf 96218744414351) (lf 9150593952646429409308) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1062972117538930708) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 7748461248061741924360) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 136349106503696) (lf 882808885621522480) (lf 13892706439)) (node (lf 135802102669479) (lf 9298140893534214635566) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 129749620613168) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 801717702841729036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 10469310492) (lf 9002902918560800620594) (lf 12550627467)) (node (lf 96716463925156082222497824) (lf 9298140911126400680014) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 747678905225494548) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 138552290541646) (lf 8560181066288524214332) (lf 15100813457)) (node (lf 5033730061) (lf 860268902083624972) (lf 5033730061) (lf 5033730061)) (node (lf 16175177963) (lf 5460866824533992112136) (lf 16175177963) (lf 16175177963)) (node (lf 3326269) (lf 8707754996888236507156) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 9002812842170206535722) (lf 10134560903)) (node (lf 62126769446929) (lf 1080966172666970152) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433429) (lf 1004413778718703654) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 8117450172732132589576) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662170764) (lf 954842291477217296) (lf 1098986069003108400) (lf 87970662170764)) (node (lf 16711688377) (lf 7600923351756606799930) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1062954527366152242) (lf 6510321749) (lf 6510321749)) (node (lf 1056863) (lf 7748434228663000907788) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 12885426216) (lf 9003074055346641010738) (lf 121506572230797)) (node (lf 1728707) (lf 8855419057754612645974) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 8707628896098669903892) (lf 3195157) (lf 3195157))) (node (node (lf 100067236438150) (lf 136354475212896) (lf 8707854098070271393852) (lf 100067236438150)) (node (lf 1695823) (lf 882782499154460684) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 7231790284410349322248) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 8707854076080038838292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9664798854) (lf 3539327) (lf 909820588586516522) (lf 9664798854)) (node (lf 133603213598867) (lf 1135023662652096552) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653364884) (lf 882798991828877354) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956185273) (lf 8560280116893024223240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 8855256889685120040976) (lf 990907372917112880) (lf 14161240211)) (node (lf 68723839311901) (lf 9298276008120105762874) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 1044957721445335096) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023647) (lf 7305757406889440149516) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 138550143057966) (lf 891813886658396216) (lf 221199)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1062972121162809418) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 7453286327881157722132) (lf 3309863) (lf 3309863))) (node (node (lf 10920940896786848227366) (lf 8264925057125391384604) (lf 9002956971651933814852) (lf 10920940896786848227366)) (node (lf 7583965263) (lf 1062926485121916940) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 6936741458422261956616) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3162451) (lf 1098969576328527910) (lf 3162451) (lf 3162451)))) (node (node (node (lf 86321394720907) (lf 1117009268907638868) (lf 97861903990832) (lf 86321394720907)) (node (lf 16443187349) (lf 7896071250339426730030) (lf 16443187349) (lf 16443187349)) (node (lf 8120885333) (lf 107758515421232) (lf 8120885333) (lf 8120885333)) (node (lf 16846315707) (lf 8117234002149041668108) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175943) (lf 9298086833846011674640) (lf 846774591849726002) (lf 3691175943)) (node (lf 139101174472861) (lf 9298167925027583557696) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 1044957721713770556) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8560199054298754662412) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 136351925076026) (lf 9003002001051137835064) (lf 1564823)) (node (lf 58829979639883) (lf 860288693024784392) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 1044957723190165586) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 7231970434992514236436) (lf 3227955) (lf 3227955))) (node (node (lf 1941675) (lf 9298023790048298139676) (lf 1044950569250865232) (lf 1941675)) (node (lf 102158438020456222074355730) (lf 882786897200971796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 1062924286098276360) (lf 16846315731) (lf 16846315731)) (node (lf 3408225) (lf 7305757421183091310630) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 106662426919046) (lf 3285391) (lf 846770192460939306) (lf 106662426919046)) (node (lf 1071961176664260750) (lf 819750793317302312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933397) (lf 860280998456541222) (lf 5704933397) (lf 5704933397)) (node (lf 16712114389) (lf 9002839845076273135624) (lf 16712114389) (lf 16712114389))) (node (node (lf 26939175837705) (lf 6862891436130552741904) (lf 945859281344233520) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 9150666020136072118318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 134155384815664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 891789696731316236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 105563585773596) (lf 990889780731052082) (lf 1286173)) (node (lf 869299194305118368) (lf 9150666037728258162766) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 1062957277017636932) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 747678907372978196) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 131955623329876) (lf 7748542341442337062972) (lf 352291)) (node (lf 6241787973) (lf 1004393985764278284) (lf 6241787973) (lf 6241787973)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 8560199058696801173524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 7231970447087142141994) (lf 13355835527)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1004418176765280294) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 9002902895471056437256) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 1116971880478474256) (lf 1098987168514752560) (lf 1543675923)) (node (lf 67623924949035) (lf 9150449853951027707962) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 1099000916571226162) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 9002812825677532119052) (lf 909407) (lf 909407))) (node (node (lf 103914386137229) (lf 14630469672) (lf 846777890384609336) (lf 103914386137229)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 846758097833033748) (lf 3326229) (lf 3326229))) (node (node (lf 1035927981531652230) (lf 138555109113976) (lf 9003074060844199149628) (lf 1035927981531652230)) (node (lf 100949364644900102929432590) (lf 909832137485139980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 8707529810309797806088) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342663) (lf 9003074038853966594068) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597722763) (lf 13087653934) (lf 1044928579018293290) (lf 9597722763)) (node (lf 12416606357) (lf 1117015860944044072) (lf 12416606357) (lf 12416606357)) (node (lf 5839151175) (lf 945860936517435434) (lf 5839151175) (lf 5839151175)) (node (lf 1121531563521933496) (lf 9003056017858387312648) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1243008891726479364) (lf 7600923328666862616592) (lf 1044956066809086000) (lf 1243008891726479364)) (node (lf 12953559227) (lf 9150512907644345892928) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232520916) (lf 1098983324787834936) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1827007) (lf 8560136003903971360780) (lf 1827007) (lf 1827007))) (node (node (lf 778255) (lf 117659958689846) (lf 8117477220718175928376) (lf 778255)) (node (lf 15637979273) (lf 105015709261880) (lf 15637979273) (lf 15637979273)) (node (lf 13282160193960349040680) (lf 122609640030288) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 8707664924895688933396) (lf 3162411) (lf 3162411))) (node (node (lf 10994736881380318601250) (lf 8855256896282189807644) (lf 9003074065242245660740) (lf 10994736881380318601250)) (node (lf 62127843434513) (lf 1099000914021089292) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 7748398197666958622728) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342675) (lf 8560090982201348735014) (lf 3342675) (lf 3342675)))) (node (node (node (lf 85771571798154) (lf 85771570872336) (lf 1062947375842476080) (lf 85771571798154)) (node (lf 1098981675520901268) (lf 9298023799943902789678) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 189122443133012) (lf 12818448432) (lf 189122443133012) (lf 189122443133012)) (node (lf 9298289549712696230074) (lf 6567788564747913576460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 8265105194513416765456) (lf 8707709977384637136946) (lf 12282159239)) (node (lf 16980091037) (lf 7896161339924160348238) (lf 16980091037) (lf 16980091037)) (node (lf 6510321745) (lf 1099000917242314812) (lf 6510321745) (lf 6510321745)) (node (lf 17249050817) (lf 1044912086343876620) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 117660629778496) (lf 7305793462074738245692) (lf 8191210140627507527822)) (node (lf 129207314768011) (lf 1004410478170505224) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 1099000918718709842) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 7748479269057321205780) (lf 3359031) (lf 3359031))) (node (node (lf 1941693) (lf 9150512887853136592924) (lf 1062970465587003472) (lf 1941693)) (node (lf 133605361361107) (lf 909808494965243924) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 7305712368694143107080) (lf 2007157) (lf 2007157)) (node (lf 3514795) (lf 7453367402570055188518) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p36714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c93553838b5a177a9c0c0c3048a4b34073537f817200f40dd537d905a182210fc1b7037a152c10f537ba45e06f42a38366a6f3086c04a808d00ad1d2e3a58160a6ef00ac19d537581ce20f6972833a8e7b1fcc39e80e48eb320f43ac4781907a1e029b9d24f04894dc6849868b21294dbe2d685d8a6db18249b5c33b26d31ec441a536781864ce29b2c19106494d8e9738834a6c300f49ad81baa6bf00e40228366a6bb01142a88356a6b70254048801e86770ca419d53599e9642840938ea6a437045c90d5357883a10dc2198f8ca6ab19c426a86ac88230cdc2085353886e10cc78e53518622023492f534f820a04ba9a6c42b23a91d1e3d38746a69719cc163534988f611dc4d353478b52169c294483b907a20ea4adc95b126e0aa4499495b85560ab44ad534590ba0ab4432534180fa053a6cbd341268a04ac0968d96a68b36f40938daca687151c2b753419b6a36840948e28a4f314a42b792a724f14cfe7ca841f23ad4cf67dc91d90852482299dc6c50d9a1aa299cc32900560394972833a947329144e682d1147110462fd8410a66f0cdc1988458a66b043403d8146a6671bec2cd86aaa66313e431c834f08e14cbe85b8f5108524372208c0d908214cb60398896a6570cd42c4852885930c3416453298072015a993c57500b6146c0f088090ed31e643b4532592ce25141538986a647033c20940198032015a990d31726354c7e079931d802e015a98dc03903794c6627b84f908194c5e2a7854b0dc14c560f282c6848b06841225313866e033c20853118ce60b2293cc6fb24f14c3e37f8322a61b0cdc208530b8b3214a2984c53900624c1e2b0804f260b204c391c7f30e45487e36c86d7243d1ed62a381b88ed71ed43b553038106084a165c30d05954c06186867305954bfe0c7807d016d08861888220a5fb0c2c0c8831ea5f714bc2b041dd833e016c0ee52f9843a4bde2da85b10a514bd604f8880a5e7067c02d81e28a171c1c28543278e160c9a978c52f06754bbe9778deb01423a62977c0a3014e367a976c6cd0d861982975c6e70d254ba60cf805d03c51ec63f987b0a5cf1fcc39e52e58f661cfe3cc873e8cff147428f867ea45f154491743cf89ea023c1e752e386161c2c0cc8322a5c31c2c96fc19906494b7604680b6a5b70bdc96cc6ff06494b5e3758318a5ab13b437983e70a014b4e0ca83248d6701f403d86b3007a007a968ce9d03fa425a967c5e7086e030c0728245259b02ec39a52cba54e1be437052c9866613ec27c8356a57b1c2c95e52c78ca2195c37052c5886e0392961c05d03c14b060f381e9070d1dd62f384370186182c9278246817720fc3ba40b58176059c05a52bf845208cc46252bd89ea066428552bb81b21052144c30705114ae638e87aaa4f70c0c93d52b7866600fc04c8356a067067c0d09032a56b0a3c91752b3803e48cc12a829ea56301941c152af822204341c152ad8f364aae429876aa5531fdc3a1c8470e854a9e337866d0a514a960ca808d01714a8e0328384a543434c1ca90c0a52f4a848e8929723854a869508397072a3c02950d1ed075e3bca94fc585070219d4294529d86160c9a94dc6550add4a66083848ca52f0e741ca8ee4a52b168c11485cea527168c0d28212a49b13ec04c924ca52301941c3528f8cea0ffc24f528d89aa4a2e17f86b0a5134a248e883ad1e014a261d583b11dc94a1e80883af1d114a1677e91ff075e4732941c08d01694a06276818d24f6140493fc7a30ffb1ffc3fe527d832a02e293dc18d0639056e18381a50b46084c0ad828aa4f3169c370450789ea136428352778ad619620a8c61b0d59053e0a7816302a149d621f80c301cd49ce29f8033068d49c6089801e8e3b210438e526f8b5a1772331c3eb08a5197e33186c50cbd1eb63d6881990722062936c68b0c151c5638a88330c1549ae31e8103053d49a62ea85d30dc1499e21580c501cd499631e810308dd1cee40f873aa4c7193c32986e0a4c316ac2ee525f8b5a088292ec671093d496e27a850aa4ab0cd492a52598a8e495e14a85e1808206f22edc5db0d8e178292ac58900d60e12929d2531f0e09d47b1525384f609b47ba52518cf60b1a923c007000a491a064c0cb019205fa927c775107e20b2926c5b7079d492e18885b704414926188821ea42713ec2db83d28d6704cc09c807b02fe032490946b18d621b0c359521380fe007c09981392425491e2f38244a48b13ec1e747bd8fe61ef23dac85310411c4638887b4a487001c000853b03551f1641387c4a47f0cc491f475f907e1d7a920c5750ae641223edc7150fb520362b087138e2620323bcc7150ef11ede38987b68ea721043a9523f88a20cf210dc311043548f63a988410ec11d4641f8750a4771ddc3b1c8390ec548e629d8560a46f1fec397c8270e5d48d607e8101003d48ce07f80fb003d0c961858324a463020c11580aaa45f01140de522d8f12214c421431b86060c6a915c47b08ea26aa914c5c50b8645e2913c16502da0532912d225229e0e5c8af522587360eb48a45223821a04441c35221a44245841d79148a4430e741cb9152a43f04d409d817ea43b059c0b7814ca4371b2c36181eb0595486690c85c30b7e428a90cd0a50b8a46ea90bd21720fe171489952178b8616fc83e5215a28616fc8a25213808205fa908c18d0631) (ReplayFast.packedGroup 6 0x4fea981d303003d50ae9818056a85305bc05c5427832e142aa12c59b0bb9508e3a18130a8430444267814ca72f06349cb541f82360b22950d2a1215950760cb86fd24b5506e1a683d0a8330d241b054178fda1fda18dc31b282b04c43a287a2a827164c97c53e382ce496a9efd3e303ca0c940b1816727bd504636793bca81f1c24969539b8dfa4e6a161c105058550362d192750ed61732a05c10b021a007a161c2d505854b660ca92d8a81304440a654078fda1f22a02c6c50d9a1abaa01cea71d3a0e4c75054018c6a1b829ffc36f27fb16941de53fb8cee0b242fac5f50dc14fe60c893f78e120c929fac6c704414fce9f983ad073642aa9f9d0b1072e43129f8c67b05954be604185a325f14fbe08282d102614fb616b86eb06354f1616a93c4a7d7020c11580a8a7d306bc15086d504454f9e25f93e58dd214029f1c1e50d861b1c165816f27794f863fd88250e5e1fd495582350106168c94a8855039602aa9efd3bd0d9e0b2a161c66905854f763838508a7b31bac9ec53db8e12177a9ecc31b27af1a5440f879ca7ab1e6424553d382ae4e7a9e8d2ab0e594f3e335836f09194f3691982a0a797021c1df53c98cfa128a9e3c079003d4f1608284bf030e1fdc3a1807302614f0e1158083273f0c6c9cf80a8a77f19dc9df53c1811602e29dfc11304ae0b329ddc5a3045a4eea9dec1e524914eee9d1882b0b994ea62c986e7098e041c333836f0d2a4ea4246484f8d2a1d1e3a3884ea773023497f53b7869614a29dac03903754ece1ae80b8a64b4c9428053b18a8e06ea9d7c19324b54eb608884a0a75705bc05953a98f3221329d3c34907994e961a483d10ba31b5423845cb8ba21ad42e553a3830a4e8637a831aa73f1cc43d1539d811a49229cdc4db27194e660469386a72f1bdc18d927fa4fe14029cac8250b9d4e4e1d08e9c90571e944155391832e14229c7c19724b54e360c98508a71714049c4c7fd10514e1e2d69248a68b16dc924533f8b4a084a997d357265d4c9e3ed87aea64b1a5440f87f683330c2c0cc47698ed21d3298ac19125394c0e01a803702fd201e2a2856e82c3058440352f981521734399c73310554bc62d583d0a5af005402b52cf8a6a4db2962c5ab0bad4b0e1a484709067199c41952c18b56177a95fc02b26d94ace41285cca53f16b410e478d8f1a200294cc19f264d4a4e18792b2a5130c4497c477583421dd2942c1a1259d056e114815aa5034d5c99f527780464b1293ac22925250c0e1819280a4634a249425211804a4bc242bd34510e52156184930290a70c4498a485192b64c92423c235257d211618192d6908315dc961483f8e12177241cc335258120ce2779298904f0cd494f47ff805649d23f9c62f24ed054637c815084830684120431d86060c72108c3090421077e0cf81de83c7067c0f141e1833e07823f7c18924611406276850086830cac1a0434786560d1a145c307051506b60ce81ac835706740d542138612084a146c307051908561848214841f0c2410742478342091a121c1a104851e9e181921086330c0c18c431786060c5a1f9c32f07e50d0e1958342868b0cac1a243ef865e0fba1fbc32f07ed0fc619783f0891313bc244448d89de12321dec4f307791d263d387488f4b1e9c3d2478d8f4e1e323c2c7a70f091cce3d3873282c31ffc0b047458ffe1d123e6c7ff0f991e663ff87ee8e631ffc39840138f32004a3cbc7990f2d1c963cc87248efb1e643be47178fe61c5a3eec7f30fb9209641388248f97209c3e5476d904e1db23adc8270eb5207e42388448fdb211c3f647c3908e1f0a402c85310091c6642987188fd7214c3f547c790a61f1a3c4c8530f111dfe429877e9013207c41947e7903e1f9a3c9c81f0f251fc641c87f08fab20e43ea479190721e423b9c8390ee51ca641c87288fc721043f147d390821f4a3b8c8410ee11d3e41f874e8e1f20fc38747d7907e1f5a360c8570d81201e42a86c0900b2144360451b900e146a401c8050a351d3e401851a8e9b202428d41618e9a05823a4c74f02c11c663a4816080271c6400947178e2e004a387c70f00254d2e226938485830c1416042c3860a0b0a245c4ef09150f0627983c0877713cc1dd43bf89e60efa1fac32f07e94c3e186934aa4bb13dc92e450b89ea142a193c30b261d06660cc8326a6230c349885323866e4c8a95ac55125694b560c592d4a4f71bdc93d52e98aee4ba296ec19525b94abe19a92aea5630cd495852bb8bf64aea948c3352521141e0c98506a5470cd49515273865649ca947c4f7251d497e188925ea4a30c34928421d86220872111c31104450f4e27d83d2867b0cd419e449b89ee126a9c2c33106790e2619a838887070cd41c14381866a0e021e6c4fb07990f2e27d83ca87a313ec1e8429d861e0a72150c30f05410a8e18782a2881b0cdc20642cd861a0b32163c30d058d0b1618682c4882b0cdc20a440f866e103a239c4f908e511c627c847088df13e4237429b861e0a6a14fc30f053d0d5e1998356870b0cd41c24387866a0e1a209c337082511ae27c846a88db13e4236432186160c82191c30b06450c7e185831e894713dc251449f89ee127a24ec4f70939128627b84a0a4470cd4911450589ea1412281c4f50a05142627a8508a6bb0ccc9ae5319866e4c6296dc19125b5499627c9264a4d7)) (q (ReplayFast.packedGroup 6 0x31c40e0820918ce082c5114c67861e0c4450f4c63818a10fc0158c5f824649b25e4cbc919e207d464294ff18bd2f6e12e826304d22f6c67e8cdf03ea319ca7f8c9a97432e845ea825d19b2098c67c81f518c63254a7fc31502420704188830b29fd2e861008ba104ba2eb25d0c26303ee2e84090831106162ec45d181c104120c545114d919b2214d42988bb50402347a6c8d50b0a6609a45ed82011b21542e1348d24aa13107c0725507803601faa82c4a309c949b621585e524d9540e3238608aa0310d419d54ff8412288aa7dc53929f553f602693050abd53ee2e2855e96d32da4012802117692da65be802916d153e615d8a36a5734ae419d54f78c821822a7ac02506764ae402647698aee1da497454f383a600943d98725009d53c628e859ca9df188ca76c5230b3953ae117944b0ed62152a74c237045e29d2a73c57d25451036247840ca9cb10fc9b354e3813e0132a70c031009d537e2c4806b03e153762e0855e985315d43a74121824252e461454db818630b4a6cd36324ed30b62968c2ca9af0d1c28a83f2a9ab0d1c1f994d38fb61eea614cc29061e0c443da8368a9a30c3c18887b4988b1b2c18786d906163112a67c52d0c8a4c22a64c7210e760392624c88505522222622c2b90c3e1962616c5e7154930a61878311184b154402281be984315b432c4c1f8afa4a425f0c41727092e7600a807e96b714e41a04ac1891e4a42555c5c114852a9632284370c111cae2f786228603112c9c242bf861a0c3c143c0d90bf60962142c57d0b39083640c859482431b4c18686cb06220c2c09081f5040207f46108c1f188a30b41068c2904ea097462486ab184a1a2c15d8a3b14e20894560420d824207f461681f5183e3084100830d0dba1b2c188830b062a08341348c25057629ac51982290bba2af2106cc2d18420c5462286d30dba1b2c188830b18921aac3458a7f148e08a42ee8afa82432e745528be1004e30845558c29299230b417d826304f607fc0f98c251892311460f8531024210dc2f380c3299a082e1548c3882474d8c07241218a62030c5ce802716b60c34180830f06220c2c3958121024610dca658a331462288c52382bf050a0a1c106820b0d0a0582a65c5e70186532ca66c2450e7a1deaa65c2ab187303949b186088e57009c61c872b0e76037aa64cc2918422f845ce816902e20c2c1678127062a051c48f4aab98422a945f08b9d0da60c340b4817106220c2c136827504ba30b40a38c49184a049ca6489c513c2274c15d8229183e27cc0fb933315563112a64cc2d061a0c44a6481f7183e0aec4e1822513a153266248c2d0da61b2c1888c450d561a2c4ee8225139d2aae34589f6954b308413c8c2d04ce30941398c2904fa0c34365830f0db20c2c18a94c9155607dc60f82bb154a0aac32e8abe955730b46148c490da61b2c18786d906163114355868b15560aac32e8afca99309e46168267184a09f462486d3061a1b2c1858a330576307c0fb8c450d561a2c5234c3980b601d40518c38a5e70aec2ba92f2a98f14e4a62c031068d530e36586d90cc14bee29c92faa98317a406383f2a97f1b2c36c865ca97b179c30454bb8d961b6432c54b9861e0c44a5bc039036d512e2d1944aa96b0c143348804a9671dfc3cd539f8dea062411b939e8bf3102423945f58bf217d2a58c6690d2950d600f935b286952be0398183026152b630a92f6a957496ca54c1672489529e387873501c94ff604393fca94b49141e88379276d528e36286d50bb15286381865ca93f0224045801ea71b1364381938c8583041433482c085d70bac980549d8c760a8aa4dc4a906de0f548f4549985e60c92145c62b01f20a2aa34c195011a524ca349248a92f12fc0985495898e213aa49c1f525b952460ca9482a91f0adc382929c909f0b54427548d85da503aa45d233003e092c14f54698d8e51a2a44c24f0591521e91a8470a90b18a4145548385da0c7aa40c443094551fea3f91790c92483aa3fc6450c9645f2a3ec10308e551ee255892ea8f3199c99254778216051a069c0d701a605faa3ac40109c9284e25d84bd0952284aa39c3f908d551c625d84bd125d51be077801ea8db03c40a3546b897612f425b8a06a8d30bb41924acb8cd2199c565546785e24b62a32c10f05ca051aa31c19309b21412487d463121e0f5447a546387c60f6458d5461861a043c0bf545f899e1422a0dc0970b56506aa2ec6770cf614a2a2bc9bf095626c25a9d45716a5516ea2d8b5312260f7458f545ba8b60f9c1ef8b1aa8b7243c1ed88f4a8b316dc04c83d0a8af0f5458f5455a8aa243c1f08912a8ab0f8c1f28b52a567131c2c986e7030e0f849f392b32649504e0c186e700e6504aa29c07303060f8c9f39237a46e02a2a28c095035e0882a27c3f908dd513601781ac8f9f16dc3e7544b845e1732a24c78b025d511e07d829a8f971f2c3fd4785820611c2360c7850d815116042808315094c963749324a8874d6c11047cf813208823a4c7490f9d510607c862b02c150fe08a817ea87b1b0c363943b894250e60b792448f171d143c5484f820a19a44278130a5671fec35c92b2a86f1d1c349543583ce4922a19c16f094150c69738766a7bf0b7c9ef534581324d12a16c7170ecd02ce90e814d285a02caa17c055003d4f760c993dca85b0154a0553fb861a) (q (ReplayFast.packedGroup 6 0x2402aa4c2790d55311e1dc845f1319138e69f935d188d050e0a184f509ee113c2715539888a54e2aa1cc01072230125fec14709c9198e331954297c713e427d853b0a722f8c9ae8bfc8cc7198c1cd94d4aa8b19143258ce0a9ab0e9c6a34c3789f213ec29d8539186e4d7469647498e920ef29bec26704e6328a983c4f909f614ec29c8cb398664d746824c4b8e9e4df25dec4f909f6312c9ae8d42971f13e427b8bbc8cc7551425384f909ee353c6c5852d2a92105ca6a8b8f1a32198c6b98337257632cc2f3864526d9198e6a795452a92129c6c594d50cc62e3e2538d8b0a5a1b2436b8d511ae61964322954b09f213ecaa7845f1a724d741ad8c41171e00bc0e59306aaa31c8c027554f89f213dc27d954d96720dbc58754d5882e552c00080050052008468c8b8f1aa20d6c6b98d390bca117ca6a55499a9e4e14aa4554b89f213ec29d85392a8f31049ae8d38aa8b550c91f95452a8e55261cb8d18aa8f0e6caa2cd4f075a342aaa1cc0107363032aa0c4f709f64ac2a9fc7110fae0fcc1f8851506de0d02a9ec0330a7e0d12933c5e51336499aa2bc03b25914c66223953a8e2b1c543d74d8f8a6a4ce26b3c6a309ea13dc22784de9aa31124a9c4c9389f213dc27d83830702006c2918414952f08b454b49b384f21aba493c4f709f60e2603585890711138e35384e2894f13dc25384f513661a0426f8c931ace54c46a889270c3e304627a84f718220dbca2b4c1189ea13ec60849b39366359e6b386db0d9213d42eb8d819b020f541eb89b49b0313d427d89911aef0f844c94cf78d6a14024d9c4f709f654c46a88cf713660dbc4cb4cf7aa62354425386a3124f324c36484f50dae13ec32c892706de30464c884791329249e27a84f7135e324c36486d70cb24c6225cc4f709f6249c1b78920894f30446c084f509ee12e44b884a702d605cc67b8277029533de6088271094d3046a9e8c111b1e360427a84f7097225c425380f104de54e467b8d770d1a108c4d1553d9b0213d427b84b912e2129c0b5817301ba09b40a5547b89f213dca9a5457935e4c6623c89b08973129c6c086d10d9205ac0b9826d0d5a09dc0a584b899af03944cdd3630c15129e6c086c9094e266c36886ad05fa335c27b84a9097a249a66bc4f509ee24a425989ae9337360427a899b095212c44dc499b9b0213d427b89af097626ca253cd8109ea13dc25384b912e351ec4b0c961135e12fc4d94961895a12d44dc44b989ea13dc3108617263235dc20c899b133a12b449144a799ae360436881790d9205ac0b986d709ee12e467b8323029a052c078826b2a720a7c1648d77094e1abc60f8d510832121c4cd44a789ee129c4c0897105a626ca25cc17909ea1b5c27b82fd04ca0bbc14f84a7135e25844c089b3055212e44d8861f1335129e27a84f7094e26e44c18963095e0aa44ce861f136d129e25584a7131225a44d182a90c3e515a97dd2fb0a0154de3f187aaaa6713d427c84fb2a6623fc1ea88eeaa670f8c27a84f909f60f645855395a72a0c72a49c6f307ce4b5497dd3890b9d324e27c86db0d92324c97d89a8992713e449e86db02fa324c11a82290466223c4a7897f292649229cad3950f414bee2ec84fb09f2263427b89a52a620dbc6a84bd3841206aa5d5d53d04fa54f45e9852f17be10cc32292fb26da54cc5d58bb2a5f713e427b85e30bca2f345dec0cf08292eae297953704ce2ebc5d58bbd0bce4bec3048809102154f65e9852f173600ac21a833b0f5e1eac40487132a7a2f7c32292fb177a2ebc616825d175554f65e98b9b005614bc21a833b0f561c4ca9f92fb177a54f2a9fc64b2a7b09d45d7553989f213dca9c553b8bde4c62a9cc0cf081d54de139827504ba2e6c5ef8bab005610fc633c5e701860cec3d487b30f5e02ec39f8c66aa6b0cdc95d4bbd839e2e925cfcbbd26ba2e7aa99c02b04f22e6aa98c4f709f64f4e2be8380a5f714bc27c84fb25f62ef49ae9239173d0c6e26383e500e6060c37382d7046e4f4c18d552f8cfa046c165540385ae0b544b552478a6a20b441a80bb0f62491c19d53f3a7e6500aa96ce671e8a0e5c7a0531185ce4c42a3dc92728f624a2a95c7010cc14b3606185e701ca4b3412354dd83a253729d5c163275554a62968aa4aa4f00cc0d555258fae1cd2a91c7dd0ef55486322847caa3f049c933551d8afa0e12a8dc6030b261572a8cc6450ab9545e28e81baaa2b16241c355138b823d12a88c4df022213a2a87c0310689542ea85877aaa1b49b4093883525ce499aa85d2e724ed533614781bca8fb1cfc93b4d91a9a60fc267ec06900d60b2a67cc63d28f933c61ab803b06d5337e0f5811705891d560d5823b0ee61d52669c48f2645319e4048c63848e1ffc16a860a98bf20246164bd5872a2f525f8c18506352fb606385e907e92b36007824693d72b3456984ad13d5206e404881a8e9b091c3be874c97cb02ec3c74bdba6d6182a5e4c5230c452e86061802b29992e5e28a824484172e841338d91057e098c12e8bdb0416330c5f68cd318c63302105cbdb04c62e8413482671b220afc1058bb519c607d462a94ff18e9082e1058b9717e207d45f294ff17d1082e365858d0da61aac5e4820b018a10fc0158c5f1761082e090830b03ea082c6298c4d0d16070418a8a46841703142f2843f00560484188830b18c6) (ReplayFast.packedGroup 6 0xa94323865b16a209fca3d8b81065e17942158609147220b25a8c6df02fa05e436b826303e60a7c10f4a398c8e155427180dd171e05ac0b9892718b628e43318147040234fa493c92703ee07d46968d3f073a2d4251ccce902d60a9436483230da205cc1658a39039e31ea552c55528ae30d401c8aa5173651ec5d78b8116ae138c98d93b5040e09a45de86470bca092c1268bb30a5a10ac3048d05105a0cc43af801f0a5201640f3857103c2316a5d9c5e50a5e00ac214936c973f0314a844aa5a8ae30d401c81790dae08fc552829f03792a96a2b8c3526362ecc13a8bbd0a5a30d42f38b9f017620b45524bafa8ae2f8a5cdc4f909f62e6a5d2c26d19d12e7e140828f195e030c1224b8f8a7214ec2aa8b9f174a2ef45c79307175e138a5c7c55509c614e429d8ba5177a191436b85550d9219645cf8b8f17ce11044d04be789ee26c427a89b70952552a5c7cb8f066214e429d8ba5177a19145cf850d0a2a182441a92e70a6e1b6c36886d7170217f406280e5004e2d4429481f5040255042c54b8f84ba2e3a5f1cc35007253325d9c55509c52ebe322850d0a2a4afa5d5c71d0e6d2e9613a8b8e973f14e429d8417174a2ef4a9d8b9f1702106c9834ba58aaa10dc2714b9f882e14e429d953b17021064180954a971f1554271853b0a722d5c32586d70aaa1b2433084f909ee13ec4398b8f018a030c5c092bb173732bc9ae8c26971f14e429d8b570dae155436486610c9613d44db84f9135611d427b89b10a1a145427d9339260e30442548c372a964ac41808b51177a009c091c12315492e0627c84fb187e4d7469a4b6f89f213ec5c0935d16dd2d5e27c84fb19924d746154b5189f213ec5cf4b4f833e08244204b398e4a1efa579c45f16711aa65d58bb889c72bcc25384e30d522d3c1008c1706022fe42978c9318122f8c27b84fb256230042b9832f04f609a45f98beb034217a4063874d057607d45f34b4f95e61aa45a78201182d2d3e2c68af309f61aa427b8c1d256230045a884a70d921b5c32c864504da2d3a5a8c4a715e61aa436486d70cb630745f7864709ee13ec9588c01040207f45a7cc17183a1b4436484f709f62fcc355868b16460dbc5a84af38d52080427186a902821b4436484f509ee1384272844f2a912a5e405855c93d71aac27246a989c6001c3548b9a9367107459546a997564d2c5dc4663833e14ac61444e38da21b2433186a913661aa433184e304fa27ac6ca8d8b0d1e33fa4f5c9eb0d121a34aad49eb9b0e1a2c13c8cf489c71aa43318007094e1b6c36886c902d605cc2ec8ba513d6138c5e88d8703fa07d42e0832519ea31841658afb15aa0c5415d937c93d71b6c0be86c902d613dc5a785c117b207f40fa832524922a5c57944e3974a13e427b8b570b822f6427181fd03ea550467d8c651aae27ac0cf832d066e4aec6a88b8f1976348c2f182bb0a5e1da25abc4f516ad2e9627b84fb174a32646478399256231f25abc4a916a927ae6ab84871af51aa66068663182e001c5cd84f709f64ac41cc8c008cc7001c33182011735198e331820117a1198e13e82790da21b2435686630726129c36b84f704e6196c1008bb917662f7c5d78d510d1a191c5e6848716a1198ea988279094e1b4436484f50dae13dc6a78ceb04fa09cc3568d5b0cb6332c346864716ae12a45a843ed818e17a43a64007800e54c41f68663000e129c4f586a9183a19144938be70aea067c5f1852b2532105c62c844118120cbc2f28c4a93d70fb433189eb1a324a669c28c589a33112c62c4c93888654ea62cc3af17f127ae33183ed0d530ec460643ed894e198c2958007124e13dc27d86a913d654e41f68c9318b24c1c68a819f0aea0cbc40192990f6e081c1c18381002a14749648d0508be49cc0dd8c328b1f163c2ae4c93875e198a1f6c3af2a720fb468a4b598d12180a4f5c6a9075e0ec468c46a9a47e4e1422686a90762362a354d23f270a01bc25389eb0dae48fc36486590da2113435484a70db617640be84f502d613ec05b945b1ac6320c34485c116b127ae13995448cc7001c03784a7182e198c29789eb1a45198e2538007182e324c6bd892718ca138c03784f709f60e042b889eb1a4600a433187a90676109caa94663833e198a4f5c927269627aa6b3c2090ea927ae6c38c650da21b2427a816b02e613dc13e8d950d5209e413382cb19f6053465d82bb0d1a27aa271c4f909f614ec29c84e28cc70cbc3a785e90bca32ec1358d9487db17a42f28cab04d634a2004c5e5084e182a003c6632a8654e403784a71ace001c00480292a9e4d2c6858d15260e55541f68417089e34a429685e50c8a07dc62c857718950fb6a9c934b1a2a129c63c806f02fa05ac68880b70b8a028c1f6554f8052557c9a58029073a342a1f6c4f909ee0fb26b3c6632a8654e4253954f1ace55646bd85e5083a5574aafd34b1a455576322852d26d9556e13c8cfaaab3198caa1934b094e359c29695392ab2342c68a9307065a179413c8ce703ee31640cf87690576099c655555987460e5c6a35557818e091aaaac4f502d605cc27b82790b36137ca3684e49acf198caa1954f2aa655546b38d5a99ff09e467f5555872e4d2c6b38d28aaa709f46ca554faaa60e749c2954eaaa7198caa1844d073a553e1d78d0a921314ec01781cb03550fb647d890907da)))) (q (q (ReplayFast.packedGroup 6 0x11bc1fe949eab3710142fe55998a3e148c2dc559785de4b82acac16508dd564e268928eaa971884aa54be597ca0b6aa0fc251283d564614f829d01fe06eaac7c175017156360ba80b6ab170fec237412f898a04baac4c61d0cb9561e29285b887db06841f65585869211aa172c10f05ca560e12482c8ab030ce41b3557f84c61aaaabec5410add512616082d5020a5122abdc3492abd309e2d98c26aaf30944164557787fe3182abac2750d5555ce36786d507f655c630c85fcaadf0cdc199846aaadb040c15192652ad70cdc2fd85288ba305942e85569849a0a7aab3c6c70daa184cab2c2b30cb9558e20284e0aac308fc2fe555f87f611aaaaec5292ab70fec93255598c021a4a93fc47124fe11aaa03d1a1280e48423a3c4a302da11ca097c6930e8e04ba9bfd3b526fd555626a93ac95030f8c1ec8a80aaa7040c15153f985de4fe23abc03b07991b063ab950c8c570c1c31586c10515553e0b1849eaa971374356554989ae116a93fc0fd08251e9e37b927f0f4d551e1a485b8aa8703540bf553b9a32170c80b820920d148869108ed11d860e5476351778d1e1a2c8bb523da47a2102a93c11b0226104aa8fc1030541416e213905aaa1b14fca9352b782ca496a422c18505ae21127f7d35d256e086a70dd22922d217048b34a4d949a0f5452e4dc79fde386c0e28dc69fdf07440e18feeaa130ff400f550388f22baaa75d4eb13752b7657a83d515b953d602281baa8f30244a3c48f391e60f5448654eb936a11ec4cf54dd8b824742a66d4cd0b8a170c7dd54cd9f5617047d454998d8e1b5433047bd807200dc151423984721dc43b047578eae1ef49395497814e53d2a3cc06304354c160ba80b0809b4c14026545f832a4a72a2dc6c70daa1962a1fc08d043550863fd88250b8d504e0c78146a7ff00ac21f93ef8bce4b3a9f6c0bb048d4fae2f380c3048d4f9e0c780b0a79f030c5cd43ed865e0fb2933c42b24cd1da61968768a5f308bc97c52938a4e4a4a657c635195d4f0e296950296b314c45ac53bb8a6254329bec52b29b912ae2559478a6e7168ca75536d830e525a990c3e528254c1e37a93baa57f06249e152bba9724c8294cc433197549d62a08c4098534d246144c178316305a915c0272a3d484604393fea34304249e7500983124faa6c5c30924e917e631a85f885830b541604d7b8326517a6b9c18527d9356e0c994209a7f061c9f34d3986524842420c19f1081056e155862902b51e9e37b87a69a6b023c9784d19a0be08248074cff82c605bc05b4cfb8a7214ec8044cf580b633a62ba81e0997714d419d4cb3891e0e1a657c527246a007c1a884708167063c0594c9981260f323c2c63d0f09323e2a085430dc131ee0c89498851318a41444c6583ca54ba3e5c06300be49221dfc5010f960efa630c111093d316e0c9850498b31b5436785fd268d312e0b68165029131062bc8528807f00fc0bf4c3f856606e20d5c53b035530f627d808f02fd21ae4358528986f06140c4887e986b30d41d58395234130d68c38399230130ae27684f1167d30a691589b6984f16bc2944c238d9e491260bc22f01060f9c91b92d486071bdc1814c11810a0f7c2d083be981b17c43114c098df21962600c4f7287d2fce0cb80b697d7187c32f4be78b42524a5f1c18527dd2f3615489b69737179c12246a597364c645e686a5060235ca352cbcd02461a945cd845f060205f40b58d63016e54ca59ccb3900952f3609186a5173613d427c816b02e613dc2528bcd08be48fc0a48be3097a12cc59a4be389ea13e427b8a090952282a5e6c6a517364c645e683a71abd1a965cd931902461554aa0830117c61a946a5838d1abd1a9698c8301247e2f8caa084f509f205ac0b984f708be2f9c6a38487166a12f41cc84bb141235ac59d86a502952f9e36d86c909ea13e427d84ff16160f5c2ef8b3c97c755046b98d4f08be1b6c36484f509f213ec6b183b916160f842ef8b0c977b1f5c1f94bb388be53025d7c2750cc12e6e091833f0aaa0d825c0c0c30bce4dcc61642eb83ca0baa51cc3d71495249e4938435086e34a2493c41f17c2105ca9d84351a291b7e14f832310a1048e091852f154a4e14091852d177a14bc552855509c613e427d844b2a8e112c06e8bae82472e6c1988bb3177a28e45c084170aaa138c49386df16de008c0914bb397362e042aa84e301ba13e427d844b17664d7469c8baf89ea05ac0b984f7175d2ece2aa84e317022e6c06e816b089613d40b984f718822ebe13d8621029625c25cdcaa51702105c2aa84e3124e4ce25c0c5550dbe2d469c2836a955713e427d8c7b26ba308a552c4f909f632ca493c0c501862d445c085fb17351b7e5528c350072249c0bc86c902d61b5c13a826904f62d5c191829f19d231ec0db86df02fa1b242aa81cf062a087c0fb8d3f26de2aaa5a8c4f909ee02f4062841517012a9627c84fb26ba30f455285c518452a9627d84f926ba0d6c619855509c610d4297802b06761eac3898927171e1574325827516ad249e552852109f213ec2aa8bbd0a5a249c9ae835b186619145a84ba581ba138a5a8cbbd086628e495f84e2947313e427b85e50bce2e0495d8b9a924f30d401c8bbd14722d5c2aa84e304ba2e6c06185e7174a30b441680bb048e249c15d8c5a9473155427180dd186a2ef429686c90dae) (ReplayFast.packedGroup 6 0x2d440fb82750af21b3c36d86c70daa4d5c95d82b9287e30242a085b8a6af58c413a85790b1a0a94159957d0daa590425286c7271e2d4467887852bc6552c1eb83e1132133c61ad854906660154363938f19e216e412693b92ac533c62a48cf12b5216e2940d28126ae10d420d8fb2acd35a2459755a3a1be438c83d8b811e9552ce01c9658a8431b3c36a847326d705b424f4ee788563b9a999c1172c2149ee29a802b087e4dac3064a4d874e0eb48564a39949a0f8451c4a89844a08cc5444a83844a2a0a3e9c2fb26651c9e3e98726966f0ab44db4acf84ba0a8a559c08d0161152e2a581b8953350844c2428b90562acc54c8acf167a28540d282d1051652cc18b482b905658ba2e4c5c915930f844c245c98b3e49ec3cf87a30f421e043a28799104a1724b4495e515922594ad1895295932cdc5068ac9020e19acb348be2ad13267cb43c475135159a61c8848cac97592c11282331531552e2cf96692a965744b16898327171bcc9c585ccad071b54b4156858daa214442b9683aad20a842a5930aad03508452196490f4d59fe2209384ac8f591c520567d928624dc1168930acf7251423c893cac5b58b4b17567985420962b3bc249261d59d61f08942ace7290452e8a352c51508637994210a0159c6b248a42acdf11c4ae4566d9bd642440e58fc4aaff1b3c36382692afd55d636786c704da55d2b35c3d7163520ae41585c8a74358b49d05669ac6630a4181899ca7df19149f7562d905658b25a8cb510169599e0e38933850624cab32c5352cc50bc60ca82f1064d598e093926696a32d44b139608acc3289451f822d14a9597e7b28f75084e3db2b2ed08521260e54844565b818a10a499c4b51ac1e1874abe862116a157e636786d50a9606f4b2c95f925ed558e36786d50b6e4bdcaf085fd2ae6558ab2cc54b0375595e01292ceacab595421f842922e159568aa842b229936ee2f285e71c0936deb2a8db71b76109c6e05655acaa10fc2148e54acab38ec2158e34aca7003499c5651a16e10dc7a0564f888a579ab26c2291295592e57a822914f1592651b82d11395591e52e822d144d58e61689638946b29044e482d11469591637992faac8716bc94895dcac831874604563f8d8e1b54ac4563d805610fc9674fcb806200bc7e556058bf65812b12c38f074242aaae8d6252ba158ee36786c70d56185c6135639820a2fc2b1bc62109c158d6768839122c158ceb158986aba357444c14bcd979a258a7d7cfaf084e3e3a9eac1070cd64f52b18c6cf0d8e09b413a86acab571b3c36a95aaac5f1bd418e562bac56260ab16c6f50b99552e17e86cf0d8e552a9c4d3890b9558ae23d897c8b931bd42e456298dea172441593a0a6934d24adad5b51339589e199833106c55896ae8818512512796b1282d305ae2792b12cad305a22862174c10f05d20b2ab11c0cf0bf958863e187f6ac3f0bec36786c70d561e3630b92f6858734fc3c682c2abaf0454aeb47558a7e1d525a9c50115af0f845a94a1d943a0b4c16b89e8943b28741688ad6ac3b0ffc274561b872e4572aa3c5492a8d586625d8500ac2f227c4755601ac3208dcb0054b187223b0246ccec9013e3852450c0f1029d227e44f88a105aa2362916c59329611e0e91682c28edb1db43c1489f85a60b5c44f4b1987b22c62a74d4e92c2e2b8ab0cd60104562a82b0bc22b151158568b3864522d5584e2bc859cac230b8c1654a8f951e23aab07c6cf0d8e08040fe86aaac1b207c348560b87c2239aaf8d5f1003d582636795c5268d581e1a48784ac0b03642095603845e274ab00cafb045e29fa624cc49112d0efe37483beabff13649ee55fd82c61422547c8d5045a2452471ca8f11c6232a486d5fd12192a3e547822f04562baaafed601046e57fa547ca77046e2a3a486d5fd1219238e471822d1201580657a822b153157fe1178a78abfb233c11688e4aaf71b54abd8c26abf70d3402355f9849a17f2aabc5e72aad57de17c80eb028d1d1e36786d50e8d085604382148eab00cc3aa55f59ee217147b555f385c6092466f55f18dba1b6c0689542abdf07ac03655ed832e023c05b55eb89a22602ac3c3332b0d57a64f88abb05aa2bdaaf3c0cf01e5579636786c709a2188435655e3937657944da55c9abc65724ae395e588f226a2af1d5c92b8e11e44bf822d129d57862a48356abbf46b42e091aa8957164c25555d7abae128aac3c3352b0e577604783ccabb71bbc3788af4abb30f841eb89fcabaf128420084e8abab022c02355b9808256e2ae9c3fd08dd284625e84a9142157460c68187123d573e27484e50882128aae6c18f00fa02c2982c16526095726ae489baab972bec4f982d5157957264c3822d12a9571e4da8983045a2542ae2c2fb0c2e4ccaa43d56f290d563e0b2958eab87080405a55c1840a0b240f84add95ba0f841eb8adaab0f1484ac355b98dba1b3c36d86c72b7156fe2c08384ab7b018402f817eab770f8c1ea88b4ab734c5c0df55b788f2238aadac479133156ce23c894ea853058ca14531184924c440b6829eab630cdc1988452aa130cdca8455af803603caac6c1652b1948b691694b094e70f6c53955ad85e24b82abbc4d32aed56ae30b85fcab5356a467c833325ed56a619b92f6ab4f33c41b055a5849a5642ad1c1a50515568615b8198ab3f1b1c36a8c20ab3b)) (q (ReplayFast.packedGroup 6 0x13b405381d107d2203c2b256e7802e03cab70d521085e107421b8d851af255fc60a552189e213b4a9056df89e213b43f09520952f14e45ad86450e222a5ab6ec417088235046bc5537899e316a669c4f109da191423e8417086e10745fb8cd31a2550663eb8d40a64f13c427684330c8a0ceca9b847c992f029c64b532389e613bc2788b0128322c926c9c445264536362228cd29b13109c19d93271a8135f66c28bd71aaa2b046bc4d4189de13c42f283ee9a4f019400f4bdd80c6007a5c9cb932dbe349a5c9cbdd06be2e4c27984f109da4e141ac84171a82306e23f80310fc21c441a14bddadba306c5ee8d7d1ab313c4276841f08fe5b9c64ec7d70fc12f766c6833109e213b464e96ed17ba4e1420b84411b120e941c6847f1b2635643f2857d183e4a8c03287d508020fe4b7056ed874e59fc6c456e189e613c427683e9013601fc62d96e116795bae3f387baadd3017c032924496b713cc2788b5aadcf13bc27880c507e132762e28c9cadcb033c00f56e38e0e140ab70d41b003d5b76b6f8d272dc22f749a58d89074a5b72b70d6df1a4e0e9c9a58d88901f1f5440756df87462f741d096dd8402364ab6dc5e904895b6637f8320adaf0aec10481dca9e700bca7956d587b64beab69c6f30a015b4634585310b291a9604386a48f4f06343d356cf8b2e14a2a8ac06b2a2952a6a548504ad9b159c29456cb8c7211c2b64c4030a51025604a81bcad8f4954b608384ad8b4384862839d1d4d17ce2fb85f30dc15b0e31a86e10bee11cab60c09124915afe2a381bcad7b17b42f586e09737179c0638b9b2a460fcab5dd2910cf6162416544af8cce12bc34856b981d64d6ab5bcb4105a62b1a99fc087267d5ad62cd85daad6718bc3168528ad631c1415b9314ad5f16841ef85ccad5b135c28156ab8c625aa61a492c32d4f05d41e856a58caa195c2aa82a5258e1aac2cf858d10555a8e1a48368ad4315ac953569f869251626c5c55b0dda020c94a876b1b155a763078c08ad37023c9d98d34ad33111c9c240538c6211c2028c05300020142b4bc7030a0522b64568a29117a08ac5215695a1c610b485b56938a9a1b82456d693046e08b44565693944608bc4595691803e4d6c01c8220ad1f291445f823714c51a962d293fd0d4a084a9cfc3df273d435e85890d708523d2ab46c16702de01f4afb949ead17137435856898ad24a9ab42c6c30d9a1962b41d21921395a0630e967585f61ac2b39c6cf0d861772352c7cd0edd03a635284a681c71c0c92d400581d2001407156638a3a15ec963856eaca328e41eb88b529ea293a97dc6f3030e4beab27c9c1139608b44e2564b839e07147f3564785a6270ab1dc129025a3cfaa44c06b29be522400f5631854e258a55bc9ed156e0b54570561f938a291c16a8a32abd30b4c50d49e593ca57a2aedc2192965571637986e915f529ce1148a72ab1707040e78ffcaa0342cc7548397218d4eee0119500a4db14c49365333804e4eea990c22f264107ae0f59332aaff0504b2755778c6a562aab4c6ed2bb5557e33695c4aaab18dcab4541f8cfa507aa8fc6352abd4f2e2d293caa533009494c54f58e064e3aa06c6752aed4a5e3389554a4f318f4a8f4ee38aa253d22fcc0fd0bf11d2627987488e9b06843a64b51861250322e4c2f10d9e1b1c2e482fb0d5621de310938490af0ab44d046af87520e3c76342f18b922d44145963f05e21b54357885110ae587cabf94b305391abe2e4828b2bf2172436786c705f61aac3108617271e0a2cb1f86dd0db61b5403c86af06c2521c2a09279185256d443b46af8d9e1b1c2e482fb0d5618849c786af00fa13845a880af015a015436e83332c764f1caf080fd18012a6694b8a9907420ea41c78ee2abf357e4b1883a107523b0ab18cec9075e452aafcd16922a60e8c7684c41871e45222e4c5c90c424e142cd828b2c7e55f46208360aa8f423c84283ad1d3131062e486170666152462045c98d8e4e3c0fb82010d9e0bec356859b16a20a2cb1f957d00aa0bc434086d52b1a5a142e493792a8e0d6c9c2934b08e21104ae490952122420c74c8f3d211a14b40139662aa8f166cabe857906c256a4aa395c88b931b3c36d86c725761724b41833306c156a6845908507463a62ac3c3ad073e3b22abac6490c96439a145c28b0b3655d2ab1d0cb1e8a431c5c09074aa970e7c1c690aa85170a2caba53d5aca210cc21a8f50a6af3d3c872907f170243a23cfc7590f3d3be62c0838095332a641c883a3238d2a66775838b1df116e615d92cc8517519c5a886c7271e163415286cf0b3e1b54100827504ba58c413684a503ee0b1c14585b90b6e023ca5980b72b1a4bfc0c082a3057230242aa935727aa592c6788a98a7ab5a04b235357acfa592c5648cf1846608944a945b996a207dc2bc86cf0db61b1c67885412afa16e415992bb287d33c61458b512c6209d4363938f0af21b54b2082b919e21e14ae48b510daa590415c85792c6209d467881f700aa50fc1b085c9866259fcafc428b84da1b3c12e8b5103ee0b1cb1884a504e609d410086c7271e163415280490d021b549ab85b7011e16ccac394b32b1a02dc97f8c4105464b0c0c085fd05720fac3208c090aaa0d741af95dd091e0a2c86a90ad24f63d1a145c59f2a9617240ec828b15de1d744f893d51575552eb3a9672a6af) (q (ReplayFast.packedGroup 6 0xf441bd849902ce05ec9814b8997fe13c42768349134d0d065ff82fd09e213b41988be106822e241a4834d164e10041ff801f184e0dec049924497130cc427884ed080e2c9c20083ff0882309c64383d106f62e621a0c4f109da2ffc0ee82fd17c22e4c1a08c4306b213cc67287d91a822e2460d8d3299cb13c42768be10fc611fa621c33109e213b41b48d751ab20d241a6834b181e2c9c33c844d18ee127c1bd8ce4868313cc278835b06be516469d8d751a821f643db834124e614dc9da8c429a3b13c427688ff0692101e2028c3086ff101c202852906fe007a689c433085e107468b848f1a2520ae119882a9a0719e425181198232339608a801e99b70fe4a8f947308da1b3431c816d246a14a41bf84a29863309c1e583d106f205d4b658528984705b40ba8c2309452c4e0b783c509450bf627984ef09e213b417e8c31166a2c4cb778cd388da11ac0ba86d507a130c661883e8998b038c3189594986313cc2778c31131d32b69eb8318986330c417e958498630bf4362925b02ca11b41a484f3160313bc4c742fd85fa0fa627884ef13490bf627784f317260bf458083e90692263a584c6fd2d590fa61f48b090a0a142c07184410ade0d82584c4f309de2c221f4c4f309de0fa4584c16502ce11c436a8c3087d3038c92d86c50d8e1bf423896a707d12c06580925b0d8e13cc2778b0926620d3c0ba8c3187a2263a584c51f0a3a13cc27784f1161210541a5801b070e0f2a580c4f309de13c40b2816726622c24558c34b0b660f421f4c4f309de0fa45804a5b8866347217ec4ed09de13cc58984f1166a0cdcb7782fd165a0ff4abd83cb07a2019c5cc42fd89da13bc2798b132dde516454984f1166a1e145588b93082e0bf45a483e5120e023c1e886d508e256e49c28a5b034a10cc61842fd882e5bbc27984ef09da2c4c2788b350b564bc41e596ab02ea019c1c38b4b258616142be86010d8a2d3499d86ab05fa1382654c3cb079a1b5464ec17508e5325e1e583cd0d9e05bc2514c8d89e213b459e84f109da57741f288fe990f0f2c1e686cf286531de24d849d0d9e50e2603c11b27912ffe27684f313212ea627984f117512fee47c83e516510fa627984ef07d12fde1c78d2097830e7c21383a3071610fc6a68bc117fe55fc6a447478e8e0f2a33cc6750cf214a25e7c5ab24892f2e47f83e516792eee04783d097532bfc587860116212e36a69834296d714d46c44b5b920a18044814b1780d20e1a585c6d5078611ca54bc7270dc11f4604792fe8e4f150c31a852887d32c543008b1683bb2e4c0ee83a10b7e14b41f4838f0e4e0e943e88a971a0634ac220833c8fa314b454b8d368e4f0fa45c981dd07422d6c58587d10e4d2c2e2178c9c87d32e4c0ee83a107d22d6c58583a50e4d2d6e27884ed1a26191420e8b8d08f92c2e1f487d0901f019403f47d197261f443eac437083a4d2c60347d1972619140ee85bf0a5a54843f387e3102220bc2ae85150c111c9e6b8841d0fa10fa60ee85bf071e2e4c32283a10a5a0e941d483e91a12345c5db848f1582148c6698d930fce1f8c5fb8811105e10dc2ae8c2d0a2a32a49e1825d19890fa60ee83a5172619142df852d270a0d6c2208b6b101e32320eec1dd0e4e0fa49c28b93082e1f5422095210fc21f5c6a0820117951f565c984170faa0d6c63b83310c8a54843f087e30e22325c4178b5b08922eec5fd8c2d195a03642fd8ba916160fe460f838d1a552ea661383cb07a201945ccc097003d1f5620b833117261914a9087e10fae35045cc84571796325c3ea8b9117520d341a585290cea4a3c24d80cb00d2007a5d4cb0b2546126c24e86cd02da11ba5cccb93082e54843f0871116b61f8c4178645066215542248c87179e2e645dd8c2d17520e342fd8bc10afa14a41a7834b1615321e19883690faa10041ff83f916160d3461396e9003d2c2e27984f109da2c3cb4b8b0a8fab13cc2778c1f2dde140c363870329522c521f4c1dd17264e1420b9521190e1f943ea83e9074e3232643d385082e2e4c22095210fc21f943eb87d51a820fa46434c9dadbe325e38887d716b635046994c779a6e315e5ad96eb2a412e462bd857d09351f463e88d70971b32746a04b6b882e2e34a9084410fc250645c447e9886e2daa3dcc57d0a511c9e3938d8503ba2e4c27884ed0c8a10bc23e87e10e222d6c69e87b906b62e423dccb9309e213b43938d85085e191423e87e3105e07743f087d71a8235e43f49385089230546168cb90e4a1ee40e9825d19b51ee664b80508e4f07745c984f109da4d2c60a8645086e11f43f087d72dba4e120eec1dd074607743938b9317ae1ee42138d410fb21f8cb7047b98f720e2c6aa47b9873e0db46bc852d1b0a35f424785231b26305401593268e4f2e4c1d1839f04020e2c3938bcf0f722f2c21387d19a821f643f195208f7314b42aa848f08664c9c991802b088a2e62393c20107462f020eecd2104022edc0ee8d0316b61ee43ea8c7707d313cc27685c501460fa20eec201176e2e4c63b84f309da171405183e903ee07fc39387d118ae33945fb875f01760772b77c4f309de13c42768b3506922c4a393c02709e613b40fb81ff18ee315c67285c50146016c09383e90e4e01d20eec1dd04ce32a20eec5e72dae0aec1218c3103ba0a041038c24addb1bf4281480f89e6) (ReplayFast.packedGroup 6 0x142c2b68167258a125c922834b080d1ee692d816502ce4e9235fc4430d7d0fde24786be82bf057c47b83f709de13c428184cd13490fde27883f702be26b21fbc15d082e1ee432086230bd617b447b815f09e223b46bd83f7140216ac50683e5271e228a500c4eb0dc227e60b4925a87ef057420b87b90c82188c2f585ef0bda178c60684ef09d613c44fc86e102422d945ae80c707ee1f7c3be8245048e0a0c16a8b5f04e22d824fcc8f702be13c42d5938f13520f9444748ed82be0fa2097c6bb02b2055435b84f112fe26a416b859311da04ba4d7c2b125c5240e08d867d05911ee63dc88f789da057c27889a691db35e42148d208f73057c278925b257a140c9d7938f02ce05a44d583e9094a057c0ae85ff0d76056435b84f1099a1ee4492897f111e0b5ca1b94ae8f73057427584f1120a0f945a285ab25e215b4b5e92450696101c2eb42fd8c624b0a0afc2fd09de13b40af89ae892f4e141b0415fa7c6057a1e4c3a317ad0bf60af83c9092e1ee423383cb06f218e417e815c90b30cd461847b98792057c24b8cd308cf1b342338b12892f05ec0ba84eb0dc20d24239849707950f260af81750daa0f24238449189221ee23eac8bb07ca29723b6c4eb09221db437084930f73345c1d08d848edb2d8c1d08b6683bb491454685ab2c260772248c39f074a34821aac5b306aa0f420afc15d02be0f3c24885ef0d7f0d2466944918daa105c1a4927e880f0cd43dc415f82be0f3e1a483d086ff05dc23742fd866a17bc29442f19a42106c2168d79091e36120afc15d02be17bc36a956f184d084654681dd9aaa0e2c690415f8daa334c23783c3184505765c982fd05e20f3c0ae925b02ce057c0ee8a5b274d07760af82f102ba496c0b4816702ca0bf428184cb271e0f3c27581dd10b20ffc10886d5184e101423742118cf21b84922863506f214a20eec15f05e2057492d816705fa140c26584cd094a4ebc1e792bd07ca0dfc20381dd04222cca203c21115c50dfe502821186924bc20eec6bb02b21adc16b8073295e2fc43a2884d0d2a1634930969f29d1057e17882fd02ba140c26584cd094a4ebc9c792bd09e6056435b815f15b22c1c4fc88ed05ae01cc5f882311491057e178815d24b6059417e8503099a0f3c5c984f302be014c4cb84f30c0226520afc1dd17260bf4178815d0a06057c92d816902ca058c1e784eb06664cc433c84a3080a119c9a386e083bb0bc40ae925b02d2059417e8503099a4e3c1e78b9309e613ac0ee863100a6196466284910dc2584c1ac8b9305fa0bc40ae850302be101a0eec8f707ca2aba0afc48f0faa344a0aec3cf05e20bf436286c32ade0574282816302ca128424f933108e20d441bf415d85fa0bc41e786c51366240c37e87070e064af40ee84f302ba2b645838b051606164c4158a4882bb0bf417884cf094a240c37e87070e061b0c95e8b930d7e13cc0ac815d02be1adc5578a510b260ea42e18ae1164628045f882cf05a22b0c08d82c9049254bc632823f155a076c54382a905121db41084a5189e62e4c17887030dfa240c3838aaf257a077456f8ae116462944415c6bf02aa0ab44154adf89e62e4c17887030dfa240c17e8707155e0f9426792bd03ba1afc0aa860115be27fc16b9651046658a2557cb210c022c7a546c38f0742342247bc8f70c0223d24d9c4cb289e05942824903879e23be36386c52d510ffe28f835518610f3e17882fd172613cc27883ff11de1b1c38187070dfa2c3c5a38b4307ca164c4818197079e14142478285099626cc6bc48ef89e613c44c682f105fa140c265938f07fe13c44778b2b11f20f9459485ab0ada177a477c2f124b6059c17e8503099a2e4c5f08d13248a16bc2d5859d080f2f045fb8d0887ff0bc417e8b9309e613c420388ef0c020ffc281925b099a059c5888a5b24890ffe5c988ef0c02101c17882fd09e613c438386fd16220ffc1e78a5b97c2344a477c2f105fa13cc2788a5b15fe132c28185050e0e065c58683e511dd296e20382f105fa1fa426595b10a061414a1e816302ce0de494793b707a11fa62788998880f190417882fd172613c43638503271e13342658ba90b562fec1ffc6410c022d6c1a0c3e516890bc617e81dd172613c42768bff06820ffc52d8d13080e0cdc5c48349069619e43f492450b56309c59e8a8d167e18045a082f107ca3472546c34909e213b42d58b3d0d8e1b54689924d151a197452c8ee304524f5427884ed0b562cf45468a5904521b7427581552ace0adc1378aaf15d2507c0d296a52d6e30ba3f4c7e917fe024c5c48407066e0d34b7247e985fa2ffc2038337011e34741ff8b89172607741a08a5b06ba1fa405393d497132ffc5c982fd06820ffc68983cb079a1b542d5817525863232203cb9305fa0d041ff8d1317fe325c5c982fd06820ffc6898bff06660d341a58d0287ff0d045ff82fd09e213b41ff840706660d241a6834b164e19e422984591626129426884d301ba2d045058b8906f651ba5c4c4f109da05546039245158e1b5461395612891101e1ff8bff05fa13c42768cd3164e101c1bd8c98880f0bf45ff834106c613b42788cd310f211645c48675080e0f4497886d5167a17f41f280cd285e23fa5c4cc2707a2101e047809700ad0ffe1a08bff05fa13ac27884ed066e2e241b18407164e10041ff8c270796))))) (q (q (q (ReplayFast.packedGroup 6 0xc34a6f8d070e8e347c0fa839d17691d1e3a382cf18ea05a40b88311061607dc1008c550d7e2ed43dc8ca704ce2fd40a3812713a60c5412e8cc28f732ed41678121061a05a40b8830f06220aec5348283198609cc5fa8147024e27423b6c0a31a191d1e0ff8ce28d7f04841048c548d7b0ce491883a3073e3c3235dc18911251ade98586aa8d270a9c308c1a51f8913aeb1d8e6702563a6a0d6c53b050607242b0880b0ea202ec0d6800d048912466b184912a8254c45e883a91b0d12466a784911b0e0e3c6b144918402358c1c88bd088cf067c02d870e880f117ca6343ff87c25b4a1fbc11501b50fa60888193099e052a1e3c16525390d56318846a84cb18442944211862216d4370415da68e177a0acd68d25fd0556132926a825f05640ae8155025e0844178c3c90a0a140c0b1870306aa09862f784470c4508460aa8159025e132c9c2415582aa04be279812f160105560ac815d02aa147c1788165266204bc27984f11319055609784f309e205544c6815d0bd605644d9815d0bd617bc2f6852302b20f240978cc508de05b40b2850b09464a8ca77826082ab13c4279815d025e05641e3833705e2058c1e486790a520844265815509210f2637e84cd0a05084627884f302ba04bc0ac83c705e205a427586230e06140c24782110af21b84318898c878f0bc40b1834106aa132c3118cc513190d5624f86c30a050d06266925c85e3496c28280e30d3e0d02130c26107923482130c3a907422eda0acc12f17fd055633c8407094104be0aa88ef09e20984276887905e204bc0aa86c702ba05641aa8b3d07ca23fc04794a486ab1c0437d862282b313c4276826110f20bc4097815502b250f41bc85290d7a2cf437d815504c213c42768159025e21e4178943d06f214a435e8b3d0d8605741aa86bb02223184078844702960524101849086ab04bc0ae815504c213c4276815910f20bc4a1e83790a521af459e8b410e122ba450584c705ae09ec679415989e20984276887905e204bc0aa86c70d860574225844302b20de4294826102aa1b1c27884ed06960f441b0808f0ad22f2a1a0c4cb0c45098617881550dfa1c1c361815d04c2132ca1e850506f2058c2ce849f088e1242130c1550dfa1c0c13042f182aa23bc1f44261825e188c0ae41dd832a0c7a0afc1970a0904be097815f07d104be0ae85ef02aa1b0c36284f109da04bc24f8c6102da0774130846f164e282c2618d71083e106c605923f1a2d09860aa86c302ba17bc097849f02c614120eec61902b904be0ae861909e213b40af812f134d05661e58b13248904be0af815502ba1a7c25285ef0a461b1c0ac86b709e21c1c38584cf0b3a04bca2c83cb07a2023c471826103ba2bac506890105ae01cc5f841dd82ba13c41f2859303ba23e2130c341120904be0aa815d0d3e1c1c385815f0bde1b1c3618b13248a148c2ce84cf02ba17bc27887e903ba26a4291859d02ba17bc2ff85bf04c213c44d6812f124909862f7923f06b2303c20f8d7483bb0bc46bc923f083e30520afc15502ba17bc36386c5069232741e8415582ba055413085ef02be0d24654415f82be07741fb815484c305540af835509d609821aac337066a0ccc3a34261984e0ffc61886790a520de4922817b08ce1b820afc1dd02aa1ee40af815d09de13b435f8b2c83bb05541a4815502ba07742f78cd283bb13bc3dc84ed03ba21ec0aa815f165a309c1e8817504c2057466996cb088e101c24842618f7213b427781dd10f605540ae826119520f2c2f78c2684c30d240aa41dd82aa07741a48c8683bb05540ae84eb03ba05ec1e383c52d7a21620eec15503ba1b3c1e741dd82aa0d5419a815d09d607741a483d12842126432641dd8bde127c0b6817116165af20aac7b902be057427784f109da2cd443c8b2702aa07745a086150ce2309ca1d83790a521a4c27684f10f7221e40af8b2702ba07745a0861509de2cd40aa8671184e50ec1bc852909d605bc0bd83c5093e323c223836083bb1ee427884ed04c22cf4340815502be2c9c2778b3502ba0f9447f808f0eda31dc22381dc8edb1ee40af84ed09e22c9c0aa82610eda2cf42c986bd0d0221e42778b3502ba13ac1bc83c30b3a2d9cb5e85288edb13b42788b3d07ca23fc04785930d0213bc59a815d2bba0f441bc86cf0b3a12446c28447098e318450546bd89da13c42d983e511fe0d2c5dd426182aa057c3dc84ed09e22c9c43c84ef166a0984505940d0222193407886bb05f2052a35dc5ab02ce1a4e1a583d08c9b19e42948379094109860ae81550f7213b427884ef166a098413d84c719e505560af87b909da13c459384ef166a057426884d31682282c0aa8261859e0b5c16a8ae9158e046c33e82c904c20c820aac15d0f72057c27684f1164e13bc59a84d109a6193430c8a0b1682112c25285ff0d7605640aa86b70d2621343a294af026223fc1d183a9072234d49608d211a121514203464d8f7213c4276815f164e13bc59a84d11682057422584a510f217fc35d86b7167a164c1f2869111fe2124047883b03ba0de452c864d18561844b598c27050a1db2326c6bd0d6e13c4276855b0c9a20ac152945f15d11ee628187b91146132c1f448a38f72057c27888a316520f949c788f8914705742d584f102be1ee42778b250a06133427588a313f25af2451c5ab0c46) (ReplayFast.packedGroup 6 0x15a2a6d6d906420c7c97e86c30e12058c4ef82c9154e0b5455a446986660a6c14e817524661b542a685eb08d214a41bec37d248915661998551245e3b8c59981e703d248ccaaa852884730d6c1ae82390ab2473c325914a8ab308e41ae8b470ab21914325916b04fa09a4afa90ed16b710d49b34b4784720d748b38649240a09f41348fa9224210d406193390a1e2e841408283245e403a11cc5c30b8a0d6c1ae8239245251fc8ed827d04d23eec90b843501864ce42878ba105020a0c9179016847317141ad835d047245442e28b4584022d0e1d18ece847317141ad835d0c920804596835d06b62d0c32485c50b7607dc1008b3303fe2d1482690031dd24624883820901460c5411c96d6968b08041cf838b07463c2c77b8f130d460a125a1c6490b8a07040fb8201165a2ccc5a0d003167f0e8c7454b339dc648bc9a2926b26b92cb61348f1307464772595d2f728692ca6351859c964f16acaf04b25a1aa10cc8564b23811a0882590c08f179d2c7e318846e8917041c2454b13830e12b42804b118e0215b49c141ad8bce06b241ec83d00092c3e31e9552961b0d245dd4b0b83d24a22401c02f100501c603883af075244123dcc7b926b9004e20f80129007071c02747bf88862c1a301c2091451163e1c383472a2d14662c28493070d0d1ea8a9345070503860de87b5007a4922038c07107520ec4070401188be14e41958645083a17943df8011001a0d1c3dd87110f6e202440588030b1e180a070d11f26963d62038c3a900e203848908359221d038629583b107524e140708417004e447c2258b0d2249038688e8441223d01c69c28417075201c422080e10a32447406287bf8bca14e4298845f0c8a0fcc3ec87d70e2620b4a8d4519a23a004c890835f1c0503869c2807108960ea4892407187520ec488f4013818a0cbc013803108be2c2c28c8515068e1efc39f872500260384038804a96170314013803108be0fcc58587de87e300c422f83f0961b191456f43f1971a0fc2585c73f0e4a0384039804a960f17bc2478412960b060c03992f896070b449d14131820a0b54098448b830e12b4b699417091523ae47588c1046e291a475c233046a23aa580c20919e92bfe180814a95d713e4a004ae9930e08cc4a243df846e0f7c9d04ae188b632cc22c4adf8bca031461c4115822a100424e446988d20d5a56cd01d20de0aec8414ac785c63192255c3e109552b0e56189b507ae2642561c3d51aed2ab60b682c8952f1bac08384b517e12a36042939e941b12a41b7848c940318dc12682a2891b1404a0b848c93170bb419041d785da075c4d087598e0a0efe15b832083af283444682ed151a268c37f81d7133e166c970899d077e0f74930898a877f0efc49182ed151a268c37f81d7133e4b844ce84bd0dde4fdc0b58167127628344468183061621a428087fb0e5e28044a684790eb22662500c3bf124628344468183044e020c03980a88eb3166c2d6936f249207a4b448a9683af2a344d186ff05da24ec1df8923141a22340c186ed0ab608d4970899d07ce28041908325054a059c25e8be70a02262c3fc924b0eb2068c0eb4a01941a22344ce83e71276156c376894d252a56d450088290c7a040c3c287cd25860cfc608898a951b0bb454692e113392a36176893b141a22341df89231586267c9fb8aaf02ce0ac4556894d044e2a32556c99f141a22341df892327be497c4b6922f278a4bc45564ac3877e248c25f893b141a223411a855b0b262812557c70906412ab64c583dd1a7d2a36041945294d319dcabc4a5b85ea5b62506ca0d291a267a506c93b28d2253452d89a10ab608a450692bd13392836a34894d0b46519c4d18a0d077e248c1f092fa94b70654a474a598dce48b2528c70928bd2926158831e941b0efc2638922877f0efcb5889a0940b0f9c9c492d4877f0bcc9708191077e223403e88692d1a02da1dfc99d03220bcc9fb899f25b6268c63d831f0d8a1b1c50283bf056225721dfc3e7031611e44cc828110d22834040816f02ea5ae404c84710296262c19f84a50b420efa506d2490442079c9179486940b064417993f7133e253411785a3133a4b6c4d1893b0ab612eca494a01911a257449d894d07ce362a4d9c2b124f1090e2f382bb048526a630e865e924b5954b2f48ff91fe3c5477683a11e05241606396da92033a14744838b1d0d23fe47f83a3075e481a47fd1df0752474a47cc8f907460ebc90148f9a3b60ea48e748f78afa0e1a349c2250d2523b64768ec31d920e2c76348ed91da452c1c8914891db0e8cb0d48e38a6614bc29a920e914721342ce487b855a261243cd5150409216675590c90722434a426c51d0add20ee290856e905714942ce47e985f208123dcd265245d1dc63c28ee324f11db618780fb2a861d86319829e8ea7092c14d4747a816051a35fc19d005e529a11dc7470476082c6538bb518ea1ee435f8c55061a0c440fe8ce3057628823a3c23b0416329c5da8c750f721afc62a87471a3e0484369830d0d960c440e08cc303fa338c13a82bb1a4a1aac3458a7084771ee43a38c75024201bc102823b038209b4661423b8f7231543a38d1f18ea1afc67a87670e4601bc090823b16fa2da401794e284771ee462a87471a3e31d435f8cf50ec21d4c090950d1a021dc41ae8d1b0b821db411d47b98622)) (q (ReplayFast.packedGroup 6 0x19140e281cf157a40147f8827304ba3c8c9ff8fe0957b07140e78abd16c20e841398ff91e3e1a2c93d4abd838a592c8008ff504e609741d4868b1e3a3f6c7428775057607d47e04a8b839e0a2c1ad835d04da2d84b254a89871e4712480c90108662404544900326a609ccb254a89838207148a88273086e3e42480c90113bf277c0e081c522a209d48ee49dfa006401c13a964a9203240421a89e1039e277c7f982731e49277e13e82751e3124060e081c515110a2e1ad835d0516240410089df03820714544915104e609d47c8843723b92a265448433151609d421a8f70951710d47de4a8984e609f45be49df93be400c21a843313c33c8413e901893bf073c5a1827304ea4d4c74783a3200d24060fb81ff04022af40e781c520023fac13984351e3d0a2e1ad835d03ee07fc100828b157a073c0e290011fd63a24014827504ba404c9f78fdc851700ec0fb8b41040207fc1ad835d151207145d48bb513c2166c59385df0d861c1c3808bc104e609d412e89df058e2ca41458a8b08b61164480848f09c92ca60e28bd716520e8c322900697af28747fa83a31d052f060e7835b06ba2d0e5a1964a93c300ec0ff81f716822a245d48bb50b8a0d7453a89e104722fac54f822515f12786100803b06b607fc0fb8b41151207145d48bb5154e33fc139827504ba277c1628bc11f823c747fa8fdb1d0a33c409382bb13c12f060e283a31cc63a3c73f802b27dd2ed62e292bd00ae0774a0782b72bc52ea601d81f716822a240e2820106b62ea42be890192020e8c1c88ffe975308040fb803b168a1016ac68cff08092d1601d805696830ccc10e934504362c2c36a95e116ce4d6a55ed1cf1dfe403c8d5905f0382459c139827504ba3ea49029121024e5b5ca1887fe95132af41ad835d04022a240e08b4095132d148a84a75951229d41148ae295cb1c040ae4a8b9516089457248c99192089c11288e0919329d411888c8957b07fc100827313be097413a81f706b60d7401d833300ae563467f82c5176a2ea41148abd281e4b4c15b81952bc61b14a75959d016d2af61128229157a0ae4500949d161e5b3cae44abd85662f0455e8aa9034a3f0c7fe82bb1fbd2f06380959f0bbd2ea613a82731752116c4a64bb5a57a53d49c782b90d8a0a8a5d4c20119fe563412e827504e607dc1998ba91782007ca4f806d176a166c5e8c4e909ca2f2e24784589783036c5da859b176f51d42744bb599e2252a5d4c20103fe0ccca07946725a6065414286c3016e527c5d0d5d709c90a2e100828a95b70f6456d4b998a6a5392594c645038a3a3a585c52316150a2e11c835d0c8200ec199962b05723114145851d0a46165c2cc85790af64b2438686e1052e18f458595c88517190415c962b051609741ae803b16c62c9c2ef86c516523b8c151958d00ad2ca601d8b63164e2ca402b4b8d8c322b82594c03b0666563467f9351286a154407796c901b50a2e32082b92c5616745b195c916520a2c5b4c1f727392d8e199834f2ab92ca659482352b6e2392594d50315e92a9e4238b29154d2d0e5a181c51fd60e8c7404b29844e08944734aa791a208c453d4a4b87b2292a234c2ef25f908e601d805716d211a4553823906ba00ec5948b8d00f202b405781f517323b8c5b14b8d965211a41ad95f896532da45948469047219041008b8c97330ccc9ce821b2be22cca5c6c35b171a15f44764b8d99fe563401d81f7080a578a5b4cb2906ba00ec2ed8b3f16d2015c10081f72b1a33fc2cb8405171a2e6423c8941044a260a5ccc93d044a25fa5c9c08f01120e125c6d5b312a11016199834f069214a431a8b6708de527c00f840517134f4c0364b6786660d3c07e8b6696fb10cc8bd4b6980760ccc2d68b69003650d25b4c35d0b5a177c36285db00760ccca45922f03ee08725b3c46f081214a25a1cb4322cd2d9637d85de965300ec594942700ad2ca611c8aa708d22ca401d805706ba00ec199938f0d8a01e4a45922f04022d8e4a18b6196ba0e848b38b5f838a3faa5aed179038a3fc2594c35b06ba23b4afc857d2b0e2d741d1916522ce1914594916a96bb3b3c766864516523b4a5a3c07b2b5d2cfe1768aae88d3192c2344b2d840e3b8a234c35d08d21924553835b04d2481459683a1040251fa234caa706ba11a489083a1074644cc1008eba88d32a9c1ae84690c922cfc5af8b5d05020a0c9178b4696bf3e0c13d8fbc96bb030c21a93390a1e2e825a3cffd04f62d1a59fc64904fa09e48de446986ba08e4167831508d22cfc0e08559168f192480c4b3f8c8200ec02b835d03ba290c59f85db0402563259fc8510ab20a6a234c27d08d125f60eb897c8a9b1b1436a85de88d30c541678aa704720d7401d827f0ab211a4566854d1e412b36061802b086a039499c87350a1e14cc05d8ba1048e0a0c15d900f167e405c0fd8fc2954f08e41ad835d00762a9c8a8864923ba09a413d91072312156418a900308d215360e082830a9a28c2553c35b0c9619148aa82690ab22a9a55ac2bb159a078a553c35b0c9619148aa82392c960d6c1ae803b066609f413d8f65154e44e455a81f503ee3b0c2ed812713952ad689c8fe721d640ec10482bb156a0b1466f9270956b28dc94f8a20954f0d6c89c90eb06ba00ec199940b13be07d4162903b057608042ed8a3693bf00ec199940b2826) (q (ReplayFast.packedGroup 6 0x2f5e5a092bd080a0a2c4a08b41168a06545eb92d9061610141458067128e0804498833f066633fcac680b7187a24e41ed93cb0f8e1fd469f968d122d2f5e1768b40976b24c41178880968310145da8067007607dc5a04bc180ce07dca1f4bb58b762ea6202828b2cf92df61f283d711692da61a7863d2ad9295652a8235046622225b0d5772d9d2d7630b94ee969f24541188afa880b00ec202805691c308cc4704b43a5ee14a42bf924896030be40a74a8988f624ea41cca891285101601d806706663b8c5838b011072007ca1a81e70b6e10149ae4b2b8d8617f2594c24b01b520e60338ee316d23b8c0338b070daa16dc41c4b01a45e3b8c01d8333278e03ec5804077a816063c0bf80b700ee48ca593c6970d36116a58fc69d0d42116a583c5790afe4e72580c03b0aa24b2400d808d062202bc60080d30b1e2b5692687b893cf572c57c89e705ae2b5257cc2d12bd12ba60a08c5a957b1f3cadf8abc95c7059c3639248959b0e548ae4abda4aa0872545c703275d2a2644a8231130929564408937046e250a514c0fd163d183ea6f82e329110df6049837c8ab3183c294423984721714a6e4239a39e170c8ed40679452019c1ae85db00760ccc11c8a5514c60a2c771922f0ab2092c1268b2a94ab0d742ed80671452197c13485590516250a514c067168a52441ae806714aa28a432f8ae894ab0d740338e1b168a09ec134880b03ba156418a828b126d28a670d864b28fe19242e1920493bf5a3c4ef8235046623a24efc91304622be2033c03b00ce015a3bac8fb0eea2952480c9011eee10cc7c34901886a10dc8c648138f9e49523bac23115c5102e11a8237147d019e3ba80670aa2495c409840b11f309b4102440b80ce576c3ba922f052e00ec19981e9286a102c41ccb6726b9102e3ba803b00ce576c1999435256a154492b881319fe07a492688f90a52102c41c48f984e6036a409c03b0aa24b240468311066602bcade817f003e035c3dc81f52689202e90c95de80cf1dd4046803b00ce088492586d50b622d9caf0477586ba176c01d8ee30516019c13680572cfa0c2c95e8195056e0c9436286c90eea1efeb3d89408eeb0d6c07e846f16ce034c05682050d7b162454c4603945608bc45f4561a29a10748aa455f9f2a10bc7c741ab886a10cc7df406780ce23e41d087750c0606ac32586451fd609d480941ab8c061dd403385c1066600ec00f88f90a5e0a2c29d855f101615843af87510356191421a86bd1e6209f483146bd86b6277c55e46038eea019c2e0828b11f214bc2b2856110161d443af83330076007c1ad841b086a180c35e80630f7e06ac13e8f308f7f09f478f46bd95320ebc91887bf1df5180e47c877500ce1704145852f0aca1584219880b0ea21d7c1ad90130356418c4ef88fe8ac3204c3d8880b0ea2019c199803b003e1dd447c852f05160ebc19d83950ac24a1c779924300d608247494561866600ec00f8d2700c6402c82b82092485019e199803b003e1dd447c852f05160d7403390110a76240451485611016204c3af87b10c061af2514c64b0c8a386c13a920692031dd403390110a7623e4297828b0abe204c3d889010d7b14bc7808029072e0cec8f686bd082e106c21991f9160e481a480c7750516019c808853b11f214bc2af880b0ebe0ccc01d801f0c07349c03191ed169e4182033c333007623e403383a31d1a349c1c5900c80cf1dd42e283330076007c47c835d0bb60a2c1ad83a300ce349c03194790b8a0e2c301905880cf2a6403580671d2a086c30148f986b600ec199890111f2413c4ef8abd003d23e61ad8901200a08243ba91d10b8a0d742ed828b00760ccc00f88f91451277e01d833317b906ae10485750356002c0f049018eea0a2c2e0852b120214ec2af880b0ebe0d6c01d8333003e01645448d2700c64904566838f1516277a566d1c3169e412a544c5c10a5614ec2af880b0ebe2a247728b01157a412a544c05915122af60358a9895131704295853b0abe202c3af8a8907523a44545c20903c12a262ba83a91d2124061ad803b066640041c78fff1a4e24024efc03b0666349c00f8063209124061d48e848eeb00ec199801f11f20ccc01d801f06b624041ae8775051654ec498490180d6018c54c48f9a6b6079c10d477592020ccc01d801f06ba176c145835b13be2a2447c87751dfd2a26031947900ca28a468c89e187422a224efc5db2406405c45e80a31e22018ca3c860320d12406199803b06ba0d6c48093c711f23c42480c3330076007c1ae85db05160d6c9e38a9900d64de45148d190eeb23e41d08ee885170a2c1ad835d12022a2c55e877523b6405c0e08b5d04e609d4136825d1f76483c8dd91330056319a3bac35b05160d74545877513be27841d0920504ea459a4f0cb27038240644f08ffd04d22b347ef4b2784da09ec80c81c122f5277e1ae835b051624045458775157a277c5b081c10742403a4efc27304da09741d091ab1f524484345802b0bce2f6a3bacabd13be400c0e0915104e609b412e8f912312441c34587750576413447c81f51dd12af655e85330a62277a55ed1db202e238c0e0827516b92a2e145835b038a2a2c295852f20092a2e14581c51516073c1ae835b157a277c5938b290742404a594c28b039e0d741ad8a8b157a277c13a8b60964f3fc413a901a957b) (ReplayFast.packedGroup 6 0x1c145fa46bb8e1249ba0c6c18d0d751d4e07d875299df18b4b4e4c038dee5712173c2e72ced0df62d7837c825f04bc6014c81825e3202672c12f1a1d2e160978b8499c704bc6b24ccf825e358261dc12f187533160978cce978b04bc5e24cc3825e35a264ec12f1a8932360978d5c990f04bc6b64c3d825e34ba61cc01926b52d4e27e8b5296a308a45a84769ac862eea315c4f10c55067e0cf8768986b18dc9494c2b821657da611c0972bf530869a28fee982310d441e472f80e23ac2396c08f24891ad60c4872d0e5e4aac3d088550d6a08ac18e4c0fa55a084a606c12f19dd119691b8500878313cc3e394b50e3211941e04c0b8d8a140a603c50b09c92f8e20b8412960b0644a044a55873647b2506c39907623bca4c5c4bf272d03d60c480f491c315b496248ad87c221d625e9396878f0a7414d86c5078d21ce1628163181e0b1a438c8710836107c7b248719eda10d48a6486f902650fa0acc01902b121b62db95be90d7151c98d48698032186c36696a11811219e0c683db0b4220ea432c141101d218e018853f0386359a430c62f0aa5217e42f954b218a0e2c858485fa182433c1c990ac90bb36ec70685e91ca9216e219841d23a91066217842d0832475a275c4eb26b11a5625f86948eeb2a9c456440b8eea102c47088b690771bd49ca483994aa20e2419c3e507ae222a415c61d09bd1fe63808c208fdf1c144c547ed8fde4f4442a47c98d9e1ab23a4c633054119ce018804a8c4b489476645618d9a1ab2293d2fd03ba01fa292c5c90bb9148661a91a523160e4c8db43df87aa30f21ddcfad084e3e2a19bc70926290cd616a934e866714b49334331977a20b2083c2c5058e058c3618322803b58343fb401986620cdc00c801d020e21a200ec333003a302c419433386660cdc00e846d02ca0064ab786c50a1221ba146c233060503d62d083de803b149c2928521003a03d4435410788a609f422a40f5803203d460896970ff103d643783bb0ac1007600c88611056304433940198c4a006441580f5003a19cc4388c0d1872219c0838c2310ca217c42e822900fa3234a33885b059e4acc43a4107803221c41ed84a5031a5b4c3fb874301ea01bc19a833700fa216c5f18863180e21b4083828c803b00744374625803a0064415862510de19ce23c88728c4b0cc41998c2a803b0eec00e856186620ccc312401d81ea0074a7a8a8b00fd00662b0833301ea0cc41b1807d00311586ab786cd066a0cdc199846d02da128c2b0867309c91bbe3a18be28ce755bc36a86c518160ccc1988361284a20ea2b0c0f52ade1b1400e938f00fd12262b08433083645c2184c5e9193903d629385250a421d2407a830908f221aa184c873160a1f243a484a506620cdc3f6861f08b209cc133865f0aaa216c377856d10ba21c4339887509120b5c18444899846217c24485a504525b52339cb050f921be4339886306120c8464346ef81ea20aa339c6f90c364c3c33981f70d5503d6199956f0daa0cd419b846d02ea0f4c60587c902ca1b340b684a3160a1d2427e887310da219c377946d10b6061c07a810707aa08fc50682c90cd6218a582c749160a20cc4344b058e92302c430c4fd0a4e149429087f910d51f26198833704f609e499b928110d11d2643787490a4e14942908333066e21acab7846d0d8a4ada3a4c7490f9221ca3a4c331066a11dc43484d70e920eee1988333284e0eea419c47b10e520ae29385250a4221aa3fcc86908ea21ba3f6c0f10c3e4cda3e4d4f518191d264158a988c4b20ec1b04309861218941cb833106660cdc8c2845f22fd1b061f28b048c4b0ccc19b8ed708be3b6a244c86718723032230c073182d0eee00c836286130ccc19a8337231e117c8cf428d8a4e1494290886b06de0f54146885f18461bdc280848d0fea1ae43e387eb0776117c244428d86de0c2490885a5010e1f243a487ed08c2122207ac4a5023e03d2144c36f106503d6199833708da05d419a956f0daa0f4c0b686cd094603d43128c0b19f21174436886110e6219c42d886f07aa061c08386ef06de140450687f90fea1ae43c087c705120a3490883bb05561b02654c6330cb9329e0b986e0993b031c64cc2bb048e48ec9744c97821e0b12646c70525a5321e168886498ef17249ce4c758e0a0c82556c249053a0a6c3668aac98cb1b34361865c98ab1be4ac44c438d9a1aaa61ec4a9280d30e619983352bb930c626e8c2f8c421ac2615c56d06c1308e606946910c9292614b81bc864f1b5410e42ef83220bbc52442f783220bdc1934c15872a47a2608c331066e187c2294c0f8d860c923e2cf0f1cb6027c87147c183ca08121dec7c10f8a1f1c3fd8cf7077912be30084ae981b0064b134c0b8c6255ba5ffc5ab07952fee04c921297ef09243b04bf5856a0c825f8c3e10b264e2a5eec2ed05622aba5edd22f0f9d2f5e156898897831a8434d86e08f070b543c14ba9822e57ba5b0c3af072e354a25bc4bf030e4c92202c4bb096e295a033c40500ce0d743808b418bbe1b5432c82752931101601d840516822f0402b4b419752019c1dfc70505da0efa145c5790af61b82033c40505162d044a18b45284e1014145894117b62d14a13840517ae5634145806706661efc544834f16c12f6e202828b12892f5e1008066968310140338b41168a2f5ca1f81fb25b9)))) (q (q (ReplayFast.packedGroup 6 0x110403682b909ca17f406d82a31a1206d400f448784e6048c24886d102fa05e427a816b02e61b5c27b84fb04ea09b412e848710ce27ac9e98201270a07dc0a3844100da13942fe80db1ac634224f5c6db02f21b240b586d7064a177415c93430545219e136816b090e0974364832502f213e436b84fb05720a8c9ae8362890f09b4368817304ba0b2413a855504e60a940be816b056e2dfc59e8487028e02c44f58b8b18e64f544334b8b8246124436d86d102fa13d427b81f724921dd43e984e493d709d413682b704e609745bf8b3d090e048c24884f702d605cc0a384f50d921b444f544878246124436886c909ea13dc10086ab090e105c26f44878db605f40fa82010246124436884f509ee13ec95884e50b16573432086d70ff235dc24385e317152dfe09184910db61b4436b8b7f040207d49c295410882162c5c7c5fd1aed2dfe09184910da213d40b581730dae13dc0a38b7f270a110427285fd0b3235da5bfc12309221b4436484f509ee27aa433cb3d0c82219c2878b8f06761ebc4048ba5197e4d9c5bf4ba58a1e09c43064b8f9a52179c6554867967a190427a86d709f62e3c5fc8bb9024e247c49489210ff2219c4954b8f824613d49678b7f17be049c48f892907460c0a5c5cc79259e327a026c1d100992dd627c84f716ea54d45c54b7f96fe30725c3c123060212425c1c893111e11e444b4b7f84e633825b6c1fd04fd2cf659e802b004a2db259ecbf900462dfa59ac4f909f6243258ac7d717652bce0e19496921b15141ab415188be0544a6994c092132e3ca8c44878db605f43ba81f524910dce015883c82a3117c9394149aa6a3222091c123167a3b4c4538d4682470e4c1c6812302920d7c688414987260e641cd81491df6348a0a4cb3d02463ac41cd838d178e0d6469881491da6129436d817d02d6320c05c924902a20e34641839b178e129436484f502d605cc27b859904062cd41928d5f121a35440a58a1282a34e1436886c909ea13e40b5859d04060c940a895c882930e6c1c68b3d1d6207ec5e34123967a05241c683931a223aec59e814907360e34253837302462f1c698835b094e2e1c64181fb18ba082491e890886e72cf40a4838d065a129c5c786c90dae13dc27d9385082e121c6b786590a5a19145798d5f28f6138c65881a10bce30b4416874f06e20dcc58a4af389f213dc579448781d2138c98c8d5f090e031422f8d9124e52bce2438af2967b54c474a41499e323b4c0be86c909ea05ac0a4851d0a463ac46a383a7178613fc101832518fa2d0cae348a789ea36020a4c4a70292351c2e28c7c82933b4c25286d10d9213d427c814917060d6c7588d471a5a0e9c27f93850b3a2f0c59e820308be1ab42238d4a82933b4c2718ba51d620124252817d02d605cc1008c7d178602c40a4809f0252229a779c20117853b4e77984fb09ee3b4c1c08f151e1d3c66685839f1a8d3c5636d86c904021772787d4d517853bce27d84f71da60e047798eb09df708045dc4ef387360e341008bc69da714742918d2f1d752cee01887e0966b13d427c84f7090e117c59d84bb16693b3e2f285e71a2a51ec6554ebb9d2a3ac675883a50732351a758cd57071a35aa74ac4f709f64ac474a8bd9074e35aa74ac3a507622f1a749c08f27660f42336c4130bde19b43564e9189760c0a747c4cd272116ce36a86c70b6616bc746ce8b0cb909c6a01891d05a6247a0aac27102a92b5e27e8ad69d17184c2944d2b8df6166c69585dc9513250454489449d0f0c2c38485f29d0708ac1188a269cff3b8c3c24e63932215b46ddc99508f226323f0c45f018a11fc3f087110fae535a6c9c5e70a621a2c2ba860b105a1d7c05d8ab49b17031421483f28f171e2c0984d898dd64afa6c3c4bb272d02a60c580a88b9f1bcc2e74d858e0652aa230c4bd08c135f61fc846c9af701cc7514d79880203b422a49a1a69230a44d0403f808600fa6bbc56b0a5135d608d867d05c6560a6b8c097003d35b617d8c2e9ad307b42944d6580f633e2026c031014e0134a7d40018002003407243f5818a0fd26b1c5470a8a011c00f4d618ce21aaa10ac5a50429111622293129abb132c2848165289d2fc625d8bf09aab0bfc0a748158bde111c98645658a8e194c93196bd0b0e14a22b1c5c5014e014439288150a1b1594286856295cb008c02745498a925a4a00cc01915c9183e00c860e80ef006403b4b4380322d0a2acc0190ab1354e00c94428f1b00643c64b0b80322c2a132c01904c91ade00c86b68c9b00643264679803219e266dc01919b51c9e00c87268233006408c474780321d1a0aec01902b9353e00c96909a9b0064a054d4980325a326a2c0192d4134f600c96b29a7700649e64d3780325a22699c0192d9934be00c96ce9a570064b044c278032309a62cc01918b102ce00c80b29a4f006493a4d25803252b2690c0192869347e00c949e9a3b0064a454d1b80324bda68cc01928b9345e00c93c69a2700649b04d0f80324d1a686c0192511342600c930a8d6700643594d0780324b2a681c019254d340600c923299f3006491a401f8032007a294c0190a5133de92a83471df25b02679ccff00d91dae3b5929491c31c044704cf18186179c3a64ca78d9e177a0b8c171194d28361d28a0c90b710bc42d428989620a2254bc2d7152d2fde1598bf697eb) (q (ReplayFast.packedGroup 6 0x9cc7c285391732462a29cc2731f0a09d48df835b06be46648d691bb0a7214b43b68c2d105e1c4c90c855c8fff17946c547f38a5a48e20d6c52d03591db63258645228a09d48df46e1a93a03ec20a46db8a6a4dda211c43f0ffe4b9465d44218db610847d984391f19108621084231f291b6e7d78fb88daf18645a146d181324bc224fc3850706161424f4007800e3a1a01fc007007d1b26003942a8acb001c2b24549800e1522145c00705151ace0038bc080ef001c03b4211800e0842354c0070ed9198e00396c28c13001cade45f3800e17ca2fac0072d79175e003966289f7001c64744f9800e17d227bc00728c1034e00380d289eb001c9fd44e3800e4c5a253c0072575124600386b2889f001c9634377800e341a1bac00724c50c8e00392688193001c064426b800e1b820bfc00702fd0676372955882fb260c23a897e82e724ec49e84751281052669e865c828714b422786088247145c3054007800e048c1d083a30716050c7798d568287001c09183a3074254c4aa08bd8824705240a1845f1abe001c0918491192654e4a3d8d6f19622e64602416b88b226820a4cd310292019c6414143800e05ac0a18d472a6255040b98d6a82f300e49d84173875e2f1a0b5c4f909f626320a1c4f909ee0dbc4d240078292048c24886c909f21b5c27b84fb000e050c1ad817927a64e141af8441094e19640b58d6f1a62351c6af864508be55320b5c17302fa05ac0ce80b682e71b2400386d7028605241af8659094e13d427d953302e619144874173824612440a18149270a11041ad800702e6350a0cec20102f3050c0a4835b000e0d7c25381791ade34c46b5819d1abe00462968010833b050c091967f092105e60a1814906be1b2400386d70cb21b6c2eb84a709ea13ec0bc85bf1b2a191456b966a82f3050c0a4835f0d92001c36b86590db6175c27a84f92bc505ce22f8d7e8287050c27a84fb132234440a1800706ea34a476781490d9213d427b8173154a34140ce945700762cd429b87f3094e14b4322887d0c122d2c416882f0e9e1c4c1bb89091a1616fca988d2282e70ee468595312a82348c1d48bb88287050c68883d502921b2400386d70cb20d74682865d0c820dd46948ecf02fa05ac0b982b3056e21ac619953d0f76202430485311a4609cc1368201028e31e405b8b8a828705240a1835d1a0a344436d86c909ea13e40bc83db0772578c68595310bb905e627c84fb1b75050e00383751a523b3c27d84a70a5a1914304882f0e2624244ca83db1a2103a629f874e800f09d45c38cc7000e2ee4aa08d0b09ee13ec0748143094e192c4ca836f1361050e5c380071772550468581230922324c68a814909f213ec1ae8d05188e3442074c123092213d427b861f1055001e003861f024612446498b871a2a13ec0a480e906ba341422f84f909ea34444d383d5131903a65c381790dae129c07481a304ea331c150864b12ce0a0c2714007970e13d427c866317f2001c4d08b87024612446498d1502920d74682845f0286339c364816b024612440a1865506461b4427c817312fe09ac30e82c9135a0b4c4b74663970e048c2488c931a2a052427c89270cc60d74682845f1331198e27a84f913421b2436b8bae8a2325f44d182d312d9121e403836287eb117c5cd43758246124449383751a52307420d95391afd0dd64938123092210cc20e8bf92a7234520a4c511090e0dd41fa814919c2048c248953928f611045f78ca31732331a288c48702922de41ba86c909ea13e436b865d0f7e198c28886d7090e1b241ba814919aa197427c845f1355198e36b84870d920dd40a48cd50cba13e427a87bf07ea2de420b8123092213ecaa284a70cc6332401886a9089a2fbc66888a70fc20f5473146a999aa338420b8cc708b2009465d82670f522c546514663867e14465ab81c318d905260a4848706ea144436b86c90cba13d427c86490f7e073464f41498dae121c36483750cba14440bc84f902d613dc4d58945039a071c94e8aab10a2117c0a4829e8a231b5c24386c906ea19745ca864909f213d43df817902d64a745b9885103820a7c5b7823f04c62dd45bd845f062a2bb2227c80d105d0fd61ba84870d9213d427c86d70cba26821bac3750246124427a84f909ee20ac4d04375890e0dd43318b7886eb048c248844b089e2cf420b8c93090e13dc27d86a919aa331c5f7832f018a039499c87350a22143c29987d71b160fd466e845f27a62d5c665802f06ea1c3a36fc2ad14391aa6243866382d605e436486d70c3e09ec13486de89c709a465544b98bca198a243c48709c609cc0b5817309ee13ec43389eb27a609b410086a9028e20f46738d0b024e12e241ec9eb0402121c43386a904da13ec27b93d304e62cf427184a70a5e249c1cb8ceb024e20f24f5c4870d921b5c13a826d0cb209d436886c90d56048c24884f509ee137c272886704e613e427b89eb2a6a09a422c49eb90ce05e424386c909f21b5c27d836726ba0a8c63d82b890cf05e40b58273090e048c24886db0da21b2427a81730dae13dc13a826d04ba196443386ab13d607d49c295410b16110427285fd01b64cd4294801f06a60da24f5c16b0246124427a817309ee2ff2433c25d04da09d4139812309221b440be81790d9213d40b581730dae13dc27d93d304024e140fb8325028e) (ReplayFast.packedGroup 6 0x175485c8d3306ba3f0469a8cff06be29442b48d2f09ea17d42f984f903ee05647318c29247244fc81e916b22ae43b48b182bb08be344291cc3d513ca3b041d1913887ef123c1fb51d3a17229448e9923790a248c62b68202992b32541d78ba292bb0a9c4ae522d8e0219728e9c1ff04063a3685c8a7186be57e22b3c5670baa165c69e8e8c8407176c9168a712462080c0fd8ca723a5080e2ed820303f6329c16382cb01aa48d602a8d16a467386484781d122e548c653892310bb5196e380865aa46307dc6538cff2c2148b61718a70a447165c5b74a7194e2176a90bd143210607447074a71840229c26b3c02f0a76359a538c5db14e202d26e3cdc72cd9484eac58fc70392428a538c1ff03ee05649cc94b714e242e45288851242527464ee89d0a42756342a68a51242628ec3df908300ce11c2909ca5116be47e44f28b3194a22cc41ad8d3507aa48461388996a3f33f9484181c522852d7e8b38b5f21152cc61b080672b5128ee51d8b30a3ab3e448a74e879d0e25e2538d0b916e5277611282d705a229c24e8c22513a20b4c4ee4a3bac3e0b5c1688a3a9663273cb2389c48987130c2638b30a31f463c4eb8845030a131ca0a51d3a8520b2a8e2c24f0589467e12882c6a33308942754cad9372260c4b986690dd71bac656518f844a2a724ebc9d7044a27228c2d5770a5135863588d6109c145ee33c85fc84af07b412b82c895a32b44a6f515199f211ba6b7cd0f1add45362528a13022a51aa722ce451b4e0e546d74e45875e0e5c722510785aa29aa663d33d198e4d3421050eb81a6345a861c6191a5d42e65a0948d05713a1e1688e8693ef12ec25e89f6a0b33524ae6401d8dd20074280475584121d5282bc24d1a1d2bae575826aa09317bc06d503b8b5a152a253c6cd1906129a604cd3d1811196669e86590d2e09aa034c0690705406e3458e5096e715b45b94b418e0215b45a050198696193280bc67104d5403e075801e862f4ab418b500d86f22c82801c1a3037239fe09084e2961f39fc5874ff7a12e42741c5909a893b046424e4ff382da01b46804fef861e340400f817f01aa0a8a7f0c119162d3f7e1a58d349fbb3c5c7e4963d1fad3f364a881a512c53f0e0d2933e9f83198c7dcd6cb0a513ece92794bc9abf03f46af4fafaa3e14a4658c63919613e46ac3916507463b327b6c5ad29652b3e56782a09e43032406984589def0e3c77b4f1f9a020ae25bcc1cb16f13c7628f86229e33008c56f4f1586a2007a699cd3d1a6617d432e4f0f806200bc7fb4f09805e012a77dc30f0a52320c27c9590966f2cdc4c14ef38d5e58d2769c63305661982767c63d02060a8412e8b0e9d7712f41814eb1a14637b40e58fc69d2b098c136829e9d0f09c44974d958df61aaa5a5d0a717023cfa568ca6926552a6e5a58b1b15a2501c54d45258df614926c8c83d07460e2c7504d8b8a5e14ac85a4d8199060a7a6bfcc83054535be2c585289ad71efc5448d5f87fa11b22fcccaf16ce17e26abd61d09c9354633d86771aed352e27d929a9a8f01549e04a95a936131454a447388e626826a1c29d10a134de22c928103ad34c603283d29a5b53ac1fe95e29a5317d42f984589a471b54363865c9a331514b654d1581de007a688d5572a465302685c6cd1a15196669e86589a17162c6414d079a7a1fe2682c16902f602c2653c6c3194d33ae3b681b699cf1c341354ce1990609aa664c311043a492401e8cc899bb00f40de4bb9802a2ee2608c02b1821096e150825b054533565d0801e99a30c4413582211906153c0de4ccb80ce0d82664c4e303790556917815526b910ee21d8420998f108421f933c95d72bac31c8528997f05f44be4cb1869e154a2efc7070bbd0b369df82cd0cf614a2655c09f00a1328e1a489a0993f19e4acd4429885210fc7844c9381a64c32647ce6f1cf6109c73a4c89886a10dc21891d8990718ec31b852898f30f8463c4c7d8b0a09aa63cc3e311e531ce180865e98db15fc2944c338daa1b1c6194c5d9a062f02623c25304fd30ce2d88e8c980b301432586492379266e4cd80e6983b0c7c190816727e930168a3864522852ff63628552835b191c0d64bf9a756504a5fad25515312f1e5e38ed897df19140a14bdf85622fd4557934297b31bec69b86aa978f028c04f8e249493153c5244bc397d64e125e0c61d177b1be43554bb9802e353a5d7c16f174b059c0a54b9f8d9a1b0c32d4b95827a04dc0bf47ab8e421cec002450da532191428687aa84af095c2944b8b9a7a0dda5c3ca0105712dfe0ca80b696f70a3c6124b79805e14eca7e4b759a320b2a5b9c7012932177a5b7cd3d2a552d5e344868f214d1d5e01a8756967b430c85c8fcd02a241d259acaed05412c560b4817b016d126e33c849a95db1b1436a85dc95571b3c2fe8d1a954b03145cf845f177a1cd24f5c8cf044a23924d8c9b11eda11047b749b1889a11248b649a78e0e17724d2ccf908d92666132814892df08cc1148a7e924f0a0c94249098cf21282349c98312c625043498950914f02dc67f80db1a3d045e08b887d8226007a433c82f0a1b1c4c286483d9d3a42b41c890aa90574a84b1290c9071642d235ac2a7034a1ad2406d52f2c09201e3939486898b11e44d2419d898a06723b6c041007a05fa2d7c16f255e488c2d783d08a73097487f8275237e))) (q (ReplayFast.packedGroup 6 0x15c01b8aed05420d7c2b4856d0be209ec30c820526562a622f8c4590be2081417683188be307cc13f828703da55aa2d2c0870b5a2ee402b44c590e20c5a24ac7bf1706102611883b3844e252a18bc8c9062d0c6642895f8862f28fc45b822b1449080e2f89048810f509c04340d58f7a3fba043c0d50406021c3808ed281ab15b4043c31904020ecca14831900fa1314a0795d1040601e4680806f01aa176cb398aed0592114c15182a5034634ac24a8b0f1dc626846148d3506c6398c0fa8275010e279491d831728e20ef68ff905d223e364c9004317867259cc25284e508820dbc62c836d0bba0ed43718408810f1efcae883bd12a2260c2d2808713ae0c5c10943bdaba248ec1de9471235113160fe8318877b0ce425284e50f4e0dbc262836d010e0ef41da4495892a0c62331c3ab219d138e5f695231209131653b847914f9114e680829e88772cdc4a043b386320804101830f063202b405780791a0205fc06a85db2ce62bb43de8fef06ba007c9d885470f0a035c69985292ae2268218cc31901690dbe25184a1088213a218cc31901aa080c18785db00aa56342a696b5194e16340ff81f7053e0a8c139948d02b24e6415293b51dc63f7c27186e3161e0d8419c95d119fe0b243df836f12a227946568983125212948cc436faba236ec1d983d506da0dbc21295d71742453426291a9143a2bc2212c01f1a3e33ca1d9cdbb07aa51c41d98409ac42140218cc0b508120c642cb958d01aa080c9dc842488130c642cb958d01aa080c204842582f235fa204c3190baa174c1ae85970b3656341af8203061e51449a8808d0362334429485ed0bee19e433184e508a6268218cd58d01aa080cb398aed05461ef414f85471eda4ed469982750a5234842fe84090806268206ac0d50e020c6410190570bb90a4640d8594842b109421d91d681ab035469a82030b560c642ed8aed042a0a44771934503ce1e2e0228d1c8aa7154c75593931d45154e2a990ad075e434a2a9c3a9074642d2148c2a102ca3a4a10ac28f05222b3a06ac5530406092c68b8d1f00f2340418c825d01aa29fc6b18249049a294403e806f2ce62bb469582a1034606bc0228d0f0a5217743718b7503fa09a410a878b13ca1e1473183d5211645a48b589d10d16262210ac21513291e2e528823f0406420c89f95d10f160f543c28e62842b574459b89f107aa08543fa9210842b4aac3e3821493e3457c4a5478b93ae2bdc55d89f1098e1e2c1604a6da01a422a4ebc225231e275c0828a6c842b08549fe81db06da162a598d0b9073e0e948a94ad388ae4e1206ac0791a020c3c06a8b3494ff0c642ed49f787020e0c28e86df802a06ea2a9c25d0632080cac680b515da176c150817900724e640f38d1c86330c6410185971906092c1268d171a5e343c0da856906a6154a1a5c5d30baa151c77d40d5815e02b401c80d502fd0c6618c8d35040609341a58d2e8633080c2cb8ad30dbe2dbc18c46df8b2e320c18785d30baa13e4ac68d2f0a8e0a8218cc203049a34bc124824b03fe2b4c52885971906166cac680b502b2057415095d10dc6068c01c85510362347468f826703ee09a4679836d24620c6459b899507aa48dc36f89f70a021fd43e393fd14d629fc16a89d286332944ae8859b04060c645988ec921163dac4e88127123d2cc6528859b13ca2cc405a4319a27e1e1418c923b87aa36ea91bd1ab039e4272918c7850f7d4846a388500a2bf0ab44aa499592f60ab44ca431992a2260c18c82250f36425484892ab0c8a4cfc58d5139a1120e4474c4b1d9c5242840e891b495a7080c14782910b2e2a766418ace92132d3458e8a9d280e2b4a222c4a3088a242206ac0d51a2d2606251844112110f7e4c0896b1306252c1ef897a8f5b1eb42ca50b9a2d2452c1d59164a01b424c1d09084979b3e448ea83a71d852e362f9846e961b2f344c14a19898628642608a028a4b0bec5e044f583fa3172101c2030b361492101c20309ea12560fa9398840748c485c8a5110a212541018b0d0daa48c427a80791719125627a8203161a174c0fe85ab0dba1252586cb0d2172294491b4ff9872a457a586cb0d24763fe212bc25705953fe6576923109ea01e41018b8da47a563c5bac7bf1512521c23783512a112c3685c820309ea01f43da923b249607d42ee86cb246201e45868495840615a457684f503ea1ed403c807d2172294424a835f06b250a47fc8b8d290e2dd473183d513c9125610185692ce62bb427a81f50f6a48c403e90b914a22c8424a942916ea279490883d5171b38547f581c3211512562b481f500f201f452880af015a0d7402a9487003e398c4d080c901a6116422a82691742301c24a82cd13ca0f547f5908b207a43b410489d1057629aa590d145227e0e8489c4b0d8ad2294469a969b161a506c1ac835d02c6007c7fc8b7513ca2c844d080ef171a4034272924f14264592927c4ff22ea0e848a74b8d971a14a2925c1fd09e9490e8ba914f0742459291ec35d290e1efa91dc20109e948e606a817e9d0f09c474351d38242071c0e08b7096ef048463581c316ed3fe68418e0f03863f92746c68b22d513d627a80b49a6707a49cc44f5a46242e4528885104063a3410185970ba6175469984f49f833fe40e0909c9a672c5485c8a511a66214227ac59723a6080c58a85d32b1a) (q (ReplayFast.packedGroup 6 0x14bc2aa883d11ee29cc14283c903b114bea2d852f07a615f46048284942b107c85747bd97b651620bcca9f0572097403380190f7a56340bc836093b3276450a82332c9d280eae38a3915ba280c1ea8a8282f355f40bc93431645206e40d8e89072e402a5a2c5c90d652a7e15c8a9f003256342a9883d03ee15f45658c8302f22b3c7718360953f00646a7452f953e4f540fb951d0a5e2da43228b44a33f116c4d046c18dda1b028ccd0e72146364c814518f8ab6191451d90a6a2bf13540a743c79a760f1c3628263064106c60f481b0a29b18cc68e5143a27601ac2c4913d9906347289dcd7f040a098c74a829b227318ec9da50b9a9ea05f2855c61f270932fe849908b212242ac841417382e6257243dc94310f626ea0bec17d2171257e134845288eb05448374173997e05ccb1882a708ea257a0bec41702fa05cc11990d9ad0e26d285cd66912fa08cc0b94a7594ea5982855c5bf13cd18c63188053290e563496b43898712537a4f9d5151206537a4ecc9d913e51ef63de877496ff347c5bf50a9a1ce3d3485190e51d524ccc86c4179909a05e454e4d4f8572274402b8a250daa18ec31e803b006a21341e895a68713240c1c447bda63a4b5c02b8d4f0daa1ef2824c51f0add291e8248a46a0af24d41698946a09308b4516495d927625744be5039843e2ba468e502197d6125a4f7c9ef2d2935e60fb8d78a01b1dd468d8fffa5ae4c746a787749fcb07dc7efcd790ee93f762e49612929f571c0b98a7508ea05f4112894e99f7425c8538f3f27fe41c2503c5990cb31be432c479fac8216720ecc17312fa59a40ec818d0f3e58ba4f7c433085e42c24f1c9e3140e0b4c4f748b7a04a42ec86a90771e8e33ec84e832b116d3db67e790bb20ee05448664f1982d2051a54fca9f21450f6e1ed8dba92273a4c3df46039226180a769c2ab12be11e44b14a85abc62e0ca2280ab0e6220a4b57944b15093a76aba90910c8a4252550caa1045208d446a4a9f9d523d340938a9e954324541138aa0953f42cc83e90e708463d32489c913045208d44694913953e089c4894e939d2608a411a88829d27225411389529d1f2e0c11a95e28c07180c5314e85984e0f4273fcd1b0441364674e80271e8134d67518f47024e34d2657d331195e34223aad13b228644fc7f2903923f217143aa4d7fa87e4e7410f95551a352b2e583939d0b92167250dd4511a412766b27822513b12856b27822913a5284650d8a1513e62b2c50886ea9af34ca49bc4d35a15a41dc86a84231e8d34ce845908507164222679d38f17e61b140448d1c843f52e401c94b7011a087a0d8c1b10a5133c6af283d099a3320c69d4a898f7e2a24a8f8d1b1f5d32b6680829a99132d2c838428b8e1a0a2c2ce4c5f9dc615446104b7789f20a7212fd32904bd2da685b90cb072e3ab25a2c5150a763f72297d5012a5a2da4297802b06762d143d78e9718be3ab25b4d0a92156408484b9073216e0cac2bb88b6968b0e5c86593ef20e92cde17682b8966b422474c839721092cc612482c684bf4b5c02b8d3b04be1ef257bc165028d2bce0178af295e310ac78c456383a2158a574c08919e5129e36284a68d6b08ac35a44238056108a56fc4d31af12b368e98b768cef19dc8cf4abb8afa2e4a54ac6fd1d1d2a060d18e7e94ff153c1354a7789e2510235fc0230d7d29ce2be8ae094e310ac56f4a03846629ca34ac6e90d291fb611587ec8baf2da43c245798af2175a40dd0011ffe0e447424319827a206a00cc3190402006240dc1370d91006618c8597103615b400c8d3d0c261fe245bc52d057633c240dc31903fe021c2cb88b7144a4fdc0b192bd27f21c2418592d700ae506c1c2803b03ee4ca49bc827504e609742cd881b0a9a329c0ae8a03290e17f41b7967f0f7e2e0c51f822714a3254454a8dba947f13ac4948a132476433a40dc5970ba615a41af88071035289615c8c8313a126461ec83e31321280e04389d7968a0d8240dc81b1a5d274615c92d726523c7c56744c3a8d6130c50148b78632165c2cd808725ae22dc1ad835f16e6015c2a68037006a506c01c8471070a497c69d81ff03ee2abc4288aaf194e021c46489d70e0e4ebc0ae919f13a228ec89e94b1227d27465af91f913a22adc1ec961693af1efc5c18b5f044e2a02464d139211522de59f808716e60c642cb92d703ee4ca402b9379283600ec1c2836111da17542e9856910e33bec428483d9b2220f486083971d45206e69489a08f8f49ac0d8956a863334ac18c45f18be20e8456645f1a2c20e2c8b442578226095a18cc5db06320d742b68aed010e015c00a94870be21f1c98f8ae913411f1e04380f100fd17c62ed856d063209cc13c8aaf04ce2bb404380570f7a214453845a58b123f84307455f9912157a262c07b003d0c662ed85a50ada2bb4b39808700ae005418c825d04da1ef415c870926ca20fc9fb85a702c601fcae04319810e176c576835d00ae0054a43941b006e16940bc835f0ad215b4150831903ea07f455788510be21f1c31185ef0a464a8c262965c8f8f09fc2089281062e29b22f8d673010e17c430c8d6f10a201fc95884d30f4f2cc492145f188b209fc143952f2a690c662ed85a502f2021c02b803715da0a841af856d0be24af418c45f18bb6021c02b8aed06ba0054a43856d1342176c2d28179010e) (ReplayFast.packedGroup 6 0x5b120cac17906b60d7c00c811500ae00dc01c8497082e4b5c136825d11f221ac0ca967f2d8a283442c431d872243220cac46d17b63db208ac17906b60d7c00c849703fe07dc0ca809b00aa3f7467f8bbb02b22b2c08a8beb29220c745f9938f161233cc55d86c310a2087cb0888c90eaa276451d89e716be27741eb8ab6863b05e40ca811529220d6c1af849717d600640fb8acb1fba015418e83db094e10942be8faf2b91129e6af95c887b70c740bc8195022a52441ad835f092e2fac00c81f71596563458384a72cdd0c760bc8195022a52441ad835f092e2fac0ac80191fba2eec67f805503ee07fc18e83db0b3218843cf93d309a219c4ac986ad17fa14a23cfc42511921d4c42843db9fba2eec14283db01de109218ecacb2b1a2c540d18b07094e52dc2ce829f207218845a2826706da3a742758a1713b627fc56b86a4822b00640bc81f7032a2b2c0ac835b1fba2eec67f8b1500aa07fc1af849704ea09cc12e831d0eb6045415b96850f3e281c4308a032b8e2764142898114261394539475bab1a065c0af967f114d045618e801902f207dc0ca8acb02b20d6c7ee8bbb2b1a01541af84970f421d6c142859d084a15ec6af8ba1022a1f366b595e3045229423d0ca49296e11c415895c8863b05e40ff81f7032a33fc12e82c504e609d4152815906b600647ee8bbb162a01541af84970b1a0c7415b968529ea1e7c50388612ba20a142ce89810ae2139445b84eb2bb2279c508431d84ba09cc0bc819502b20d6c00c8fdd1776563467f805503ee07fc1af8497063a1d6c14283db084a057cb3f80da8eb7519c2cc8a9d05710f6e142859d084a15ec6af8ba1022a28fa18ec25d04e609d4152801902f207dc0ca8acb02b20d6c7ee8bbb2b1a2c5402a81ff06be125c02481a314924ed458394b708e2167414082b116122d14ae884eb08ae568c1ed836d13ee19c454086e3063a07543df431d8eba1d6c3e687a1063a2b744f693fd13a50f6eac6842515d234b45ba83db0aef3a8c1cd90c0832b05e40ff835b06be125c00c804925ae015c9948d79006e00d459e8577175a125c5f5951d1192065452d8b091715065624b8beb03fe163454292bd28c6214443d829b155a09a474e819524263a1c4748a7d13ea4c8457e4a8597160f1c18f832103021b8c362847116ea2f6c7698a84971721445618ecf21a23f3c0e487be8aef00646bc8bad0aed2cf61e68bd107a115de12e827304ea05e41ad835f092e311402b8035006e4ca498e92d703ee07fc20b80190aee516c50383d1050a16742b888b715861c0c281967f167a0e4473e8e9f1d2e0544752457784ba09cc24b8b8b161232bc2bb951d19e223da2bbcbdb218240942bb88b6971709741398497050a1674b0983d30ae2494445b8b8b11ea4af456148f584ba09cc15c82811d9e32245ed946313ce0f941eb918f11e92f6e5c183e52bc522de45b90d0960f147458393b497a30a14af288f68f3f0acca5b8a49160e1e7a5dacbb9175b3a4c2974b1b80ae00e401b82b9140240321edcb8b07b60f5c2ad8b1a97173aa41c890c6970f2eb41d78cd896d317044a14b37a44a3b0a54ac4d9114128ce519822d1441299ea348b871cfd1fbe35c93d88c630ae459b92d28c1f1be435641798fde019c31881790c1e2a644a7c2ed06420c7c10286c702ce0f4492a47ef8aa618c6318860f02f2006452d87ef1146332a318c60f02f2006452d82851079183e5b48a9500aa299c033860f02f257e467f958d0636450c0ac82051afe214413d827905f653d403380190c622f4422d894e96d3183c54c4ad180ce006442887852b922b440f381e922792b467f9913a952b299c033860f00323f7c1bb877494cf183c2a94a4d99a20a6c2c482630409206e1878ce08c1f00640fb860f1fca2b2c7ee805500ce05e458a8bbb149a53d4501881b0afa0a149e98d3d0df2405a40dc01911da2ba48a6821f10360704b3e4a4d803207dc7f28acb02b227647ee806717762c54ac681ff149a15f4142951d27a6006c54a95c7140612f45338851190636045a2826714e746a477e81271f4d299e89f8ec923aa049c26880f31ed52936476842515d221443a991391a39183e0bc8019107a56a4142860f1fba29cc41e857d17262fcc58a828510a221ec21d8c8307c22d147518a4d219d183e2be92d72652015ca8e8cd1007600d41e8963f10a11696153896886ef51645fa431ba4aa2eeca2c86cf0c1d052637c8148832b21ec53389cd117e0c6c522417982f209b41bb8ad100aa51a40ca83250d8623e42d28a9895a309b412e92d7265223e454c886b957a27ca1bbc179056e09b41bb8067003221aca3388a306c121be93f89a090d74b8400c8d7925ae019c1b0884d100e244a297cbb512850dde0bc82b704da4b84139827506ed07c655e88f90b1207c4481951486ef00642a9883d0afa0a14a3392d700ae275c570803b100e26820bcc377003214bc0bc826d00ce0acc1b08a990ad621ac5b488f910de33fc5684377803214bc0bc8fe51fba00647f2806706c22c54328856b0af20ddc2ce4b698eea51645b44a9f823212840368cd48a5f05e400c852f153e154a5b4d25511f12a7e7ee8a729507209c1354a73962a20f42be8285140e15ac5c5452f8aa60974139826d04ea05e41528057006a00dc01d932925ae006402493d500a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3541ad807700f20ae40348bbb0daa3fba034c20100f20ae418781f51e3e3fbc00f817f0daa30040348d0a80ef035415c830f0502004425380ad015e0154147829500ee18240bf801f0196046406b858f03aa4e3c0af86fd0602139c20b820126ae558c13681f50eae32241c7902520ee0c2486641d5802203541ad84a700aa02b415c830f015e0a540bf811900ee182400f80d70ed2044c065828f03461e1414082a5010e0124ae8826d270a09d410081f5082e115c9ab816b0eae12946b595e303aa16fc2de855b0eba2a6c3fe8b52894f004496b84a713a2129c00880570b222e7402b801918f61b1c5da45918022015c5ce80d5094e006495e830b0022015c01c92d706b60bcc63d87d50d8a521c13a820103ea09745ed95e321a6164445b44a78022015c01a8039094e00643ba81f50435129e0088057173a03544e9801910c2004402b8035007200dc96b835b0632316c25388512116515474e9385088e11b45ed44a7853634ec36a83d1171609a425349d38022015c4e98b9c93af1b5468549d381aa0ae400889d300ae00e41ad830f05021f5418c8275040207d412e9357144a568c2b883a5116d274e02b82f917392746234807e81ab275c02a80d513a62744a4888511996004405680af18d627324e9c0d50022275c05680af00aa274415c830b1399274606a801113ae02b40578055061e27360648d1681ab332c06a475b802207d43ad494f80564dd247ad67d0f431e844a98225130905ae533939d14922aaa06ac9d701aa524413a801113ae015406a82b1257a18c418580af015a345c06986c500f245440b54757a1ca466483e40d181a248e206ac01113ae015406a875710a2080453647579a2e01e468e87530daa18ec9da81f5273903564eb801100f202b4057805505720c3c1368f1f1a2e05fc60080d30496499447a82751056163c7f080d5293a28042c286c50d6e4e3c3ab89a091eb080400848c9a022071490148a79962340a42fc5af10bd2186187885118d521665ce87d5826604e436447cd8756423a210c193173908566638421087a08523d0c2332c991d5e187801b01a61d5c22a4625a44a189459b83931d8d1e7e86c96688eb7087ca1f4757861e3404600817f021613923aacae108b2148c1bc84148d5f10d420d8f488cb316042c2844f10990c6e96b831b070916d6691957c8a73421421a8f3c884b0f8c59743db8dfe405a18ecbcb08b50c6e03394590ee90b262c08c7c84ab095415141f1ab7e2a0a014cd91005600a473341958faa0f8c1f088bc82f333bc68d865882b3355c22c411583623b8a05bca151e81004600881f1032a563467f831d022a05e41ad835f003201549c28159063623e41028beb292235fc89d82fb10a2386c05b8d1f2bc6571c4ec84bd1afa4e942728a0322c902de9c28d5f2bc500460ca958d02f20d6c008805329ea0454aee8cff063a0d7c00c82c9003602245748b7f016e05f40c78beb0c3e5a140f98ba90a4a0dbc27283da8593065402a801129ea05e41ad95dd19fe0c7408a835f00324e1400f815917d6187c15b826d04ba5a145e082c917420f6e1ed84251e0229548ff442594722b7429c823313cd0f6e50683db23d20e7477e43db87520e3c77a4011832a563418e817906b6006402a93850022007c5bf8d1f084a07bc5f981e72b92547c7dc401182f24e1408a819506b60d7c07783db02be4af43ad83012cfe097412588511de6455c8b3916922c600448b543db82f24e14077835b1abe0654aee958d19fe0c7400c83db0d5e09742da80db03d259fc20087cc8d5f05e40ca811506b64e146af80192bc6015418e835f2922386cae4808d15a116d69c280ef1abe577412e80db2cfe100c20085290f9a16d4a348b2303620ae21edc31d032a045400c88f9292235fcae4431d832a33fc1ed831d022a05e41ad835f00aa4e1418d88f917d50f6e08a825e863b045412f81952b1a33fc0bc835b00aa0c6c47c949122761d520f8c19502f20d6c1af95ed17e6057c044831c832b04540bc835f00324b5c02b8039032a07c49c28beb0c3e0adca2d8ffe83e3097c9c28beb04da09740f8431d8706132c24b425f84be0f6c18e8eaa87b70ea41c78ea084bf3a8c860839d21a506560bc805700724b5c08a835f0032065495e825f13be3ffc3ba86c70b622af4281830116363344a3f88510d5e386c5af894284bf065495e8057007200dc96b811504be0f6c526875590a219c68458e990752424a1edc25f032a4af402b8039006e045415c8a01144a23e428e932a84bf05e40ca92bd00ae00e401b811506be00643ab825f1192214443d82a105361b141248503275e0c0474e83db270a098c133967f1612484c8548e87039223a41f28fce87b727345be8d7b117d097e0bc811500ae1d5c0ca92bd00720d6c1af80190572125c20b8b0904be09b451289d104ea097447c81ed0d8a140cb3f90a911ea3db212fc44d1816097a0cac179003206541ed8bac878f0ac41e343dba5ae015c01a803906b60d7c5dc8b0b1cfe2a2436a85f91d1d06560bc8057006a00e401b92d7022a0d6c1af8019092e06541ed83cd07a229344a78c2710a21864253d08b1d3a51521edc3db149a49541c295bf0706253c102851d0a4616146be885105f618fc6358ce687b723245c58a5b08d20bb418f832102c61b0c1b784e512e2) (ReplayFast.packedGroup 6 0x21f4162403b96ba00ea0b9c61d2d0a1492068c0d113c62b9c16a8ab882d72aa452181a514f504e651d89e70ab6287201dcd1b0c46166401d40d587ca2c62068c9e305ae0b4456240c981920f8c1ea88de81932b6c47240af93222e0a034c5a30b42275202bd1f520ba47a4184911e80ab28744fa403b8d3a1a5c40d403592fe11e44c3401982da2bda008c03b06ba0064008830b062205a4365817b0dba496c1e888f5006900e61398c6a806b2b0c63f4011802200e401a80af015a032491a4039802200ec1ae8277006a02bc056923501a6269402a80190072015c1df861f2171015e008803b06ba09dc91a807d015a00641af884d20924d0c7428e7f070a23d495e946705da4b4c31186c31742115201cc011007600d402a835f007215ac329864f1d160804164882a807300440568318806f0804415403580aa00dc00c8035077e184c80640358022015c01a8039007609dc00c835d109a41244038e7f201a006495e8912806f004402b8039006e01a401d80550caa1d241ae80530c9e194c2b5835f077e3a2c30f861d059203440b181fd03ea09a41628ff701aa064c099ce8704e22622068c3bf00ae00e401b874900760d74029835f01c60352034c055002209dc01d835d00322134403904900ae01a401d80110032015c01a904906ba3a1413b884d06be18842ce8385105501a63118b9d2736268202ac01100aa02bc02b813900d2004402a80af00ae4c7401d835d02660594029801906be05cc2539281261a103c2fb8523173a02bc0c8813d06364eb2034c01100aa02bc02b803900760d74099816500a600641af855500924f540b980d70842076202ac133007600441ae835f00d205ac91a80d31e420d5402a80e30032523c0be405580760d7c008806902d648d406480d3250204cc1ae83551e42034403e805501c615ac3208019040207f40fa84f5291e075467d82cd0f3e087e1f089e482d7004402b885900760d74099801100ae00dc02986c9263a00641af816b043e2e74088840f25025ac4205421f80760d7400880570d920d7c5ce813710bd05ae01d801100ae0d7c0b5413982722e72099c21f0266125a253c40b03222e7224bc011015e015c01d8019109a09dc1ae88070842268210fc01104ee01a410f80c9246a216400f421f802201a401d80192092213413b835d0266125c25392bd24b6141436286c30d8e1bf4a4383d11ffe324c951805500fa087c27344a782660044034803b04ee0d74253923501a626944d044a7892e04cc008806900760064824884d04ee0d741af957d1ffe201c6498d36892f0044034831980760064426835d06be0804abe83d1254620aa13bc07925ad087e08c84a28267004409980af00ae216400880af00ae00ec1af817388b604f45ce4133807600441af80691e4248d402b86c902e604cc5ce4173802200ec1af80691e4248d402b816b88b60c645ce40d7854a1d244ae40d582e634ca034c16f015a1b2201dc01100d200ec057948f00d200ec00880ad015e015406a816b00ce087c19c94f500fa57440438d1700de035c32f945b2d0a52ec13b8b231776034c4ec95c7140612f49c2820108ae14945d08c0306da11d628096210769087e665816b80d2087c1ad816b204109de13b94bb139905ae10f835b00d200eca7a8011015a02bc02a808701aa035ca2d8bbb29764e1412e8d17082e034c0b542cd9a2e034408982cc843f00ec008807900aa01a410f914d015a02bc5f5807d29ea021c32f92ed2986187410081fd03ea09a468b82c701a632fc5148172843f09cc01d806929ea0154008807d015a02bc0438641043e08040fe81f504ea097467d968527aa1494163875709d2279c4f2946b219e16fc870421f8c3e311487584588077004402b803b00d21c1463d8b9c807701a410f865f00ae00ec06b421f8032004402b803b06c201a401a92d700fe0be454580d728b63ffc1e881f5270a080412e84171586075684e90d520ee40946c990d281ab004401c8057015e02b468b806901aa1aa40ea40d5802200e402b80d503a9035e30f849681ab0acc034407795aa3b8a034c011094e02bc034948300ee035403492bd0022129c056808706b6035ca34946700f218c436286c7290e0f4410f87bf2bc608a45618951040223242c98a9108f22a8a10fc011094e02bc0568069061603541ad805500ee035c68b80d101a618c436383d100f21b14a4392bd010e30a40b5cac31ed9035e158806880ef01a41858011094e02b4057805500f2345c0688077063e4a740fc86c508a6087a03bc4a700d20ac4a3494b680d3004425380ad015e015406a835b00d201dc68b80d702d6214423a808706221b2c36e8ccd271e0f445014475802202bc056816b10a2021c03c835b0192034c06882011c362694af1815f06022db20b5c30f01a2511a06bc08700f20ae43c28fef0d8a1b549c78b232b9101de253805501ae01dc3ad94b680ef004405780ad297201da06bc011094e02b4043806900aa345c05794b905720a5406980d104ea07d40b588f480d3004425380ad015e015406a835b00d2218406b859110a2421c7e293851a2e105c06980d108ea42322c8c7531a2d035e03488610022129c06b81d583ea087a06bc011094e02bc056805500ef345c0688079186a114c36a863b276a06c49ce40698022129c05680af00aa)) (q (ReplayFast.packedGroup 6 0x4ec09a817e9497121c1b54a3faa5e034251cc06d19f128a6a788285094528964c389bf05ae24b250ed32d1259285e8eb91c922160c248284a15ab56346a508c4fb0add283668186ac94033ed40938f0a914f1b3c453441b858e0b1436195fc8833106420d485ba4ca2682336d3550cd917dea9796050bed106e42d91d9083648222fbc2c7058a17dca9349ff8ab64a524fbcbab009527d6050918293e3230416a88b08c2b185434b85491a1127b6825910523860c248e545798af2167246dc6cd0daa1b64575457d8afa2c5a406c80d050d22a646d82d11151278e156892c93bb19ec59844a38cf2128a4d2c9a504fd10a664784291dce3bb24edc3a1071e46024ead0831c1e027c76046bf81861afa4e9cbc70146029c6d049cd9d3642740508dec87130e240e681c11b9126e666f82c502de358a435d04b20b6418a2b3cc3727b10b36323852d15e1010e1b580430ace21ac16680430332174c383856910a20c3c2cb8d2f19062dda435c9ad0d52021cad4886b110126b61008042934b1044492485990b222024acd4df040923b68bb917d0d1a45d23b4c96b054e2562317c62f0ed1236685390a50d1242821c4cfc7038e37b2128c20529be09441c44215842a2572464d183233a0e548d648b780be34c2438c30b10c121ae464886b0746237a435cd9f03863a02413c06b10d5007625d801c8fc305d47f944f989f217d413f44998fc212641d58ff88fc3454c8ba839322c118d60c1889286ff062c0c3887e859b010c166856724450b3602182cd06d6174c2ea85690b2e07fc0fb8aaf253e21c2166c36b00861f8404385691a5e0d8c10081f7253e56a424a82cd11da0d2431a93d3104e123c1bf83228fc307fc55747d3935a26e423c89be8c1b07ac163824f0596007c0b6816f008d0aa611582a9143d010e02185da8b2301ec69d4499a29e0e648a444979a061f4a18bd057126d010e2b680430e0e0664285831702ca177442895551a1d0c5e18b835900861c1c285816524de177468784972aaa1ed224bc70724c217749378503010e4e140cc84fd082e113422084cb1df212642c188d9092e0e3c46f45838c1a220224ccdeb210e423479e8fcb0fc10c5e021870724de0c5c02181990a160594576885109320a8218bc0430e0e17742d3925b02ca49849378aed275e140c0cc80871a1e0d8c2c18317121a2e74afc431788de2d9c07983168b07132c45b43178bde17ec2c18591062d1c9e68c85290e4e2e324c8c93b10ae25f245bd5f9256217c242cc889055a225a3d6c5ad143507b60f696108d4b0df403f46938d2607040e68dca8d2737bc0e38fc8808715b4021460d926e08ac498449181d612421eeca45045628aa1bec06503de162a021c3dd167e214402187ad0f7d010e1ee8b3f10a210ec2b4808700860d643c28aed1a562e0c1f18693034618340dd849513e2506c8698dbb0d4a0e741be4693853a0a8469d824904ce098c0b2933502663f02021c3dd167e2144021836286fb10ec5c18085092a27c405493d1267d010e3d6856915da010c3498ee280870a74150824d00863404294837d12191eb63b8863d0c1b16b4a28860c87bb0f749c283dd13422bb46958363069217c4afc87a7256213a42478d6508dd1b4629987ad0675125e8448fe90386384a1eecaed0ad20f7436887bf06320c6c24b85ad07fa011469046d187ba2cfc57688590ad2021c1ac88b70da2125c5c180af211608c401ac0351305125e3c28496916f021c0dd831928361254057908a90b32bb41b18ee3245e1a4e02285ad0c1b3474210c01b1a410f76576808707ba10843df860d06b21124235460d81e222da210c3dd01de10840788b3f15da021c46c860d06b24d2c224846b092a422c1d2908e8c1b021c45b44218b5a354a1eecb3f0ad2021c42c87bf24f210841ee85ad04422c2c30643dd8d2624dc440893912620f74115908a92ff18641fdc3fb08b12166576856910b216b468795a5010e216468785ad167e25fc1ac951f132121662b48859253e354c58581f30a5218646234859967e021c6958aed0ad221643b88d3b2b220a8424a95f304c6059484193350265216646c8b3f010e34acb398aed0ad225fc1ac899108e211aca438859088201ec6254991970612547e2908b07c63f3242cd51f19b6521c29484e503de162c0328859074a0ea4766497f91b2232453683a111bf38540e18fea91b338747f881c3212523268428e1103863f9a45bc5f1101e57e242fd5bb149622ea42cd16922ca1f561d88ec88be317c48a98c412295015650e8054823b005c08e45a5931216944a347698d9a18b46b7475d83963fc23adc3d10eaf025c9d846a9a5de236484545918b223d9421b91548ca713ec294463199060a82070c54701c118360ba9184823b005408e876c8c13320c14e4607ab221ed22f0c001009516f6012804a8b2310cc21a8f748b0f3b8c1b445839e7a421484a8b9920dd0dd66bb85830b0e0dd2280c78500a501de03b8368894f2f043668c5489333b8c1b144978bc211c2236c60d0a1e181a210d41b0b560d241e88d5f0126007a1aac76d2761014e91785e100a50c6e932922f08d611b42a785e086331dc40db8ee303720404b6542cd979a3e448a54277984e0f2a09cca3b13ce04e42ad805484e3126422b41d99aa20b1a02ac055157e0b5457e417dabe6) (q (ReplayFast.packedGroup 6 0x175c3c28b7b161d0c960bc95ad02f209cc02989dd040207dc12e93850f921bfc1928167249205940b18a0d0a3e0c2c2b083db0b32115c9988415070e244c2bb49dd80a659fc0bc830b0dfe1a6c50882b10b32014c0fb825d064a05940b3817f13962f6c9c284170d36400c2b3c0111226159a4e5ca15249112ce26384b2938f0d3c23548dd91ba244c84e48dd922628b244fd617113e237416888aa87eb43ec8d891b907ea4652086c10d00d922d61438ad2914f05bc19395ce8dc3229c0bb82bf02fd095611b960282f305e412a8053116a272c17d805304aa05e445a89cb0cae271c37049cb8af205a41ac80e3139231fa4e3c255116a194402985990d360974b3f8b8e916b07fc12a94bb28b6281ca788053056602542ce857f29da0a140bc8273040230fc008825d270a494420b88b516025a5c2b38195043e3ac245ad385082e5a14a2d8567116a0c9c54a844e916b16e407184cb02ce491409989cd214637b47e381cb116916e65d0829301a903d651d88b51396271407a89c682f309541598775012a166418881790b720bec54346e18ad628322dcc05304aa0acc3ba8095062216640bc8d3d0d66150412e967f150902562ce94f129da2c2c04a8b42880346ac32291ae87373a6c84d839b21410e1e00d80db08020e1a2c3d07721a23d1c86a909d1d46409415d81270c8a27a22b3d07721a23f3c86a8df10bce14ec0e58bee87a7480432291fc852f19147548f4d205241f401085b8852b48bc5fd83d282fb19dc0be81b50a51025e9268ee3012d0a4e52e8c2724890956139805304aa0d7c15c884d0ade4d0cabe835911460a041878c830d66175c14993851612115c3708401117203547a390d51be2008c12e928520ed0a4e12a934320921dd40fb8d0c851f2a0441989751256131c4c286690acd09560ff8a5f00a609cc12a82b9051e1dd414994630b3a15fc14089dd04ba04cc8388b4b21450a4e15c830f05020a2c149863d0b0d0a3e2ce857f29e2584c187821d24920a3c14b829502de059c689828b01b61104282425595aa0ae41408a5f04e62c2412e82551d9e161eaf18b8307ca3d1c86a90d1170241da12aca5f00220ae412a858695ab0ae40088a5f0eea09562cc81f704aa4d144dc8368957f035463f48eb91d62d3c5324aa19be602847534a8fa13e429c83883f52131297e9c28052945b491406a90772182433418490248aef491406a8577219d23a684090dd205a0c2486548a9915223a24e4d4ed050a09dc06a491594be0f841f18914917329741e8472b83ce2afa029c01100a5185634e86148cab136c90e411d823a06ea307caa1145a299411788c0890f580454740919cae070c80a4053890e0244029836b29ea228a221c4430e55121e1b58053090e1954451448783fe121c320809125c2014c45c448786d6014c451440f843a2afc61086d516cd014e04886fd271e080413a81ff06d60244ad686fd090e19446a2860f099a014c3ba925b06c605a413589c91079014e048836b0b3207dc0ff84871a8a35dc37e805327c6086a029c6510c1e13342b582732a920acc12e85fd037a014c00b840e95572aac997447788ee223a048c201012112ce2598b4c93a7225411488828e4f2544ad9895481231c9c18580910af20daa4e6c9d313992b4672881c320251c9e1b580910e4e34142bc472786d61c9c32a8641012222e61b58579062208ec3ba8c9b16e2097421996570bce31a2393c09105eb228c1b5409181221bfc185836b05ea1a5c6a542f586d6024456882b70dfe0bd419281650b320c2c3e4872704e622e44d04ad181221bfc185836b0d3613ec15b856e950f35143074091840202d404848b988b62c7c5938d4a90270f442d78ba482e315bcabe854309f605c478c444fa48a0352048c59906d609cc13a8091061e0acc64193432afa3b3c359919e8123097413a81f704020dac13982fb0b321a0415c86410ca235146bb85e306c648bc048877500522a1c9ea8d351026035422783c31079024610d8a89012217e2409c23b259e326a3d5c81329bd013e3d5804e916b226c45a88c1117a4ea445c4acb9c76027c7764ac590fe24a41f3892a957f30e410d4abb83221d1a55ccfcf21a2072c6f84ab395663d2a500cb1d1b2e13ac0e88a00940b08d450248a7914e2baa55bd0cf1dfa027c72545cd8dda1732559cdbd013e39da555cdb7013e10a2554c99f111a08dc4be4aa3832e2aca2e8c5d124b52a76a8380f28dc3147ca9a86e0953719143024a4d8d2e1a7430b8a4c8923068c090849094df27641688a9b2ce208945374a9b846628ca04bc3cd0796025cb2c4a8998be2a22548c9e7147623ac11a889e81ab31e406a4a899a1a147c6104a87a14e3cfc93d9096950b342468185fc950713746aa432782de059c0a34255864e0952540c9971132262407a89bc94f70874686821b0daa1b3c61c80cd2c4529ce61c924884ab343410d817504aa30e2533d52f19be0e1a034c5a10b462adc03482d7150d0f4e77181b70a9600f41e949b9a45e23ce5b1935c91e30b140b689b881ab035447883d711e5087e10f89e694bf24441f28b5487bf0c0c1ef4a5d812635c2513c03d07a127261e193d28f931b1c3e446c1939222ec52e8a270d82297a2b0c6c50ac127c64f8889a94ab527415c4a51986e58b2526ca811a1105fe46d846e826b) (ReplayFast.packedGroup 6 0x31d2222c1490cbd035e06b840b8b2e341a06bc0d702930efc0bc40d781ae16640a440d7888a035c32d81f704024e1413f8c750f92102c3ba830925011f260a793d509d6248a32dc0d7088a31d432f8d230ad607dc1008267089e038453d8775270a27bc4ae9546889f18ccac896c108a5035e06b84458b2e15b469e865a81af31d42c694ed29e2035ca5087031a4618cc1428d85012a31b43ba93af09ce54bc147c133051e4272199c90d06c5035ea7894ed09be544427480d718da28a410083271686113c13f40d789d2544426f94f129da31d40a09385050a197c6938c6d1452111406796ab04ce03541b783330ec21dd43da908b164a035a360d63113051a864f283e3113d1a6e69e86610ad6266233ccedd1c5246c400991948cdb456470c8ecd1ede004c8b64655a8e224a231cc7e10e91159e0e185668bf7107c59d45b9856645322c3c639138d07b633d81ec87830c141e044458cf211122bec6791301159e2e08d6689b7107c55244b3886a4ce2243c30714ed015e02b91a884ef09dc1e6825314b9113e208877110190d361a688b887a70c84571831e878f4274751812d219d0cce0b6817514710c2606c85fb06dd05c681e915d227e458c18490ec81db03b400f41478296042c08884148147029c0518dac821b1f8414f405581e2328a014c3e32c1500261008055001205e40c88273266a014c1588c2b028e2c0419381110afa07dc12e967f257a31ec96d86c50d8e53b404a91510526035446e400984020024971802910a201540c98a95185607dc9c2810d04ce05c437e84db0caa19b4aa389cb0ee905c69718851012a0a142b0410d832630ac13f94651602096426d94ec8053080400492e300aa064c54a8c2b03ee4e140148267021a166426d92271b01043618794f129da0a141b787e10eea0a6c689813527e500a60c98c2b152a356c971827f266a0c9cb0288f700521dd49978991166900a63f0810d27d2007a004c00900aa00a4078938502e10bd628f86372b2105c682487c680130044014826703ee080402a82f505ee1a04078938501d6047c684836f0eea0ccc004817086df30e41a8cd1b2491002600887750666214456c95472106425484282db1b1a14d43cb908d106e0022199c63b053a4d0c1b54325961a0f8c62442f580aa11a4a7694f100520154078938501d60804133828505ea30e45a142f58eea2684935817190a22cd203bd451035e1b5469d402980aa047c13f820116024bf403b86811506457c350869b270a58140b880290eea102c4548851124900a6014932f13223cf484a90910666423203bc05500224bf41008b0104fe228c14284870eea0dac008967f1d3a01dca2a8ab9128909568469083203a4224184906e80db1b1446d4055864a16742bd9613050a07dc10088a329da015412a801100da014c13982b104ba025417a80d5032a16e4a1d8ac51402284c25942f58b3a15ec14288a30b1a21cc008858706d2180c1a8816f114e0dbc17a43518c06244c1a88a9f09ca0bd61e98a131d261b02036c3252c260a1402a8255063e059c22781f7064a0a141008055063e058c0b3806d29e253b45a1859d0af60b2c19086c50022228c12a82f506de13942b3827f06d222d477183c68acf4e1420b8011050a228c133844900ee45442b347c780220daa17ac32500220bd2192c055064a296a02ac25502f2163402a827f0f8e228c24387751d3a1f2451289bf13764acc4db4487a9da025412584869153092c12684868f8f1a0402a81f7040209540bc858d0f8e1dd443087c909d61a8434d8a111d3a26ec44b89b708c225523e4c775123224ac496887f1252247c48b85a307ce0ab452847c7a68a0354145834113be3d1c86a8ea3213a10dc09386e1800a171e9b1846c8683171cb0a428ba6864124686405584ce07dc3e3859d24a2228c12a81790b1a0044370877500aa218474e9071214e428c841828b28aa26dc0d688510c7a300c1a047c783ee099c9878599040209540bc858d00221b843ba86ff1d3a1f1c8418e9915b222a403989e88f8f5154428843b10f61dc4641829d0de6068c1a046ff90c24c3c2b793432afa150c14e86b310a2423c8418e9915b204b448e46e194f64d0c59983688b8f19243259204890f346c50d43418e4e578c9b98b8284ab4b841a088a304aa05e413f82012c26121c124824b14361dd402a8e9d143a3a6a243c8a302f2214404a87751d3a2894841425584aa0d0445181790022121c140820103ee099cb0982850fc2106c14f829b0d8a2ccc1b58509270a11240b3841724921dd402a8a8e890f228c0bc885103ee099c04a841b0eea0154841425580224d2c1a088a306ce228c0bc81f704ce16745999251161601543ba90a7212e428c7e390831bda53cc94c4055913e01544f38e9d046e08bc243910704a915de3ba883c86831bf496f83408ac31dd459a44898dda171a1a0cb090681103e3ba8e9c868315dc2cc81790dfa08040fb9385081e56bc07995e7019612241a0840b11ee2cd2207c68104fe158446d85d7101a271c18d846b0a5215bc3708349081e56622ebc7711d9e1f1c932457782f22c242cc8851190615dc13395af08a515de9c2899110a215dc94087710f8e3b3a2bbc27f04024e14208801113222aac42c456184fe2694208840b2106425474c8f3d210a00a4b32908c87b7)))) (q (q (ReplayFast.packedGroup 6 0x4dc15c801f061e00fa149caed04e64af438382b924c20d3a0b8c569007659cc6b78aed02e104766ea8ded1bf2364c6f4411580220d8c576826d04e60814149811d27f20c9c5e7811485272bb495e870724c2045208ec49704e6116422d811d176e343c149883f022907be01d85da822b0ae4139834f022a14a456781ef1e3d0d3e291897f13720d5c07f8ace869b0ef48d44091812207440e28dce86970df40f782048647382c1d58e0685d30eac1ca8f9c854738e4718839d1b450a5e00d83fd22a1093e0c5888884234e1c66e821c83f7005c1a641d9986e247a0bcc4272159035e1138a7c812b229425d88aa80af3944781809f21a900ee0ff8007800e015c2cc86970d3a025401d85591a7a084201dc01100ae025418880070d3a1a5c2cd8a1102f200ec008800700ae1a5c34e859b012a0c44508817901ae5b6442885990d46293430b878d0f9e3434b6381fb270a18920bcc0950622015c003861506d1025602b859b000e09d4b6c877504fa1a8c10084eb0b3609d4b6c814f002207dc2cc861d149a09a4304930f0dfe21446e38ad91385015e02b938500ae05e400394ef077e53b4a788c6d050a584c06b82690402113c04a8576814710d43494057800e05e40fb820104fa09a430f94f1050a16744519251049e111c22588a100ae4b84282816703b21b5c3ba40578b3a2e44142897100ae272406a835b0692028a127ca4b06c2019c41e41d9829e04cc1cd417f8dca1a420bcc00702f2035c9c2817e82f3001c1278178836b06d468e41798022001c30c8d2f01ae07642cb8b6f08965b8c223923f155e07dc1348201114205e4428885908761824a38855102fa2acc099867882f300442c381791206038c4b883530cd9093e2b490c283b3035c003817f8022010c0d1812102fe34bc2f585ed06460daa0bfc5690aa20d9a0acce2b03863ff206bc275000d002622180da800f035c003859b0011001e0088006823b056427440e3858a337c43e406da36a19148dc400780da0474003850b02d2059c0b28707275e5b8c970859701ae07dc100938701c615a42e98d2f09f23bec9a583ca81c7057465386772aaa400c4288dc714760762036c11d0b2e001c97080d70572320c140850b02ce05940b196e30e0e4ebc0fb8201159e09749c38ee3058a0d8c9c28441082e01b4071888080db0a5c44f8a8f111208944414007823a035c0fb8007155e05fc133806d0cee54bc1638c97058a337c69784e50d9a05b42298569266221443df8971246501b608e859703ee001c0bf80d700da099c557885108760a042eb8d810c1205d40208c5f270e4ec41b393850892113420b80f128e204cc1fa406d82fe099c08e8007155e165c10081f701ae093c2b485d31a5e1aa403680f101d64e14539804306960f2a036c133170601b40b88c9f02924502127c267155e076409980f1270a0d9c599804283b330144ea9217117d05fe08e80070b2e035c13f81d90ad217542e98d2f2ad613e40bb8acd02fe1efa0ecc00704fe04740fb80d703b219dca97824f1a5e343c1b7834f0546329c174434f863232c2151c4e504fe54d422b89a083b3001c13f811d155e165c10080d703b201b42eb8851050e0c6c237846b1b8e00641a48a3b10be44fa0ecc007023a2abc2cb820103ee035c0ec8019054621446418acf18be0da2151c6a9170506e60dc854b0cfe29fa0ecc00704fe047455781f701ae05e4428824d04960dbc08e80d7000e2abc0bc885908760f8ca3887bf0e4e04cc1138c05272e261a0bcc7bf0266485a003c25d023a165c10081f701ae001c036817927ee0ae43c283db16ce1eb20bcc59700da058c0b2816726624b0c6978c9f171217e2003c00701ae2682003c25d04e6047406b82a3000e0feca8f955b2ae60d649ed82b8800f07dc15186770a3e097413982a5023a165c10080d70b1a07642ea85d3000e0c3c6418bdd103634a42f986650cea0d6422b84a502e20c9c9c392f1015e05e2003c41701c20ae494f830b27ee001c694816706b24bc43df8b830e4e02bc1138f6c83b3105c2a68ca706d20dac2fe8a89088222840ec41798f7e2e0c393822707be260c0bc890885470474697856905460d3c1b442a3823a34bc2b48d0f04ba09cc10081f701ae1534653836927b60b1c62f82b9054600645c18297826627320ecc7bf1706076439382270caa1f1458e8df3052e24b21e5c0e10572010a147c22b143d076650084eb044e51c44a84179831a1bac16989728293052448384b11221028e0518b8282e313946ab917a81472adc0518aa0829312ec254890a823b035c00440f591d2429a071ca3b1399035e06b840b01c6166437c81490d35038e222856b01ae1634a76859d2c260a14636857b0af205e407a938d29421c0c0718d850c6633240b1877527e20a3a07ac0d7088a15e40bc94bf0b3a15ec2b594ed18da0a14b09858d0402196c1af8359139203d413f811d012a03843ba860d211642746f88fcf038e0c5a08ec417049218e41258a730eea06ec7a390c1213a37c48128ea3005a049c002832d004604cc39a88a108ce110406290cc81eb0d641e5835f0ad61124226826701e203bc02b849b02e207640cd8a731426258407a811d13ca0e2232dc445040215e40bc856b29da31b4142961301ae196c22c827f061215da32dc0ef14e615da2bcc30b0af2) (ReplayFast.packedGroup 6 0x203c5ce8cdf00be56bc20b813f00864d2c22496752dc612744b8818d01220d643298aed1a8502460d68091147504fe9c393b10bb500e601c817b02d2161a01cc69d0d2e09f436986cb061e0c44185877519361a7c0a0813f191631c4356868d0b4a00e234fc69706220c2c3ba86dd00fe5ba455f469d8d9627e234cc49b0bb11a5e36e86cb0d23126c2ee467991da451c8a08689228919d621884c88cdb09d412e8106826b2fe49d593050269199604685868cb700149b194bc885b10d42168f4a8cab10ec1f0887a8ca7105c7f690ef136205448ac46398a6a182a316c0112b850ff61fe8f928c4b45a4764913f22d63dac9999162822f045c980461792ee0ab44b5461589822962306c4c714b117f612682f48bf3021c43d83d7132a293a0f0c00b005a078410381ba856b1c1415a8ca88beb504442945a7a42e073c0e68e2a8b3704ec0b945998c3a1be46b04543a57a0ae2064c90f01920ab442f44dd887e1b6a26ac64b0ac512de62f8b3306120c6a24bc547187e4d0a193c431025600120f7c09b007504b60f38c350361041e0969137092e0c9c8789081020e004470681cd010e04b489b91252852170c03e81f503fa524416296712201041e0969137064e43c40fa81fd210240dc880827f062a03740838fe314f607041048a23167e4af42348a5b10e6183c0b889c103de1a3ca24410783ea07f419393291c1a44048789081062a073408380a7224904b609682011d7d04b60089081064e43c40ff9101062a09fc0fb806f197a383404f81cd020e07749d59305058a04d44e28a3b025a16642e491311b021acc69e8850820f22cc2348a5b020e27c2193c3270402004405a803b064f44dc193849780e23afa239c48f2a290c9e193912488ab00c4011843527760df499c87a90f66003c3af872503c2089ca704327a26e0c9c89a9081002238341398f61004609b488080a70742442c1ac9117071e115488d8721067a1cec20b800501ca0314895812b088244c222ac0230ce50c9e84080111c1a09cc7b08023226e15540e8852b0b820c9c88591250bb6029c0268b79222e3f8c228c04503ea22f4ac7807918be0ef49c28a492ba50c9e89b83a122490bfe33482d5096d0a5e97982bb0eca1e4c16d41478bca179c89440b39aca0062058c0070f8e0bfc058803b00fa051c9a580b2828f02c401d807d028d02c643b80b0828f2a0c9c240b185fe5a2c9c24047a90e0a5c78a400785fe011c03e8007028e09f40584147816218742cd8451008e01f40588327109a4124abe856f268617d42a1854505fe051c110c8132545051e17f807b290e4e6c94b8221028e1154437422180fa059c0c882210eea20aa193c30b06221dd413a861d10c1053e3628c4281630bfc946968b0b364e6c09d90490ade150c2a2886e808f011c17f84dd1141011e00880b10b360bfc02385450ade31745fc8006808f0bfc058801922be166c9cd849704d2581412e80470ade150c239404785fe0064193814f09aa011c6a694130ac3001c25344d58df2151ca688c5d1a061adc003862d1689125e228859b05fe13549a185470c3a317424b827e89ab0bfc0a78019064e11442cd804715761d1c0b482f704fe125c09d8a550add0bde34f86990c3a2842058c27d05fe166c228827304ce169c2fc83df09aa0bdc075813b109a4d0c30488510ac200440584561840a354ca8a8560827735145e040b184fa169c09d8d49016117e600890590075169e17f928b243a00449f3800688a3169c22893848b4f0bfc1008c312709114626e82ff150611441af86b10b4e00ea2fac69f0d3217d432945a781664d2c5fc459b8ad2166caaf85288b371bec2cd85a70bb917ce71c81c3200917b6948820485d30ba47c783991f11175e7ab83951ea916f67058dfb0d16383220cc417261a106225cc32f097116ce2d985bc807f021c01f40ed81da26822eac03b0bb1174e2f380c31335174615a87708b7b0d2447793e307a116ce1a486c70ba1165e00880b48b0f004405c433386660daa2bdc5b307a115e60438ac28aef35145de41e38aea078a2acc61f297d155e5b08bd5177d14168e891c30732473227cc3ab182913ae05a803a898b155c30244a989960fe46ae85090d9a553a24dc087007506fe6128a27037d125e2cd805288cf2b7c262445b8046013a227c395219641d46c9902282b305640e881c51b91063e04387bf0e4e08a4af1414d8d8a2caa09ac18f029a03ac09a4445832e023c05c4443a71e1392205c68d16ae43a2201d0e10d16438a1fec1271dd50fee6ce80711c150fd621c8fa6826b347c09a43df8d8e1b3c35543db90165a0a151ce4505450f2e5198a36852b545414a41ada28243ec7fd91b9035a46d21dec045003d047608e8df68737238c1cd91dd0a62476a1cdc52b0a5a477a149d25105250df62de802525710d8614d829f0a9e4dfa1abd20520be480c8908d9323550d4e29a8714869f196495142938cee14a2127d4f509c907be1bf8940831b428487190e120f6364c8134171946e288411788b081a715b4069413d831a093c4c14115873e42d2069d4a30ff100fe139803f063a09b401d801106c621e418e845908b60194958807f24c20d241e28755027a1b2c069403f83de15a424b856d04e6116422d825d00760044b398363022a07d46b78403052605c49fc807b027a)) (q (ReplayFast.packedGroup 6 0xfc66da8f3f03a2170428640c7818e09b413984e31ef600446da8275009209747a983f103ea3cac79f8065067a0d6420b8f7d1ef2170c05388631e360e947c0967f1efe117c5cd82810f6a21b407044e384e609b41c78f7c87e33ddc0f2c3a11ef9031e00880c681d30cac07440c7818e163447c40c784da09cc06386391eed031e0f2826d04e639b46da825d1ea60e747bd80c707623e02063c06b0b12537c19e92550f560d1c6598417076e12147bf84e3018e0a041f8922f1ef1079613682731cda09740f2839d13e63dea31cc26d04e60ebc736451b8c164da469c432983420ca428d874d101202f45f186388c6b36fc7058e61084638e2317cee327620d9230dc4e509c221a430d862d1779056e41092ab0efe056a109c5a30425182615987488acf364c793452780ca2af42938a228043008403ac0df0e721cdc394871d0096002c03a417182e2159c1cc838f23f9173e06185e719ad05c62b3838f072a05c48e743418186179c64c41718ace0e3c0b883012cfe48149a591f70a623ea42e78e4d0046180c8d5826d068229c2301c0c529b249b22e7c38f26963ea4b3f91f7018a4e1420b8301240a0d6c8f1845f2a7e20b493681fd2355159e2b391ea8b5f031422f83f328fa1f7a2b3c9e1074a47c42b3934b1f3d159e0b8838f13c20e948f8830123e659fc8f78567018a179421b926d105a20d43eb92e707e649dc22f8e4306b647822b3c1fd234505c60b883a91ded05c60b88efe89eb080427a44f9874213e22a8c70724c1044e08991c48a43061c31a44eb867220aa0dbc1bd0a3e0d440db44d5862629ba154c2ad055112762968a9a8923494453343d18b560f440b3850a84af019416781dd2852007c09996bb0cfa095a224c4350a66594c1be4403823619f4b08413580fa04d21aac183030a22220c9c193034604842d784910eda0fa42c740ab81561ccc2e7434f8eea014c18f423d8f9e1544a2c4049809206b42018fbe835b00441624049847a01240d682c5ab8600ea11ec23d054a0d3c0248fad035a37041aa8fbf1ea2029c2e188bd0cda494c136825d016a50a40fa8f39058a53e211ec049035a37047ba834f1f5a3d4405380510e3e1dcc22480b504023efc2e1823d03fa0c547c3444980923eb40d68dc11ea2029c440834f809206b46e0834f1eea07347a8434f80923eb40d68dc106aa30642248e7b03ea08047a88fbf03863c941c784971f464d141a74449809206b4037844909d63efa024c04900223702228c1d30c964c22024cf510092029c7d640499f5a3ef424e8e7b00920da426a8f7504023efc2e081d100920d540fa84511e72159c792449d88923efc037804909d511261d48fac86ab3eb41aa8e7b09360ea47df435589363efc1aa8fa3071e3eb2205c49b0bb50d5624d85db09363efc1aa84039f2a0e847d6435580ca3d4424d80111b82021c4078359067a3eb4576856d290e518c0538b82835b3eb41af8f9507420e8c7df82011cf505c61ce91ea807b068c0908b9d007a01045ca416d82ea0a7c66e40f58576379a079c8d90816100a065c57504120aec0ef4091a14241ec15d9026807307f40fa827304ce032c0be817101ea09f40488201093a20e4079813303fa08040fa827d04e6099c0658011007259d40a7960f26960a7414f84530f962ccc0b6816506aa0d9a079c17d02e20a0483890a5214e179c29880f3082e11243059675105a55fc05d8905213d03ce008806f168e03ccb7387530b724d0c0d64449a14e429429890710bce105c305882d0176241484f957f0892148224ec1fd03ea09cc13380cb02fa05c407a828104fa02441008681093a190431984532b5e04cc30187750f9616c636385b10d35180e20b86810ca641c485290a7269614c4a5e9247212d127634081fd03ea09cc13380cb02fa05c407a8133012209cc13380cb058e07f40fa80f5002209f4100806f035a30144ef42c7a6862134304417da4a205f4556417180f6124465640f5893a0c7c28e81651b01032e133827304fa02440fa820103fa01bc065846925c20efc52d887307a60c7c19081630d8603d40b88255058e18bc155891b12ca22144b18603129118be4aa8897137624b44db8603897e305a163c917128212fc4988943182e220212ac947137e0aac4b44171a10642548498ad90d1625e207ac60f01ea19e4432957f2a0903d630180f502e2274c155823512c905c648b82d502e103d630180110c9238bc0e6852e8197024441c862f04ce09cc13e809103ea08040fe80cb2cea4d2c432957f01ea0b1c12a9082858f080413e81fd03ea024413982670c5e032c253885084ab4074849906f210a42342138d92819709542d29083212a4074849906f1b26105c07980cb238a04ca12ac01100de09540718293058e005c4788b9f10a24dc40d642558ca62194abf825510a2197c2da8c650b1634f45c746538ca6105c54e4653831a2d5c09990a48a43203c09985208c5f09cc13e8091040207f40a080f125164e1441c862f0cf225742608403214118be2d290930f9a421224ec32107a6099c3629590835b37b484190a3214e074c3238a63148a22fc90c86f5257e2a345159345149d04fe5ce93b081230244139801101e212449c28042812309cc0fa820104fa024440787010c5e1972048c01104fa07f41398aaf04ce07d410080dd00fe) (q (ReplayFast.packedGroup 6 0xc9a1c0c25d04ea041c00881ad009a0ef41e891092266382cb3f852d00460e0489443d184ba09d40838531077a0044026826d07a243cc87e8dfb2cfe19140118a71070d0f4612e8275020e013421b826d00220ef41e785310d160f447048dfd0b7e1914b3f846d06d2381442e882d105e031499987d70e2636741f9855d03ea117429d8c5f1b890f4612e8275020e09b40268011077a0f3c301836b04ba09d4083967f224e19142b19078879f441487b8e032cfe180c88e43c5a5620194222807e877b0ce43e343bb886e008c2e743b997ca4faa1cfc0bb27d50e7615d805d03c508f63d788090f661cfc3d480bb024e3c0c75a843f04790e460938f051e22180c789438d871a04ac0938f0c871b3b8409491b6852338a46fd86890bce0a421c3d0f929b6389a1c0c64514e10dc687f81271d790d4e8da920d0d16482a174c5e727010b1675690d5075243a2159c3b91c8d0a168cb86452335090e1a091c6847b14d406185e718c507c63848690829b0d4c65d411989360a12063c52d023101361398011018e06b46df814d1f2600940198fbb1f5609d4024852d04da3e1412e8f4f0bb60744a6680a7009a2de47cb8f23245e3b8c45e82b1011a4ee452185f52c9105360638273035a07c40088dbf00663eec1368f8504ba3d7c13a80491e9e176c0e894cd047a05340fa82bb1e6d08f613980c704da3e1413a80491f6e1ac43468a6483e309cc0638033035a3eec0088dbf1cf23d3c0e8809f0bb602d4a6688bc829b4e1420b852d2cfe3ec4aab86451f65046634684390a35014e2cb803a806700cc24d82c506be014a019c27504e60124063825d1ebe09b47c280331f2e0d641ae8f931b7e3eac29a81ab25321ea405d81190502090c79b81f5074639e208ccfab06ba36fc1ac8f93245e3c8c5798f4e806700cc2b4826d018e09cc7c2825d1ebe09d402481191f62316420e845f02a22e6c6888f2305020aec3da8f3703d214a40a685dc82330cfc13a826d00662f6406382731f0a012408c819f80220d8a08cc08706be36fc7d5967f1f6e5b8c34684ff1222029c7a7403384ea09cc02480c704ba3d7c2f3826d1f0a00cc32082b3027600446df819f1f260d647cb8fab0ad6195c3288c1302323c8c24b92592d7e3374a2c801503e23e841c8838d1cf23edcb3f803d172a50a42518442833f06acb2b4119867e36fc1b19385082e05447d8967f1f6e5a5c34684ff02322982019c273018e09747af8275268621342b78f230a8a3e5c0198dbf06be3e4c7d581ab02a23ec41d1838b073e39e47d08ac11f6d00ce063827326863c8c2b785450a6e2134abe827504ba3d7c1368f971f0a00cc7c993851f56105c0a88fb12cfe3edc1d3838d1cf23e84032822125462eec03f403380660cac02485e7034214d40d5929902a21ea43d78fb10e221d3c404834506e2182c1db8fa10d1a0e042478fb68233070c7a740c782320ebc139825d033e39a408c82750092031c11e8e650866364a11ec27304ba067c734811906720ba41ce82750092031c3459515047a10a421c848f1ced08f624280490a62182c41687d717da39d424783ab1ced046608c8273033e39bc13a8049018e097473483291cca01ac1ce411984e60eec08c83a91f15046613a82730092031c194839d07523cc4035c589270a09b412e827300d64954a8a89f3104e08f42db81fb28b204641de9257070d0eee12e807085d3067c13a8273009209742f382e8873b067c13983bb071e0e7473943bb84e6067c73883a91f310ca65f08d9285d301c4734419f84ea09cc02480c70d16097419482e9033e59fc9c281f5082e0eec1e28f571eb615cc2f28290833f0ca413a82730092031c136825d07a207d42eb83f10aea364c20b82bb0bce1a2c29883cf0f1e205c41682d92da2181418985bb0c820a2c2b78537033e0fb47a28f9b046617dc51943f19e5e0e5479643d1865209d41398049018e09740b885d703ea179c345853107a23e24796924105760f3c0cf8817105a1314b6843d1872a3cbc2ba83cf102e544cb6843cf8ebe02ec2f38ab485d309d419482730092031c12e82e9270a105c0fa83bb078a3d5c1cc8f5c878b1a2c2f38d93052215cc79743bb89c6170c7988d931eb10ca613a82730092031c1f8938503ea1434194856707760e842af43bb87ea3e2a194c3f10776123c270850d04da07d413a82730092031c34585310b1a019424783471582148c2098017081a4ac42c0851d0ae2146402485e7270a06ec03e83cf078a0f447938f411e2e3d0c15d853f06510f4631c84df07a2183a31ccd9525b61dd2270d2b100ca01fc270808f032e161a1ddc1f50a1a0fc49c2827504e60124063868b0c7215d46c982bb265e0eec7d283a11f190eee02485310776555c2e1820d841a1dda31cd3851e5a0e8479845679b263cd41d58f2c8a1b09cc12e83f1270a3d541d08f5887e3105c063827504e6012412e81f509c614346c983f10b863cc2286c27304ba09d402480c7082e07d4271868b1e5215d428682910bca3d6c7ac83a11eaa59fc1d28f5c8a1b170c7ac44e38ace3cea1f8c4170d1614c42f38d930c160a4441685710fae4a442428bed1e66123c79a83a51e61031e13a8273009214c4136825d1ea600446da84e31ef6031c7c183f11eee0cf420b8f3f03a21704322886729790a4629882910c15) (ReplayFast.packedGroup 6 0x203c119808715f1000e035804d0212030c0088275024603d40a393852cfe07d420b8e5b1bce04ac34782db0f1e1e543af92e703c6000c07341479c760e8472841239b62048cb3f83af1c75048e6d883b11cb503d6084801104ea03d2035c2750022097442e8109009a09cc0358123270a105c22b814702c214c46c9860b105a20bc41887d70e2620640c681c303ea37546f185c10c8a5b44289855c838704240358123270a105c6c980111b5636645f684852a2a36a41c78da6831b009c09385d282c301ac13a801104ba217472f81611b620ea472841618a56013408480c3002209d40fa8df91bce170415d8575041a091a0a3c06b02464e1420b82750022097442e804d0212030c340868b1caa051c123877b25ce1f745f684851ca2058408f812709ca36c41c783c51c8d05869c28417000a01320a3c68b270a105c02681090186004413a82bb05aa379c0fa8db1004e039c39a87d717da1214a8a8e51071e391a091c2750022097442e804d0212030c0d68273073636dc091868b1c7600ac19d894f0f520b549f6412384ea00441398db704ba217402681090186048c71d8e5500560cec3d480bb0fae091c5f682bb090a379c1ca95151c8d048e13a801104e636dc12e885d0212048c026406b84ea004412e885d02120134139806b1b6e0584345814682c3013408480c3002209d471d802b0a660cec4a787a9024e02ec6d8824701eb07d407a41478a62048e6c9860b106a1ec426e8e351bb24ccc0fa8da280d70d64035868b024501ae9c2841704ea004412e885d009a04240618e551ca238fc5d9815108be1f7c3ec8dd30efa1edc2a38245048e0a0415d81bd1bce00b403582b30685048e9c2841704ea004412e885d0212013429883290c1620b43eb812326662ecc6d281f51bb5048e0088e491bbe0e3c0358e40821300440d6804d04da097413a8107070204240918dfb0b7a051c9c28359082e37fc0b0967f1c0a217419841619c060e947034147820e37f4015843f07f649ec0a686410a2e21743688395064616ec11e8e0082470134011810904ba09d40838011035a09b40a3816103864e1420b83710d160d140fa8123221e0f3c0ea8031223e04ac193804f0e721cdc3c8871d05ba08c40254123820e1a2c9c284170a62180c0c680a70b860f4440e883502465b421e8c02325ce1c8c2f0418da70a105c83c967f074a06321b8c02321ea43dc8388031014e012c390873b24ee031487c967f07e10d1601181070a621a2c1a2926700e23ad475b967f074a3ae21a2c12b024e3ae4b3f86031d6d070e0a3825d20e60dc40a3816104ba440c0188275020e042413690f30d160e040d6804d0e5e07d481883d1086e0d1457281c3046208d47ed85472686317415b8afa87a300c43458023086e012c1a2c71b0e421d44404834508da3f6c320934286e3097408481470e5e051c12e804d04ea041c13690f3021216ec0b081f5206215d4b68881d0e4641cc881803100464414053804a868b00c429f81c317a505860a3825d04ea041c026838106b210dc084826d21e61a2c2a281ad220a05842b78bd9007e268a0b0c25d04ea041c084826d21e61a2c1c081ad0ada04ec4de85c320e5051e026802304ba09d408381090a620e0400881ad04da0ce421f833b0f5e1f9c0b08147068a1514608848108fe047c32084fd0ade2f6401f84c309d243ea1a2c33906c5051e026825d04ea041c21f8023021214c419d87a90fae05843ff871107021a2c93d814d0c82145c28a8147298a44441d78eb30da20e541d585bb221a444c11ec84d1581051e026825d04ea041c084868b24f6190421f80230a620ce41c081ad04da15140a3416184ba09d4083804d087e008c084853106720e040d6826d02c215141a2868b24f619040a3c56f010e2f6401f83a114ae23f4608825d04ea041c026843f021214c419d811f028e08f21a2c16108ba097413a8107009a10fc01181090a620cec3d987250e7e09b4224800115ca0dc41a28eae86e309b412e81f518be41c40e18fd882c3097413a8107009a10fc01181090a620cec3d987250e7e09b460892770892596c00080bd15ca058487a83711d5e07d481790710aea11521b8c25d04da01340118275020e04242988c110892596c21f833b0f661cfc0009277017a1c945728161068b027c8384161823e117412e8275020e013421f8109067206b4139868b024e05342f181471d6e1054986831d1531051e12e8275020e013421f81090d16053428b809b03ea01fc03286d1046a113a084c04d002206b412e8e0b004632e465a826d21fe0e0413a8107086e0dc48848359028e4454897912300621a34095832709fe1cd439c87370e221e443f8871d0fc60b6c16e86750096120c23f866b0212062437883d9013a190c23181610a7a0d121b8c25d04ea041c29a8370828f10dc1ac967f222a44a40a385ae86e3013400881ad04ba382c13a8107086e09b494c933918221ea43d9800d023e0dc43af872515ca0df40fa809b206a41fc03f822700ca210488c4331818a49b422f833086470c8c6fe438184ba09d408381ad009a09b41c083ed07a244b41d2912087a3097413a810700220e041e88e07223e19142b1907a87a3097413a810704da01340d6838107da0f4487b83f1874a43ea1f6d13321fe44bc1e8c68d087a19141dec46d26c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc0118109018606b413a82730672034c0d5933901ca143c39a80bb048e0aec83681f511fd034e299804d16b60422035c20705021ed2027c26d035a09d402791bf00d64634299804d0212030c1398901267101ae0359385082e09b413a804f009a000c011810901860d648de91af01ca1cdc38e90a700db0744053805080d74e1420b826d04ea013c026800300460424061919b0062039439b871d009646bc05390a6809f09b402681090006013c0368b990bce008c061827504e601ac074918912024e0407387370e3a27d4069406b84da0134084800300da2e64035804f00e601b4136804d0212000c5cc8023018603dc93b40d38502034a07bd2850e6e0a0438e80d380a2012c0d3802d2d7e3fd204ec1cb0fe501b60268003021206b4136809d00da536c8dd406d813a4e1420b804f009a000c0118109018600440d6826d04ba09d4298927729b64a142e787350e6e4b9c140868906a61f5c38e88352cfe52f40368bb3050a48bc2008ffd01423c2204ec04f009a000c08481ad04da02742988359270a105c01180c324ee05442e7873501421a243eb919102c246a204ed1ad01420542027c003021206b4026826d009e027485294db237646b40538150813b09b40d6804f231604245cc804c809f048c027811f009a000c011810901860684136809d1db2034c9c2835902a2105c8c8809b01ca0cac018807f0e6a016438740d3821201341368b99230502761368c0d009e14c402680030046042406183a5029a060c053809d17324b449c28417259a173c0729285060a041409887370e821c743f1871901f203dc069414d84da013408480c30006013c08f812304ea0e940a685310046004413981511202173c07286810e6a4b9c05d8835279e52f41408641149600fc2a184e882a3008c061938506b2105c07283d10e6e1dec38e93cf00960a0401696bf1e1d053601190a1014e0e848c38359232a49dc01889f68247013400180230212030c008826d06d203a48d590a324ee029c942873705021c74917815900a103a6001810929b60132052d525176501b61c391b280d7536c8c4404f8a62042402680030046013c21b85d2809f00440358575014a0da4298868906d604242f3804d0006008c06181a104da09d49c284172702039c140873525ce20d4a5e922f009e1d3c1978c2d00da59fc8d9404f8046030c07392e7106a179c9c08c2d1ffa00bc0d4804e814b09b4035857503b614c408485e7009a000c01180c3034206b412e8275054a048c9c28359082e174c9c080e70d0a1a0c34487350e6e4b9c3af871101761f5c38e87e3106a4faca5e82bd0c8205443a785370ade053405280e90a7a18ac0698192814b0d64001804d04da02948c8415186560cbc8ca967f232502962ba8569029a0544053809d014a0f6484c950f068614f42434193869a46440b0d67f1766469a0a8c023009505360f08f0e824701ac0918531000604240d6804d04da097413a82731daa460c84b80a7029a05442a2856f1202021c01f888c82a3460c84b80a70b8645fc431838f1fea46049a1925900ca021c5ec803f00fe064c1d29187007a137c1fb801e829b1904480865a824714c4608804c80d701340358531009a000c0118109018609b409185d301ce1a2439a92e70fae20d40a68c2d02a207d482290472cfe0d648218bb32081054676e8edf2cfe0d6476d8bb31dad05361368ed503ea40fa091c4370099034e011847f07c6012a035c5311821000e0848011035a013413682750006398471685e700d6034c6f282bb27d61dec05d87dd0f6220b426e8e39270a59fc20b8e53176654a471e83591cb9034e13681ad0022000c716804d04ba09d4139814d0c6a4e14091841701a639720a6c12703ea36ba091c06b021209d40d68011000639842f3826d1c5a0134b3f81f51ca636bc91593632a51034e035826d035a00440018e2d009a0424061825d04ea09cc0fa8daf004e049c07386350e6a59fc1ac87d71ca62ecc71e406b84da06b400880031c5a09d4730804d1cb204ac346806b03ea36bc1d38e4e80d709b40d680111c5a09d47308109009a03d46f2400382120044026826d04ba09d413980031c5e14c40359385082e034c7148689024607d46eb8ded0aea0a442e18e24824736846cb80270ba5034e008826d0006034c0fa8da107523892069c00304da0044035967f1c4e4e1420b810904ea38bc2f3804d1bae034c7158b812a520a0441687d709722ecc29d8e23245e3722069c00304da0044035967f1c4e4e1420b82751c5e14c4084825d06b2388c5d9815108be1f5c6e48b9b105a151c14094bd0f6a19049a18c59042101ae13a801104da000c7178109009a2e647104003821200440d6804d00d6000c2f385310d16051c06981231b46049c0c68297087a376471b84730545048e3458531270a59fc20b818d1b5a0e946d440d3809a000c08485e70d16051c035801101a6047c09581f502464e14b3f84171b263782091c1231c6d051e015843f0299048e0fa8dd91b260d0420b8e31023b123c27040d380061a2c0848011009a108c06981f51bb203d615d83b881a7000c34585310212179c0358011035a0134136825d04ea09cc9c2967f03ea105c08e86b11b26182c6f0882d106e0ee405d8797279e0b741cc82810626377415c80f52682034c47540f5939e) (ReplayFast.packedGroup 6 0x17602e8003009e05dc36581690db24e14b3f855908de01ac566925b0f7d0176100805c80d7013c02b86dd0d9605a4188830b06be176492d95c880af015c0018c6a80af0a944388057054a52fa02bc0571922013c1528121061e0d7c1348acd126631a202bc05718d209a402b8c6904ce2fa415f8c850242072429d8c9b0c8e1794215814280af04841418555054a1b2c18786d90cc2192c4b3404f80da0484186830f0616013c02b806f03ea082c6268c6900060aec63582830ed228ba02bc04f0476017464a404f809e08ec186831100ae01ac4ac855680d7015c58a804f02d20c44035405780da04841868311061601bc0fa820b000601d402b820929fe328415d8a2114d608c4461407586220c2c038c08711e901b60278121061e0c44638806d00de07d41058c53194a000c1048cc103820a0c50f406d809e08ec5d883a319d901ae24d834e80bb2c5401d40578006313c02b8c50809f013c0fe8b1500ba015c0ff8263174e01c465b405d800608ec0ff8b8680af04841878311061607041418a31051e22ba027c04f03fa2e8a027c23b074631fa026c5470c0d012e68785ad05ea40ea01fca5d0799008675580a121a5002e04f80a71e01001e18d8c5e8007013408480c30006013c005800700420b54a8593ea804301b4035800b009a000c0118109018606b403a8021238210dc93b9285259a1cdc140805d0e3a48bc7759005005e4744050804a804301d4027800b000e1a3403580570006013408480c3035a0d6401f81f51dde42f404f802080eb000c018806b0016013c02680030046042406181ad01be1cd439b80bb0e3a4fac02582bb00ea434c81580a103ea3aaa03ac06b000606b404f80a720c207d478040078016013c0268003004604240618007270a105c03a82e901ce0a0439c92e70f2220d416e846d0626190415c4075800e4e1420b805706b201ac005804f0006013408480c3035a09b4093807503ea0e34777967f24ee02947834075809a013c09581ad0212000c005805700d6001c1ac803fa70a105c01180c324ee4b3439a82bb0fae414c8338bb32cfe4192003c007035a01b403590b5007e08ec02b800b009e0424026826d04ba09cc08f83fd00ea07d402e904f00f24fac1a08777238e1e4432c838509220b649a284d4800f06b4036806b216a00fc02b800b009e01340018109002209b406381f51dd6027c05a90b5019604ec00393430be6226a065c8c111d617cc15b9342807f01b403580570016013c0018109035a0134136827504e6021c03a80c703ea3bac04f803f17b210dc47e40c781ea413a03ac11f07fa07d403f904f00ca090a036c04f001601340848003004610fc29a8c6680d701340848003001614c4027868b0775015e026800300160424a6d804f001601ac34581090bce01340a3806d009e002c03580570212013403a90b327d61ddc40c87910ec61a2c29881f505b241342ba8595045a077a03ac06d00ae013c08482bb03ea4132036c04f001601ac3458531021201340018023270a105c2e7406b80ae002c027804d000604240d681f500d60aeca6d906880d701ac9c284170212002c026800300464b32035c00b02120134035806d27d61dec3d884dc80db042400585e7009e01340a382d5084501ae0d681090016000c036804c80bb013c08481ad057607d48274057835a017402681090006013c005805704ea0e6c035806da9b6476a035c06b024e030c21f894e80d7179c01180c31e223bac21f80c7129e0cec0a381250f521a1c427839e80bb06b413a80570736042400585e7009e000c026868b00ba051ca6d8ee880bb1a2c21b818c80af0134084800b00ae14c49c284170006008c027868b0b9d015e005804d00060424a6d80572cfe013c001804d0212030c0d682751e220e4402e4057a70a105c005804f009a000c0118109018606b4136838d00ae1a342e9852d1e220176010809f21c9015ea6d920a805b176c45e400b809a000c07480d3009e008c08480c3002209d4139806d005a4e141ac841701ca1cd439b875f01761c740058057217e40b4a7082bb0aea077c1208207034a0a043da8fd680af0d6402681090186000c0119385082e039439a875f0e6e1c7400581ad04ea07d4162400b809a000c02780230212004413a800b00ba07d402b804b006247941d48ef080af029c02b400b80460aec2ba81df03c6002c07b8ae480bb418c82a80a70ce500b601180c3034242dc03a81f520a20aec0358735064e037c07291d9023e4a0406591c9065a0e7402e87670eca1c5c3bc802d005e090480382812d7d032e20b811c80d715d415d875f0176032c0ef824100d6401a03ac0231dda2b2c093807480db03a43e3804d0006008c08480c3035a09d49c2841701ca1cdc38e80f9058a01b478983a9240901b60e8806d19563c0a07cc04d0212030c0018023270a105c07287370e3a1c4c39c88190e6a02ec3af804f035a09b412e827503ea03e4295812321aa40b42df82bb0aea091c2ca85e901e659fc86e4123a6fa01b42898515156a418a07cd06b06ae439c15d80a703c6002c02540f7844e012a074c0d3009a000c0118109018606b413a91df270a105c07287370e3a03a49079207009a04240619385082e000c01180e50e6e1c740d6827500da43a2074c35923ce481c018804b014e43a2069c04f009a)) (q (ReplayFast.packedGroup 6 0x330c6438011170a00940a08b6b191905060a084ef09da0e540fa8c9d00ca123c560807f25620f142c08087011e4e745498b49190249f41168aee828314c408f8141182204ba095d26d03fa303204ec1ad1986333c04e83ab19c90276667816b035a330c6438177178a05e4671809d06b6315c61e409d970a338c34484ef09e213b41b4864508fa1f943f387e30fe2204441784c9013a2d641cc811f1876178c64e880f03ea04ac771417989e613c4276835f06b22e1460d8c3c82ef06b466181770762333a0bbcc87035a330c0bb83af19c905de0bb967f191905de27884ed083a35043ec87e308fa19240018cc482d710bc6434169978a333c1d68ce482c33a0c520822714f1057610090d282b3004403480b482a3021c4c28087054e25920a6ce1d1c2a0ea46cf410f821e0b840a54147856e296a0a1c2a508d104e64a6893b12fa023400895cd02720bec63b81f7028e050c2cc8856828f31dc00881f51545050e63b81f7028649549c281f5000648820a1cc7703ee0bec04680112b9a1664b4f89a08273023400895cd01c62674043899f127625f411989a312460b5c45641358dce5252098c2e30f81013e02782f6824b013c0dc4123809e2e52090c04f0591047602786c88213013c2a44107809e13ea07cc04f04d502b6a2783f926d502460e08dcc80eb013c10c856480e3013c1ba406d897e061c69f92a9026101a6001949103ea01f4056806900da03e4a7a84e90c3e021c0018d23023901b603480ad00fa01e40fa820103fa000ca4880872d0201b403a8677025601c203ac011010e000c048827d00d6041c0db96e700ea16c49ce40758b4a27643da8075098e0d4c58e8b69236d041ea1f80708123021c04880890c2604ac47a409184d20a1c22b9385042901b600186330b7234ec0d788f480d302b403e807903fa000ca4880f900d218cc68085b917ee34ec229804504d253d46918133177615e484e406981f202b4008807d03ea08040fe800329221694034806d01e609f4134861f270a257426090d71be6437c04885f703a624d2036c00317d601b2034c003292207f410080ad01f2169408381f500d203843da85471865041e079827d0c3e4e144ae84c1085a42c2034c1fd002202b407c8003292201a403e81f5010e53d430d84e92a5e187c6918bbb02662b0c84e4069800652441ac854529ea01a207cc0ad040207f42cd40ad80fa01e40fa820103fa000ca488851024a04240908107015a01e4001949110a207f410081f500fa04940848121020e12942e48d012aaa021c43d801100de09a4125814f1a3e345c69d8123008a4d0c07c95d10876340c29483e12da6162c3fb836d0f8656041da40ad90a234040088453015a0a6c0a78b3306020d9a095cd1b273904960fa81fd000609240be4121810e21ec428801100de04841258d1f0246574421d8c0328e20f84b6987fb104a04942c990a50272172a092c9470c2e2f5c497963915f9048e0cb80b88243021c43d80ad0242048c83e90a320520aec30b8a3a8247021c2df813921390486852813921c904260018079292221446809555010e07d408484530daa04769ce88f482132144125836f11e9041e10081fd000659d4a02895e81f3153c0da40f792de291a03ac5a505aa1da451d4069809e02d410081f5287e04d4ae8806f2b1e50a40438075105629b42d280691846095a034d2a303da27944f3806917e103d62d681f081d3187c69140e780361caa071c1970cc9037e0018a5a81a71c1c34840cf8b561a42066c5db01a9029e00880a68197019441540c7804e14c421b94ca814f031c06581cf014d032e06580c71ba2070405340cb818e073405340c7818e029c0e981c71fa5031e6e18df50392029e0018dc6814b13e48f6839323fd0226001827e806716aca2c875a805b02947bb80891e7e00b47c1835f006636d47b181cd1efa029c440402d9efa004479f80c71e3607140d685551f0a1704044802d1b69031e0d685551e7e3e142e08089018e36d40e8802d814e00b2063d329011302247bb80a5835a07947c24089814a3e0c0198f6303ba3df40448269215602b604380a9858e2142044c03303ba021c1ac80490b6a19245dd85f9010e0d642da8bbb011102960d68f851efa16fc0438f3f002236d40e88942814321b49ce409f846e35ca045c8fd0b2623ea044d4f5158501ae13c800304fa347c06780cd011602340b3808700de0c7c07580ef03ea038c9c2806b11ea01d684e92d107424292035c175011a059c1b0831f011e02240b7806b14da20ac4288b930b0a127c292806da9ea13a2035c04f010e02340568167063e05d41b0816f19d601ac0478a7509aa280c03a809f0742109c036916e813f021c03691531fce170c0b54075809e02340478167063e021c501817506c205bc67580ad00ea401c8289155142e38ec0e3809e80eb0e848be806da9ea2142035c06b14ea135443580750142109c0838ad100d902864f6900122961a4c04fc2090a4d01d67249163223a0734036c2bb079501ae86681d502f2435202ec22f010602a202bc35503b1013e36c80030d9601ac330805d00ae1b740b4831106161424027818f0baa5722027c06b009e4e1402b817702f61b2c0b48311061655dc0ae85870ee901ae0278003270a01740bb86cb02d21b641af8359159a11c428485590f7d) (q (ReplayFast.packedGroup 6 0x46a48ff868b032a433a0dcc05f00c2018c9a1957d04461dd484e8133000606e484541a1815e0d7c95e8b0928c600ec03f806300be06849a1957d04461dd46f890d31f9e000c84581c703550686a31807f00c2018ca83880f007607f42b596970e064d2c04481a11aee4fc412c89d72ac906862918003133102be014814103fa00a41ac856d093615a45ec81c5015e547c66d8d0f0a5220fc3c282b9034201ec576948683431a940d0867b0265071603792bd2bfe061c383926f038a0756440887f110622644448891044a2a5a0e2c3d9127224844cb897b131e102454b41b994d24fc4af98d7710a106562b583bf18ba23aa0a0c83313260f6444a411381c2152c2d685b4807f5afc9d88a1b0f5a0dbcab3957c805300a40dc835905f2203ca83803e805306e41ac945906be00ec0fa80030072044c0448277067a203c03289d10162518c0a0858106f222e40fd858f0ea603646af81c50ada1dd401481c3017900a61af85a5031e065418b81d50ed200a401041958712065484e41d58b4a0c5c345876921a600a61698028838b213407d80bd092a070e84a90931bd6420c301908c82834a44269940d184e0882089c1130cee05020dcc35917761504043856f0d8e1b54001865c8177433c7a380f3077a4272010c20103fa0082024c75101762e5ca264021838601240109201000645ac1af8e51240e43540e691af0d621a3c4a34021800645ac1af8e51004643540e6967f270a47ec0dc84170041070e001916b038301a401c41b986b253848f241b5800601120d8c253011101160d887090e0e1b1458885ad010e01141ac81b50372005421041b98022521c5c186a910a2514468e41b583622c44022835928b21c2438386c50b5a021c3e594870f7e2e0c731803504620f6403f80fb21150116008804306c612dc0088043162206c4383854706c648bc0f480451342216cab5926a808b00440f48043245e23cc0088043008a06d410b85ad0f96021c5e7951508ce01fa0dac011008606c4362849b036a079c5fa83770f161ef20dac011008616b49c380e1040a05d474a41b1893649ba0d5c9470b26250a055c18b0155063616b898a817b3dac0da8f65037239ac0d88f69035602f40e281c103860de47b7835928b20d7c19e8cdb031a0e947b9849b0b3a296cae48f3c831b0de42b5818d04ca09c20e2c0bd1ede06e473581b11ed2307c1d28f72817b070c1db81b91cd606ac0da8f6503623da41ac8f6706be36cc018833d082e129418089b10092117c2f283430f761f6c1f783f3090a02f494885811171070e0dc8e6b035606d47b281b11ed20d647b3835f1b6600c419e841700ca539c1c18f73090a336c0e184a50602132c26989b10092203c22f85e50a62021c1f787d90fae1edc416834329ee0f5caf141c3837239ac0d88f6929ce3dcc1d28f6e8383057ca9b880e836306e4735838f036106ae79e81b503563d920dcc06f00a60ea47b941b5874639ac1d081b184023dca0d5c1ab002236ca0d5c1ad0bb63dcc7b58f7103a217141d28f6f0602012432f864514c506a62b68bc2821f064408741a189ca25c48a08325235103ee24d80190bb5035e0048ba4803302c415280110032010c0d0856d03260be406b85ad035e1eb46a6812d01f6092c0048baf2491035e0438019054a15b419b803b05f221640c980110086151c05881bb0bfa506c0d48205007a2bb49ee8115009a10ec06480d704d2069c25d91a923fe1a2c90041a980220a940218547010e00ec99581f51531069e5eb8946834315b415280110032010c0c980f11322151c0758d130f5a06842fe863d0532487c13e8418834303ac3d68267009900662b6808701620a941ac819309361e149fc88590342151c0198aed2ce60b9400c806f00f64e142298d1d1a0257fc12680770192343c2ee86e316ea00d43938617055a4afc16989be803359cc57682f927f208140d380192aaa343c294932b036217741a5870716ea102412f41a781e24e120d0c2a503260be424d8aed053a0a842c882670031064e152846910a1063e3608940831b4a3c0c6856b0c99063680c8368830f132cb714169a84605a20bec5ab03e105860b089eb117505ee2f284da82f343440e98df082ef06bc2dc4149885a10c47a040c5810e00e2004c0090111008606294c88017002c01040958292318404a84bd098e2442052c0a50a09035e1ee823101ad05ae62f80a6805700aca5a416980561d2a097c02b1009045609790d3022a4382097c12f215a0e94858412f8742198a095cf411e8a0e547a74129a68a33da08cd16522ea16fc8b9409d82da4924026402b813a04ac015843509e213b423f87e70f5e0cec29981190402330a000c00115c90276672812b013a3564094412b825604ba0a0cc27117104a6b4c8c8c815b12a436280ac82332f14094809d075e330c0a086a3072e046464e414182520ce40b440ad8d8602b2094c12b19ca04bc0a0816b178a333c094809d09e613bc0bb817905e227ea0bccbc5199e04a404e84ef09e216cc1788a0882ef04a427984ef09e213b44fe8a0f14160d2466d938482d70c0404e4141813a0c04580412b84fa0276643809d025610cc672412b97c2027604e8177178a06b46618c87028233940b58c8d1a821f5c4169385089a04ac097416b813a0504b3f8ce4828302740bb8bc5035a) (ReplayFast.packedGroup 6 0x81c105826303e62ccc02d81cd1b72393c6d48e51018e380a02dd033017a38548b49157207a3b248768023065600c4061805a841700bc044820503d255ac31281cd041507fe35d83bf2685067e03380418082000c017801101223b8c0088368808300bc00880030122067c3da85fd17be01049a183190936021c68789a70929010600187b52762010400887610c6609a400c80b5245a2a9a048c8df039a02420cfc003002200bc0ff81fd03e609ec13182ed016a2a9c423840b15da013414e802f0816000c008922d06b221448ab903d1c2a3fac354886280b7016ca168cf480cf000c017819f00ce38cc10a8217229608640e692f51dc9085610a819f043a0d747198217005e0a940e68ee3008614ba10ec40b239e00bc0d68239128607440088e32843300448a581fd230600bc18a81f507a638cc0e68936842f004405a8069042b000c8a540518cbe029c10d840f1289004e0a6801300a24e12009c2112cfe004c9a580bc8027008c0098ecb1d8a17ec22f803107aa0f8c59c8342842308441d483a722e9084676883a51d99004e1d4915b002645ba028d1571d9201448b2934b088202f40099162841b02f420f843722e1082e7278e251ca236e46d493331c91082623b889681570f9c05542038006010c022804c83ef1dd4017409d95da02720f8c6330f6907b64be896d05a2248a0a4c4bd03161192089c1ad0225035621681492161029606a80a483d7247c4f1891680673b8c01940b78d5e02da0f2d47f03c7197c4a241e1899611141c141df8c5a053a0e2d46b143103960c1807301c9052e46489db234a0e2c8c5402983be02c40ef814b0052129462d414b928e12ec4a089470962077c078893f05f20fa2088c19102222c140e2814a83bf245c0ef84c7128d077e0f081df1281078637e84a50a05077e25e891683b301dc9a141d5814e1efa0e2c07d0071070e1b1801906d101260618283009106e62bf86bc8363000c5e1405d87ce01720d7c6ed13fd01ae0358038825b000c096419585f615820bcc5ad042105769a282950f9d05662c984c1026b1fbc9d04127a8ce0a94428811da6220b9c31d86371ad10406374961881fb004404793a501fa04040ca41138c3a0bec2bb8172821b309c5dd40e58b2604d2010c67f004102be2b48528813716b42d485ab0dbe56fa03bc2fb094d01c617c808880c705bc0b3811c80a7275c08640518faa45a2017c02f21aa014486882752116192c04d80531276187c4a2405380a200bc86a8275211600440bc405180a23d1c031908b005e4354029835f1be2008c13d8269213a41dc061807706b242ec04d80e50e6a1cdc3eb871d1766200c86681591f9e17bc2238547268614a401d8c5d00e24944288409b97c2014a03bc02f21aa014c134907700c60d7c6f8908b008a126c576804d1f9e0a74b334063805e09d486a4053a15a018c029855280c701447a3806320ee030c10084b30a66434a031c02f04d24352017c02f013642b2017c0511e8e00446f88023005e3f3c00185ff00c64274131907729b64a14868828103e6044a031c0511e8e00446f88003211619242ff8077219e018c0e290d280c7000c028967f00c60064029409b80a23d1c001908b0c9210dc29a8b9906e649ec83b8263213a1a2c093815d1d4500be05780511e8e000c8458649086e008c01781c7124e41dc131909d01361e1c41a82af08da0b5c22d409b80a23d1c011955080a300446f881b921a206bc139908b02f209f486a81ad21a609e4133909d20ee1a2c2f3849d106a1c8c028809b007206c20dcc27d035e09e400c81b1a70a09f486a81ad21a6427434581af089a30bc45083c7125d06be0d690d304fa435429880111be242b459292990f5e2024139908b0c9252f41339076825b06bc09641a182de30e410181b081ff182407f8753032b345c98241398272267c116897c827304e45544109a68601149d840bba136425c1ca90a4815b132c05640af802237c203bc437064e1a342e340639e8e422c8688df121aa0b34866403f922a022c2c984248053101453084c114a50086083810906cd00669c280158006005403c80870052524401094f5003216e403b8159158623d4845401980320054a48802129ea57440748c650ad601e41af958f010e00a41ac806f067208040fe81f500d213d4070821d2baa345c68a80bd0112036422b81c3094a2e84ae3836d1406300c23a4021802a524403c835f2b1e021c1ac884d0b6a4d0c3188b232baa214468b8d15017a08040fe808901b223d40e1401980fa00569c28003002a126cb3981fd17b215a42b680af06b201bc59f8045007207d4044801900ca018403d81eb1ade15f412681d510a244fc845840914750066022849b15da01fca4395ff0032125484540158042068405781fd06be0d64058807f2a0e2e7401d967500c6017c01f813b029e59fc00a821b08d61dd405d87be804300840fa801583fa00e4044800313a20c841e9831f18ea005400d86c524364ec40b290492cf100860d080af06be0d640ca807b00424d0c42688072bc61efc01a8233017737c47e78003038e422a010c195015e03c401d841703ea19040fe802106be01ec00185b503721dd46f890d3213a3d1c05d81c58c0659fc86641b9843a05dc07041958076068405781fd101e01fc03081b90ad615f427289712402)))) (q (q (ReplayFast.packedGroup 6 0xf201cc009007106560048194827b002409e41bf801214820dec0090a5d06e60048a90836b00241bf41b18012160a04ec0090139067e0048858833b00245c1419b801221920cbc0091071063e004880e830300245ce41798012541a0bbc009265901fe004807e82e700240cd416b801222320afc0091129054600488c2824f0024443411980122332086c0091139041e00488d481ff002446240fd8012233a07cc009118d03de004888a81df002444c40e98012220206cc009119502e60048882816b002446940a58012224a050c009111d025e0048884811f002444b408d801221fa043c00911a101f6004888880f30024472407780122242035c009014901a626981108013000c00440678076074c0254009a922002407b8011016a03f4034808f012e0024043806b13421f4caf1859300ce0d6403b801880cf002404395e30c5a01f4008922900ce1efa035c08f0c5a01f4008808700d60da403c8943245229b203cc1f502d501ae034808f012e01f403583e101b101ae04380970fa2002431687a70be21394386808d020e01f40358d75043e29b459095c703f23084a2c406b820e18b42f880790012021c824863f01f221b40354097812e165c05093850c3e0062050c7d10c5a00243d385f109d2093c30f80e9063a07ec0778d16812f2fac31680090022021c3e881c509d248cc08c8942811f00440478127014202e407f810d012e0f0c77192830f9605da050c0090141049e00480f6817317f4aaa81650cc9028603e8087031e0f840a8894280ef1864086406980d218b403b808f801201f4043865480d302c4316807705f617240508621185e077c26880b900fa0f8431680090022021c05a942900f2070c03480f7011e07ec3968ab11a3a0d1c94896bb037e21340538a3481ef15e403e40d9801201f404395e301fa2b0a05cc2fb014218840ef862d00ee00240088087016a01e402395e2814318b403b8009010e53ac316807d07c24e1400480872bf207d463b806bab8e29b2034c07d16420d6490a4009802202d4034862d29ea02840cb801102be50749c786c52b1e50a405c84451a8e347c035833308de036400440698c5a0044093835902be165c03480792cfe0c049c2844503c21ee40cf80a701ed049e00880b50022057c18081c2815f265449c409d84122232026d4810941012e093858d000602bc0b98e0f02f22bb42b4856d00962abc0438e0f1bda02bc0b98dfb1b920e2414e8283128a22bc02282a91461012e5578aed010e012c026809d03ea04b44e68c4882f305cc0c080af1c1e250c1c493430eb205e40638089038202d44e6820511ce04b415388d6818f05e42a380c6815f000c0c08ded081602ba0c0cded1c4a170c093417983e201320b9c173007638940d68e2d0b7e000c1348e0f1c5e191c0bc81b1081626ea0bcce25074238820b9c1ad02e6388471683a11c4905ce7168e25027e0ea46d041718602006209fc2690031049e0d68e2c81ef021c4a1807d0b7e05c2050c01103fa02d201dc40b014200ec008800321460f6c057c5a7128502868d580a1002238ac31691bb074a46d4b3f8301236646f429880af005a000c6028af0815f02848d5862d23760e949a591b4814318b48c491ab074246ea020cc0503c500ce0088041024e03dc02d8339015e102c043803303ea000c05080890086151c09f85ad06124924539817902de05d459440418082102a093c0f700b60ce42058033000600440d68aed00f6021c07d80430f4e151c01e8d1d037903de20581b5005e02bc06280870b0503160018aae8143031405040af881607f401940a1881600ce00181b50022021c59f80a103e600bc019833900b6160a019c1ad008606e454c803304a202ba050c1b5010e2cfc050833900b6160c01740a18ad206d400880430f6a17f468780a101c706b410240a1835a07cc131809c80830044001827b155e01140d68aed005e021c2c1804104d2080a000c4370c9211b441a92e70e460002048c6690339023624984e480fb004403e8597000601a470a407d80fa0044046836a80fb0234048859703fa000c0ee81f5002250a403c807d0c5a021c03485f10f4e44fc28c82cb1476013c2bb8a4a8123165c0fe800303ba07d401780e3011a01e4008862d010e073404891690be207642c980a101ed038e046859700fa004431680871286000c01781d1012207340fe81f526862c843d381dd03b253d430d952f13cd02362cb812701c60044a1492a50672016c0e78029011a161c0c08087128601f40378917035624dc4a082eb07fe24d437787f6824f073c19c805b010e250c2cb807d00de18b448b8931035600a42d19467283a23d449b95d112821bd418196452c72155449a8173024d073e2cb862d000601a48b4419f9c3a45e43ae81e4804b009419d406780ce000c849406780ce43940e98df680cf073c0e68e5c80b7016c0cf806683ff5a5cb719342833f000c017819f06be024413e827904ce006405a81ff0f6a01345ef8aa709362bb20ffc19f06be006405a8091008a06b40ec81ff11d6082c0e691691d1a44fa105ce4f203638920cfc01103a1016e033819f0022000c017805b03a307440e681cf1c99074670a81d122cd016e0018011005e02442a3805b04d201149a180c78c9e184c03a816d06a1016e0d680190006004401780910a8e) (q (ReplayFast.packedGroup 6 0x86009844b09a61364091870d19f234040088021024a15bc0ea4033802605bc0b38aff00c6292a018c36f06a2042c0ba80d6802f07d40fe82010072005c0188033016201ec9c282690036033c13a934500aa2f2431192a30bd6011422981b7007a064c24c40338062005c0fa81fd040201fc0c78033006e00c400b801b0f1a1f2a01bc013270a09a466f803725c213a408c806a806f004c0dc4033831e4e140fe8201029500c601b8033007e00c401c833d01aa137c24780b6807f00dc0188201007e000201bc0330162063a019d385006d00c60198a8b006100ce00b81fd006203e4134804925c207d41008033083603449c2818f017500ce00b81fd006203e402492e1040207d41808032806301240fe801703ea080403a80b1006101d61348f1d00060a4c4c885112105012601c8049270a0352027c01310f5012600b80110092004c1808039000614e40fe92e1040209a40548013009e0c0429c80c70e0615ac745864f0242004c18080010356028c0954049802e0c043e34033831e00cc273403f802600fc0174017a70a002c01c93d50026005c0588201001600044cf808b00870f940174017a70a08040fe81f50016005c018804301e6268a021c20103fa07d40058017006213a40c784e725c200ce51f80ba80634e140c78181022e07b405d4017a70a00e49ea800b8026006c0fa81fd00060f4c0cb4001800200446fb40018002002c01c934b1d5600bc1d390e08003000c0088df70016000485e8359270a004c017909321ca192c00b808f07ca26ea00bc013005e197c4d492ed18e6111c870969709fe02541f289b4800300446fb800b002600cc872833f002237dc849802f0002071c7ea85472686140400b8031131a2b0c22f81ff2cfe436a018d4590eae15ea00bc013005e0edc0a04001802600cc87280111bee00c419f8f4f15ca1c6c3888001298a49cc29b8fd52686140449e4001802237dc0188f4f15ca1c843f3871b00664394849845d08be436c00b90e9086e1924000848308b612fcb3f90e0802f004c84980111bee3d3c2f78447102a104400b907f00923f542a393b1268601d404940339e9e00446fb9093004611440e994e1299e362c38d90e90e22101cb4c90da8017002c01c85528017004c7a790b5086a00bc2a984eb022a07d4032818f03fa14640588137214a0b2c005851102be518c00ac3e10149002e009802f001613ac1f283e3031e267ca3189b48027000c0098111035a005407a801b04bd005600a8033002604440d68ef316e6067c1ec80ae80270054001801108162cfc021856d0192004a021c0430e0e026a009c111035a004a04dcef90d21010e07f80110086026c069925501c603fc09d80110086026c05e856d01c209e413d826324d60c744d040bd859e177c2a680cd27b62d9434c870110a2067c07d8e9503d605d40818073249202f209dc0ff022206b4afc40ff822206b40089385030e03fc009840a81ff2cfc07f80c881c7495407181118022000c4d640c9819200ca05ec035033a1f4c6c48726800b38540888e11035a38741d2838f029a386470983012cfe063c0cd8e1f1c2e047c0a280bd041a012c936883525ce001208cd3450035044608881ad1c3904461d08e14821326cc158810901ea0c62084c2b102120044088836506922b0c0e8802e82230ce40e2805a821326cc9a189b30a8e040c17e85010eb2055415a40f981f21874b2081ad029d019e033921681230b5404840ff800606a207cc1ad02750026019800881db133c0884095894a0252075c43f1b1d03360d680cc81b310fc1b940c5958600ba015c5931309006e00180c501b208ac00d8227045e250c5578015005628f206cc01b01b203ac55781bc81d706c406cc0c5044a01f4062822900362abc0af40c58172036400d80c5081224c206cc931017208d44a9402b87b200ca00dc01b12620bb4015801b045624da015c0e900370bb4204801b05f60b8c17c87a1059e033c08680ff020e054405a82ad108a061433481050f461e743fe87450f32207c048894d005603640b084bf27ca4db41d4869481b306b42a880ad01f20a2408c402b81fe21143cd80cf016a1bc40d680d90c4e00ac2cf8479134e03f200dc2250035033e1df8b41032d024e68d835101c218cc0b6405584363434022c1750341006e1d9807c802757e41ac8012802b102c0018015003606b447085ab03f600cc067817d2dc606b4470835925e20114049805500fe07f45d74015835a238401980eb06be0d64978817d02ce59fc2858cd3008a2684009844b002903ae0d688e10b5607ec067c0110212010a02ac1ad0421011621d83e3033d006e0678707003606b447088ef1341006e00d85ab03f6345200dc0cf0e121c1c00d817301d6011437d86c3035a00cc0498bcf19fa0dec0e08971180e3b741d491b68037033c38381ad11c216ac076801b00aa22e2076c5ab03f6403a075c5ab03f65ba400f80eb00fd011613785ab03f606b40088045019e1c2438386c511c200cc2ed8359021223bc9788bff02ea024c12d885101da06740c792ee808b06b42d581fb008618bc02285da838b5a8c5614009801207da028c00900a1070600486a080c70024031403f801200fa04ac009012905860048160819b0024066414180120502045c0090115015e004805681930024064403d8012) (ReplayFast.packedGroup 6 0x8c1f280788093001c067807a807f06b400780008047005c0d6802d00462622013c9bf002e26da00ac02701de01c4046806d037e012401f80a507fe1fec41283e1035a0054074805b0672018c03e8147011e001c0d78a9900ca02e2031c02701de00fc03680a507c20c4c0898062804f00fc03680a507c201c404681bf035a012400a80770d02164c05184ab09ca0bfc1678d83024e4f7c040802680db005c07792bd0145018e03e8049007e03a40cf828c8093005403b8071011a12b425a80a5002e03ba013c01500ee199c038803f0de60234589848b0fea0fac09780270eb2023a013c6290c4e025c93280a0802b009c95e806d002a00fa013c06301de01c40468027009201f46b9879b2556022409384031aea076c043408980c603bc038808d004e012403e8d730f3a207c16b860d007d01b601f806301de009c05c8071011a01b4052809100fa0b5c0444091807e5684176808f135e03a40d7815b012d02262c9930680db009c03180ef00da00fc038808d036a01fc09382df0cfa046c16581db1a7e1fd49558d75010f025c01f80b90b4603a400d81a5041d01fe69f87f7103e1d0c3fa8789097e19a416a82c1066a4bac11f80dd0bfe0bb4044406d80e2023403e80490319018e01380b900e2023401f8017014a06fc1f084bd07fe1fec4128063028e023c0d780e880c700fc00b80a507c2021c0b5802700e2023403e804900c6024c43a406388f6023a013c02701de2b1c093806301be01f2031c071011a005c0df80a5097a00fc1ff88010f4a0c4c02a8b02804f00fc2c98063004e0294038808d00da02b42d9816b01ee1684563812705aa185403f884b011e2094244855b01d101b60318027014a01b42658091158e049a048c09d00ff01c404682d502d600fcad0807d00ae033c0ac406d807e164c038808d098e01fc031c071011a00fc0318593098e16dc04c803f0dce01c40469345277a076c3c18126804f00fc1f08071011a01b40c6802700f901b602a802780e2023469f87f7103e1d0c3fa8789097e06d410393df024e01b417f82c3066a0b0467a87670122009c061873c812301c40468091077e023a040c5a3017101c603880b101dd01c605480a501465ac4047807108f605aa038c0a30286028c07880af2d62023c05480a500e217fc04082ef012d02be333866900ee049c269810e810318a418384bb007e164c1f086f3003a05fc0a9884910861e0409794850b42168c0d180f70f9e02e2038c0f101465ac40c8803f0b2602a405283e10de60be403880e9033a02cc0849577012e020412c800728ed02060c8803f27be13dc05c808116a102a600b80ef2b2e028e0d6803f00470154011409b80e6052204ac6f50b461fb442a81d30ed50016008800481270b3c07c408b800e081200bc1ad2dda135c00b808b270a024a045c2fb0dfa1aac33783c92a2a17b200bd6ed0792005c0458093800e2a62045d6ed09ae4e12043c1ad09a235b203fc1ad23fd01ee0d6800b0aa5010e058802b008603ba011c5930001005e00b802280cb5454094401780f61334a8a939b0d4e1a8c032801680f7133435386a310f1004e009894280eb004c0d5406b802604e2031c01302810186009828a80bf004c56440598026292a02ac013032d0146009884c809b004c3cf404b8026578a024c01311e9011600995688083004c9a1403f8026057a01ec01312e900ee00989528073004c4c9403780262bd2019c01312c900c6009892a805f004c043402d80262612015c0131379008e0589636802f01fc102400b801606b4000400b802e00ac180800a802f002c01783a902e259fc752934b1cce00446cd802306b20c0474f817b1d59002e003800b002d00ae0018018804b439c345803a803300bc00c81ad000216fc32f8e9d0043004c4dd40198026001c7548e9d0cbe26ec0d6800102ee164c49680b1004900360d68001001a005e75383a5005d0036000800b875200ba003c20103fa005c0038c2f09ae004c00381fd0402005c31083df03ea02c46178181022e01fc02f81790042134400580f90006296c006851f209206ec028400d8072022402f825900323b8c45b800c8033004c00180391d9e105422c801900a10086003801703ea29cc692960e801f004c0158988801b004c062400783ea07f401c8021001a006c008808900aa0c2400381c2801b004c018820100020084006800f0022000c09f802d1bf2425487381d3035500b634580259d3a197c4df400f8402000401c8025001e3d02012c02104020004012800f216d0096018820100020084006868b0006009400b80cb00fe047c20b90850c921b82012c2010002003e1d0802e801b0804000801703ea07f48538033007604fc84b800d07564282006d01f007200b420b8011094a425c637806f009614c401280eb01b21ea4007800d017e03043af8ce906fa020c0c18168806715540fe80110006019c0204031804207f401c80888043008400b861904d209d420b81f503fa080401c807f0302063c0bc805900be018466f836f003600c49708011063e0c840b286c50d860a7c02681b712e213948628f4b20f637cc7e8832d0d7d00c630f8001026600dc8414021802e186430f826904ea07d40fe8201007201ec2348c970062006c0008033004200dc841908f15b21a3c4bc4037802621ec2c981a7137d))) (q (ReplayFast.packedGroup 5 0x81c002401b840e006a015c131005d00a6096802e80470f4c0174021983a00ba00ed345005d00560d9802e801b07a4017400983ce00ba002c003001e005401780090b46006c01f801307ce020c006883b2c5e00140e5879b2556084a006c08307ce168c04a81c7039202aa004c009077e0072004c00909fa012c00a83e3001e002400d802f09fa004c00a8083001a00c4011804c801b005437b809a801300541f18009001a00840148039003600bc01f8013028e174401580331f861dbc3fe8100805300340108015003600bc0d6801305fa581c0b28033291e003c35a9009054e00041d88302801b0034320801d803600bc27e80130006012c3b88319006e1844019400d801a0f9c00a400d803600fc01785a30026156c0d7964510521cc40068014802f029c009c013002a005c4a0803f07ce00d401d801d122e4f7c49a807f01be251a00ec041128a00d401d8013002a005c4a083e7007e06b49ef846905e602c449a89470cd201d401483ff000200743fa86010fd601ac158806902ba24fc8d0893880830efc01ac03500820b3c07c8055035a010a01ac04100aa003c0098015002e25041f3802906060a940168851122e0b5c1688035128d010602a800f0026005400b894107ce00a49cb401780824b840d68055002e010e03a80008083005c1678041001e015400a8189128e004c03a802907ca04d2020c017128e005400982f305be245c0728934807700ec01789410082004c00a84610162245a020c01b002600ec4a0803f005e168c5f889468077005438595a1002e00bc00d801300ea251c4a285a307ca173499086e71046245c40f82f301da141c49f84af03ad00be00a801b007607bc000859312ae037c017403f83160052017c03b005e0f94004402f801e24c400d802f035a00042c98107002e02c407e810d07c23aec15282ad032a02d2006c05d00de129400d800c807b00fc01e80610036002a01fc1f3007a001c001835f0082014401f800b0036039c60e8cd110a100fe3548014807b033c0054037802600841558032806b047449a402d835a013c007819f046e00042c98042804702c4015861f07c63a446c382a5054e0b4c632803305ca00f2007c00f019e00fc089800f801e008cb19400f805a008c49b89870ab6003c4c1801500aa25ec01a8be6801f008c4c18023130e011401689370ab604f401b8015006a0ffc50293e1001e252a01ac4bd0976247c0588988801f015400a8023130e011401689370ab604f401b800f000e00d4b03834912b60ae45fd80b106da247c25e809b00e64bec0ab8ecd0d721234af54035804600d201bc02300b6017c01b405b80be) (q (ReplayFast.packedGroup 3 0xd9a000c00317d600141768a5b0042008c18f8009001a058c0b28011005248bc00082690c3214a400a801f01b609841b3400180060014176802300120c84362804700262fac0cc8001000f012c11a819c8003000c008800505da004c0338021004600a452d8beb035a000401782550d1600940e98df8800b01240188007002e068c009800f005a07ac00d8005009e067c15680270b46020c607809e800f01540188017035a0a940038851009e00a401587e901160074009800f03d6067c02b82cf05f6098c15689950c2e1bd49d1810524d6014c4df85a1010a1e6c4d5836d078100c602a8003005f06b40038670800b) (ReplayFast.packedGroup 2 0x220004024803d00b1000600283bf000209f400980a70006001c00d8018800f004c002800303320bb4011831f064200a40b286c5003248bc23880068003004400282ed002e06b4045800126be0d9c9bd8b2d005100069c28011002e000400d8b2d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36714 : (runProg 6 (evenMask 217) (s36714,get4 s36714 0) p36714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7355 u104 104),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5171,(R Z7829 u104 104),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2116,Z6140,Z2116,Z2116⟩,⟨Z2977,Z6810,Z2977,Z2977⟩⟩,⟨⟨Z300,(R (R (R Z4734 u12 12) u76 76) u84 84),(R Z7500 u88 88),Z300⟩,⟨Z1341,Z5484,Z1341,Z1341⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z6375 u88 88) u104 104),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3177,Z6920,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4891,Z7587,(R u79 Z556 79)⟩,⟨Z1553,Z5818,Z1553,Z1553⟩,⟨Z2478,Z6534,Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R Z7020 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z758,(R (R Z5007 u12 12) u76 76),Z7689,Z758⟩,⟨(R Z1918 u102 102),Z5996,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z6692,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7124,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7401 u88 88),(R u1 Z36 1)⟩,⟨(R Z1180 u88 88),(R Z5210 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,(R Z6238 u88 88),Z2141,Z2141⟩,⟨(R u90 Z3010 90),Z6829,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z366,Z4757,(R Z7518 u88 88),Z366⟩,⟨Z1392,Z5507,Z1392,Z1392⟩,⟨Z2345,Z6402,Z2345,Z2345⟩,⟨Z3217,(R Z6951 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z676,(R (R Z4913 u12 12) u76 76),(R Z7615 u104 104),Z676⟩,⟨(R Z1654 u88 88),Z5836,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),Z6563,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,Z7065,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5040 u12 12) u76 76),Z7708,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1936 38),Z6042,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2814 63),Z6720,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,Z7150,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7435,(R u65 Z128 65)⟩,⟨(R Z1256 u26 26),(R Z5264 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2167,Z6280,Z2167,Z2167⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),(R Z4783 u84 84),(R (R Z7539 u88 88) u104 104),(R u1 Z411 1)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨(R u38 Z2365 38),Z6450,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3247 63),Z6971,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,(R (R (R Z4933 u12 12) u76 76) u84 84),Z7639,Z715⟩,⟨(R Z1786 u36 36),Z5859,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z6599,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7085 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z975,(R Z5058 u84 84),Z7739,Z975⟩,⟨Z2003,Z6071,Z2003,Z2003⟩,⟨Z2872,Z6747,Z2872,Z2872⟩,⟨Z3671,Z7297,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4072 u12 12) u76 76),(R Z7472 u104 104),(R u65 Z225 65)⟩,⟨(R u90 Z1318 90),(R Z5309 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2193 44),Z6336,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3122 u108 108),Z6883,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z481 u12 12),Z4852,(R Z7562 u88 88),(R Z481 u12 12)⟩,⟨Z1529,Z5731,Z1529,Z1529⟩,⟨(R Z2396 u102 102),Z6492,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3263 127),Z6990,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4986 u12 12) u76 76),Z7665,(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5911,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R Z2671 u36 36),(R Z6639 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3519,Z7106,Z3519,Z3519⟩⟩,⟨⟨(R Z1046 u22 22),Z5127,Z7773,(R Z1046 u22 22)⟩,⟨(R u38 Z2044 38),Z6106,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6789,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3725,Z7330,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z7363 u104 104),(R u1 Z7 1)⟩,⟨Z1130,Z5178,Z7839,Z1130⟩,⟨Z2125,Z6148,Z2125,Z2125⟩,⟨(R Z2989 u26 26),Z6815,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4740 u12 12) u76 76),(R Z7504 u88 88),(R u79 Z328 79)⟩,⟨Z1364,Z5491,Z1364,Z1364⟩,⟨Z2317,(R Z6380 u88 88),Z2317,Z2317⟩,⟨Z3194,(R Z6925 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4895,Z7595,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5823,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),Z6539,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3299 127),Z7026,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5011 u12 12) u76 76),Z7694,(R u15 Z766 15)⟩,⟨Z1923,Z6007,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6699,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,Z7129,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R Z7408 u88 88),(R u1 Z42 1)⟩,⟨Z1189,(R Z5219 u84 84),Z1189,Z1189⟩,⟨Z2145,Z6246,Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6835,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z377,Z4766,(R Z7522 u88 88),Z377⟩,⟨Z1401,Z5605,Z1401,Z1401⟩,⟨(R u38 Z2350 38),Z6411,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3224,(R Z6956 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z689,(R (R Z4917 u12 12) u76 76),Z7621,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5840,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6568,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩,⟨⟨Z926,(R (R Z5044 u12 12) u76 76),(R Z7714 u104 104),Z926⟩,⟨(R u38 Z1940 38),Z6051,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2837 127),(R Z6724 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R Z7155 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7445,Z141⟩,⟨(R u90 Z1262 90),(R Z5285 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2171,Z6290,Z2171,Z2171⟩,⟨(R u44 Z3087 44),(R Z6863 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4806,(R Z7544 u88 88),(R u65 Z434 65)⟩,⟨Z1496,Z5695,Z1496,Z1496⟩,⟨Z2371,Z6460,Z2371,Z2371⟩,⟨(R u127 Z3251 127),(R Z6975 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z719,(R (R Z4953 u12 12) u76 76),Z7644,Z719⟩,⟨(R u100 Z1796 100),Z5863,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7089 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z979,(R Z5069 u84 84),Z7747,Z979⟩,⟨Z2022,Z6078,Z2022,Z2022⟩,⟨Z2881,Z6768,Z2881,Z2881⟩,⟨Z3682,(R Z7310 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4096 u12 12) u76 76),Z7486,(R u65 Z238 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5431,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2235,(R Z6350 u88 88),Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z6888,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4857,(R Z7566 u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨(R u86 Z1534 86),Z5739,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2400 u102 102),Z6500,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3267 63),Z6998,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4990 u12 12) u76 76),(R Z7671 u104 104),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5954,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),(R Z6647 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3525,Z7110,Z3525,Z3525⟩⟩,⟨⟨(R u86 Z1053 86),Z5136,(R Z7799 u104 104),(R u86 Z1053 86)⟩,⟨(R Z2055 u36 36),(R Z6114 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),(R Z6793 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3732,Z7335,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R Z7381 u104 104),(R u1 Z15 1)⟩,⟨Z1153,Z5184,Z1153,Z1153⟩,⟨Z2133,Z6160,Z2133,Z2133⟩,⟨Z2994,Z6819,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4746 u12 12) u76 76),(R Z7509 u88 88),(R u79 Z340 79)⟩,⟨Z1370,Z5498,Z1370,Z1370⟩,⟨Z2327,(R Z6390 u88 88),Z2327,Z2327⟩,⟨Z3198,Z6936,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4900,Z7599,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5827,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2513 49),(R Z6544 u104 104),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5032 u12 12) u76 76),(R Z7698 u104 104),(R u79 Z787 79)⟩,⟨(R u38 Z1928 38),Z6023,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2756 38),Z6710,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3601,Z7134,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,Z7413,(R u1 Z92 1)⟩,⟨Z1199,(R Z5236 u84 84),Z1199,Z1199⟩,⟨(R u44 Z2149 44),Z6255,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),Z6840,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4772 u84 84),(R Z7527 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1421 90),Z5643,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u38 Z2356 38),(R Z6424 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3228,Z6961,Z3228,Z3228⟩⟩,⟨⟨Z695,(R (R (R Z4922 u12 12) u76 76) u84 84),Z7629,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5849,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6576 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z7075 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z961,(R (R Z5049 u12 12) u76 76),Z7719,Z961⟩,⟨(R u38 Z1944 38),Z6058,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2847 127),Z6730,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z7161,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3880,Z7452,(R (R Z166 u12 12) u36 36)⟩,⟨(R u90 Z1268 90),(R Z5291 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2182,Z6302,Z2182,Z2182⟩,⟨Z3106,(R Z6868 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),Z4810,(R (R Z7549 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1503,Z5703,Z1503,Z1503⟩,⟨Z2380,(R Z6468 u104 104),Z2380,Z2380⟩,⟨(R u127 Z3255 127),Z6980,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z723,(R (R Z4962 u12 12) u76 76),Z7649,Z723⟩,⟨(R u100 Z1800 100),Z5868,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z6620,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7094 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z989,Z5090,(R Z7752 u104 104),Z989⟩,⟨(R Z2028 u104 104),Z6088,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2885,Z6776,Z2885,Z2885⟩,⟨Z3689,(R Z7316 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4112 u12 12) u76 76),(R Z7490 u88 88),Z249⟩,⟨(R u90 Z1327 90),Z5453,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2240 u108 108),(R Z6358 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z6893,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4879,Z7577,(R u90 Z504 90)⟩,⟨(R u90 Z1539 90),Z5745,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6510,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7008,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4997 u12 12) u76 76),Z7677,(R u79 Z749 79)⟩,⟨(R u38 Z1874 38),(R Z5974 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2700,Z6659,Z2700,Z2700⟩,⟨Z3546,Z7115,Z3546,Z3546⟩⟩,⟨⟨(R Z1075 u81 81),Z5144,Z7812,(R Z1075 u81 81)⟩,⟨Z2105,Z6126,Z2105,Z2105⟩,⟨(R u113 Z2947 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3745,Z7341,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,Z7396,(R u65 Z27 65)⟩,⟨Z1168,Z5189,Z1168,Z1168⟩,⟨(R u44 Z2137 44),Z6166,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3001 90),Z6825,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4750 u12 12) u76 76),(R Z7513 u88 88),(R u79 Z346 79)⟩,⟨Z1387,Z5503,Z1387,Z1387⟩,⟨Z2339,(R Z6396 u88 88),Z2339,Z2339⟩,⟨Z3209,(R Z6947 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4906 u12 12) u76 76),Z7610,(R u79 Z659 79)⟩,⟨Z1629,Z5832,Z1629,Z1629⟩,⟨(R u49 Z2522 49),Z6556,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,Z7056,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5036 u12 12) u76 76),Z7703,(R u79 Z794 79)⟩,⟨(R u38 Z1932 38),Z6031,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u86 Z2788 86),Z6716,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3613,(R Z7145 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7423,(R u65 Z117 65)⟩,⟨(R Z1203 u22 22),(R Z5256 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2153,(R Z6266 u104 104),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6846,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4779 u84 84),(R Z7531 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5656,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2360,Z6443,Z2360,Z2360⟩,⟨(R u63 Z3238 63),Z6967,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,(R (R (R Z4929 u12 12) u76 76) u84 84),Z7633,Z708⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3415,Z7081,Z3415,Z3415⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5053 u12 12) u76 76),Z7729,(R (R Z965 u81 81) u84 84)⟩,⟨Z1978,Z6064,Z1978,Z1978⟩,⟨Z2855,(R Z6741 u104 104),Z2855,Z2855⟩,⟨Z3645,Z7169,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z4024,Z7466,Z194⟩,⟨(R Z1287 u81 81),(R Z5299 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2186 u108 108),Z6312,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3118 u108 108),Z6879,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4838,(R Z7554 u88 88),(R u65 Z452 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5725,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2387,Z6486,Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R Z6985 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4979 u12 12) u76 76),Z7656,(R u15 Z734 15)⟩,⟨(R u100 Z1847 100),Z5872,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2658,Z6627,Z2658,Z2658⟩,⟨Z3510,(R Z7100 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R Z996 u18 18),Z5099,Z7765,(R Z996 u18 18)⟩,⟨(R u38 Z2034 38),Z6096,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2907 u88 88),Z6783,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3699,Z7321,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4680,(R Z7495 u88 88),(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5460,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2248 44),(R Z6364 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z6899,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4883,Z7582,(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5750,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6526,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7014,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5001 u12 12) u76 76),Z7685,(R u79 Z753 79)⟩,⟨Z1911,Z5984,Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,Z7119,Z3559,Z3559⟩⟩,⟨⟨(R u86 Z1110 86),Z5165,(R Z7821 u104 104),(R u86 Z1110 86)⟩,⟨Z2110,Z6132,Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R Z6805 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3760,(R Z7346 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,Z7359,(R u1 Z4 1)⟩,⟨(R u86 Z1122 86),Z5174,(R Z7830 u104 104),(R u86 Z1122 86)⟩,⟨Z2119,(R Z6143 u104 104),Z2119,Z2119⟩,⟨Z2986,(R Z6811 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4736 u12 12) u76 76),(R Z7501 u88 88),(R u15 Z308 15)⟩,⟨Z1343,Z5485,Z1343,Z1343⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R Z6376 u88 88) u104 104),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3182,Z6921,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),Z4892,Z7588,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5820,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6535,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R Z7021 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5008 u12 12) u76 76),(R Z7690 u104 104),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z6000,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z6693,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3577,Z7125,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7403 u88 88),(R u1 Z37 1)⟩,⟨Z1181,(R Z5211 u84 84),Z1181,Z1181⟩,⟨Z2142,(R Z6240 u88 88),Z2142,Z2142⟩,⟨(R Z3012 u114 114),Z6830,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z369,Z4762,(R Z7519 u88 88),Z369⟩,⟨Z1393,Z5508,Z1393,Z1393⟩,⟨Z2347,Z6404,Z2347,Z2347⟩,⟨Z3220,(R (R Z6952 u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z682,(R (R Z4914 u12 12) u76 76),(R Z7616 u104 104),Z682⟩,⟨Z1655,Z5837,Z1655,Z1655⟩,⟨(R u113 Z2534 113),Z6564,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7066,Z3357,Z3357⟩⟩,⟨⟨Z917,(R (R Z5041 u12 12) u76 76),Z7709,Z917⟩,⟨(R u38 Z1937 38),(R Z6046 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2815 63),Z6721,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,Z7151,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7438,(R u65 Z129 65)⟩,⟨(R Z1257 u26 26),(R Z5265 u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2168,Z6283,Z2168,Z2168⟩,⟨(R u44 Z3074 44),Z6860,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4801,(R Z7540 u88 88),(R u1 Z414 1)⟩,⟨Z1471,Z5686,Z1471,Z1471⟩,⟨(R u38 Z2366 38),Z6454,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3248 127),Z6972,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,(R (R (R Z4934 u12 12) u76 76) u84 84),Z7640,Z716⟩,⟨(R Z1787 u36 36),Z5860,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z6600,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7086 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z976,(R Z5061 u84 84),(R Z7741 u104 104),Z976⟩,⟨Z2015,Z6072,Z2015,Z2015⟩,⟨Z2875,(R Z6765 u88 88),Z2875,Z2875⟩,⟨Z3672,Z7304,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4076 u12 12) u76 76),(R Z7473 u104 104),(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5310 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u44 Z2198 44),Z6342,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3123 u108 108),Z6885,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4853,(R Z7563 u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5735,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2397,Z6494,Z2397,Z2397⟩,⟨Z3264,Z6993,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4987 u12 12) u76 76),(R Z7667 u104 104),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5915,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2672 u36 36),(R Z6640 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3521,Z7107,Z3521,Z3521⟩⟩,⟨⟨(R Z1048 u22 22),Z5131,(R Z7779 u104 104),(R Z1048 u22 22)⟩,⟨(R u38 Z2045 38),Z6108,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2912,Z6790,Z2912,Z2912⟩,⟨Z3726,Z7331,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7370 u104 104),(R u1 Z8 1)⟩,⟨Z1132,Z5179,Z7849,Z1132⟩,⟨Z2128,Z6155,Z2128,Z2128⟩,⟨(R Z2990 u26 26),Z6816,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4743 u12 12) u76 76),(R (R Z7505 u88 88) u104 104),(R u79 Z331 79)⟩,⟨Z1366,Z5492,Z1366,Z1366⟩,⟨Z2318,(R Z6386 u88 88),Z2318,Z2318⟩,⟨Z3195,Z6929,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4897,Z7596,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5824,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6540,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),Z7031,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5029 u12 12) u76 76),Z7695,(R u15 Z767 15)⟩,⟨(R u38 Z1925 38),Z6008,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩,⟨Z3595,(R Z7130 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R Z7409 u88 88),(R u1 Z44 1)⟩,⟨Z1190,(R Z5220 u84 84),Z1190,Z1190⟩,⟨Z2146,Z6248,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6836,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z378,Z4767,(R Z7523 u88 88),Z378⟩,⟨Z1403,Z5607,Z1403,Z1403⟩,⟨Z2351,Z6412,Z2351,Z2351⟩,⟨Z3225,(R Z6957 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z690,(R (R Z4918 u12 12) u76 76),Z7622,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5841,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6571,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,Z7071,Z3376,Z3376⟩⟩,⟨⟨Z940,(R (R Z5045 u12 12) u76 76),(R Z7715 u104 104),Z940⟩,⟨(R u38 Z1941 38),Z6052,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),Z6725,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,(R Z7156 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3877,(R Z7446 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 Z1264 90),(R Z5288 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2179,Z6292,Z2179,Z2179⟩,⟨(R u44 Z3091 44),(R Z6865 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4807,(R Z7545 u88 88),(R u65 Z437 65)⟩,⟨Z1497,Z5699,Z1497,Z1497⟩,⟨Z2375,Z6464,Z2375,Z2375⟩,⟨(R u127 Z3252 127),Z6976,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z720,(R (R Z4955 u12 12) u76 76),(R Z7645 u104 104),Z720⟩,⟨(R u100 Z1797 100),Z5864,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),Z6608,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7091 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z980,(R Z5070 u84 84),(R Z7748 u104 104),Z980⟩,⟨(R Z2024 u104 104),Z6079,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2882,Z6769,Z2882,Z2882⟩,⟨Z3684,(R Z7311 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4100 u12 12) u76 76),Z7487,(R u65 Z239 65)⟩,⟨(R u90 Z1324 90),Z5443,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2236 u108 108),(R Z6354 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z6889,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4858,Z7568,(R u90 Z491 90)⟩,⟨(R u86 Z1535 86),Z5740,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z6999,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4991 u12 12) u76 76),(R Z7672 u104 104),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5959,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),(R Z6648 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3536,(R Z7111 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u86 Z1057 86),Z5137,(R Z7800 u104 104),(R u86 Z1057 86)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6794 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,(R Z7336 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7382 u104 104),(R u1 Z18 1)⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨Z2134,Z6162,Z2134,Z2134⟩,⟨(R u90 Z2995 90),Z6821,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4747 u12 12) u76 76),(R Z7510 u88 88),(R u79 Z341 79)⟩,⟨Z1371,Z5499,Z1371,Z1371⟩,⟨Z2329,(R Z6392 u88 88),Z2329,Z2329⟩,⟨Z3200,(R Z6939 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z4901,Z7601,(R u79 Z656 79)⟩,⟨Z1606,Z5828,Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7035,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5033 u12 12) u76 76),Z7699,(R u79 Z788 79)⟩,⟨(R u38 Z1929 38),Z6027,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),Z6711,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3602,Z7135,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7416 u104 104),(R u1 Z104 1)⟩,⟨Z1200,(R Z5247 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2150 44),Z6256,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3051 127),(R Z6841 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4773 u84 84),(R Z7528 u88 88),(R Z401 u104 104)⟩,⟨(R u90 Z1424 90),Z5647,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u38 Z2357 38),Z6436,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3229,Z6962,Z3229,Z3229⟩⟩,⟨⟨Z702,(R (R (R Z4924 u12 12) u76 76) u84 84),Z7630,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5851,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6579,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,Z7076,Z3399,Z3399⟩⟩,⟨⟨Z962,(R (R Z5050 u12 12) u76 76),Z7720,Z962⟩,⟨(R u38 Z1945 38),Z6060,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2849 127),Z6736,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,Z7162,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3881,Z7459,(R (R Z167 u12 12) u36 36)⟩,⟨(R u90 Z1271 90),(R Z5294 u84 84),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2183 u108 108),Z6306,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,Z6872,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),Z4811,(R (R Z7550 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1504,Z5704,Z1504,Z1504⟩,⟨Z2381,Z6470,Z2381,Z2381⟩,⟨(R u127 Z3256 127),Z6981,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4963 u12 12) u76 76),Z7650,(R u15 Z727 15)⟩,⟨(R u100 Z1801 100),Z5869,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2645,Z6622,Z2645,Z2645⟩,⟨Z3500,Z7096,Z3500,Z3500⟩⟩,⟨⟨Z990,Z5091,(R Z7753 u104 104),Z990⟩,⟨Z2029,Z6092,Z2029,Z2029⟩,⟨Z2886,Z6778,Z2886,Z2886⟩,⟨Z3690,(R Z7317 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z4116 u12 12) u76 76),(R Z7491 u88 88),(R u38 Z262 38)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5456,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2241,(R Z6360 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z6894 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4880,Z7578,(R (R Z507 u66 66) u76 76)⟩,⟨(R u86 Z1540 86),Z5746,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6519,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7009 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4998 u12 12) u76 76),Z7682,(R u79 Z750 79)⟩,⟨(R u38 Z1879 38),(R Z5976 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,Z7116,Z3547,Z3547⟩⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5145,Z7816,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2107,Z6128,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,Z7342,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,Z7397,(R u65 Z28 65)⟩,⟨(R Z1176 u88 88),Z5191,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2138 44),Z6167,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3003,Z6826,Z3003,Z3003⟩⟩,⟨⟨Z353,(R Z4751 u84 84),(R Z7514 u88 88),Z353⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨Z2342,(R Z6398 u88 88),Z2342,Z2342⟩,⟨Z3211,(R Z6948 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4908 u12 12) u76 76),Z7611,(R u79 Z660 79)⟩,⟨Z1630,Z5833,Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7057,Z3351,Z3351⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5037 u12 12) u76 76),Z7704,(R Z810 u76 76)⟩,⟨(R u38 Z1933 38),Z6032,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2794 86),(R Z6717 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3614,Z7146,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,Z7424,(R u65 Z118 65)⟩,⟨(R Z1205 u22 22),(R Z5257 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2154,(R Z6267 u104 104),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6847,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4780 u84 84),(R (R Z7532 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1452,Z5659,Z1452,Z1452⟩,⟨(R u38 Z2362 38),Z6444,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),Z6968,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,(R (R (R Z4930 u12 12) u76 76) u84 84),Z7634,Z710⟩,⟨(R Z1736 u36 36),Z5856,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6591,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z7082 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5054 u12 12) u76 76),Z7730,(R (R Z966 u81 81) u84 84)⟩,⟨Z1998,Z6067,Z1998,Z1998⟩,⟨Z2859,Z6742,Z2859,Z2859⟩,⟨Z3647,Z7170,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4052 u12 12) u76 76),(R Z7468 u104 104),(R u1 Z200 1)⟩,⟨(R u90 Z1315 90),(R Z5303 u84 84),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2188 u108 108),Z6316,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3119,Z6880,Z3119,Z3119⟩⟩,⟨⟨Z455,Z4847,(R Z7555 u88 88),Z455⟩,⟨(R (R Z1525 u22 22) u26 26),Z5728,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2390,Z6487,Z2390,Z2390⟩,⟨(R u127 Z3260 127),Z6986,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4980 u12 12) u76 76),Z7658,(R u15 Z735 15)⟩,⟨(R u100 Z1848 100),Z5891,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z6628,Z2665,Z2665⟩,⟨Z3512,Z7101,Z3512,Z3512⟩⟩,⟨⟨Z1023,Z5100,Z7766,Z1023⟩,⟨Z2038,Z6098,Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u104 104),Z6784,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3703,Z7322,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4696,(R Z7497 u88 88),(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5461,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u44 Z2254 44),(R Z6368 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3165 127),Z6900,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4886,Z7584,(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5751,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6528,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7016 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5004 u12 12) u76 76),Z7686,(R u79 Z754 79)⟩,⟨Z1912,Z5988,Z1912,Z1912⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,Z7120,Z3560,Z3560⟩⟩,⟨⟨(R u86 Z1112 86),Z5167,(R Z7822 u104 104),(R u86 Z1112 86)⟩,⟨Z2112,Z6135,Z2112,Z2112⟩,⟨(R u113 Z2958 113),Z6807,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3761,Z7349,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,Z7360,(R u1 Z5 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5175,(R Z7831 u104 104),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2121,(R Z6144 u104 104),Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6812,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4738 u12 12) u76 76),(R Z7502 u88 88),(R u15 Z309 15)⟩,⟨Z1344,Z5486,Z1344,Z1344⟩,⟨Z2295,(R Z6378 u88 88),Z2295,Z2295⟩,⟨Z3188,Z6922,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4893,(R Z7590 u104 104),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5821,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6536,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),Z7024,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5009 u12 12) u76 76),Z7691,(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),(R Z6003 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),Z6695,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7126,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z7404 u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z1187,(R Z5215 u84 84),Z1187,Z1187⟩,⟨Z2143,Z6242,Z2143,Z2143⟩,⟨Z3018,(R Z6832 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z371,Z4764,(R Z7520 u88 88),Z371⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2348,Z6406,Z2348,Z2348⟩,⟨Z3221,(R Z6953 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z683,(R (R Z4915 u12 12) u76 76),(R Z7617 u104 104),Z683⟩,⟨(R Z1656 u88 88),Z5838,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2535 113),Z6566,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩,⟨⟨Z922,(R (R Z5042 u12 12) u76 76),Z7710,Z922⟩,⟨(R u38 Z1938 38),(R Z6048 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2826 63),Z6722,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R Z7152 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7440,(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R Z5266 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,Z6286,Z2169,Z2169⟩,⟨(R u44 Z3085 44),Z6861,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4802,(R Z7542 u88 88),(R u1 Z415 1)⟩,⟨Z1494,Z5692,Z1494,Z1494⟩,⟨Z2367,Z6455,Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6973,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z717,(R (R (R Z4935 u12 12) u76 76) u84 84),Z7641,Z717⟩,⟨(R Z1788 u36 36),Z5861,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6603 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7087 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z977,(R Z5062 u84 84),Z7745,Z977⟩,⟨Z2016,(R Z6075 u104 104),Z2016,Z2016⟩,⟨Z2878,Z6766,Z2878,Z2878⟩,⟨Z3675,(R Z7308 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4080 u12 12) u76 76),Z7477,(R u65 Z227 65)⟩,⟨(R u90 Z1321 90),(R Z5311 u84 84),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2209,Z6344,Z2209,Z2209⟩,⟨Z3124,Z6886,Z3124,Z3124⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4855,(R Z7564 u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1532 90),Z5736,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),Z6495,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R Z6994 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4988 u12 12) u76 76),(R Z7669 u104 104),(R u79 Z743 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5931,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2673 u36 36),(R Z6643 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3522,Z7108,Z3522,Z3522⟩⟩,⟨⟨(R u86 Z1051 86),Z5134,(R Z7781 u104 104),(R u86 Z1051 86)⟩,⟨(R u38 Z2046 38),Z6110,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2920 49),Z6791,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3727,Z7332,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,Z7375,(R u1 Z9 1)⟩,⟨Z1133,Z5180,Z7850,Z1133⟩,⟨Z2130,Z6156,Z2130,Z2130⟩,⟨(R Z2991 u26 26),Z6817,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4744 u12 12) u76 76),(R Z7506 u88 88),(R u79 Z334 79)⟩,⟨Z1367,Z5495,Z1367,Z1367⟩,⟨Z2319,(R Z6387 u88 88),Z2319,Z2319⟩,⟨Z3196,Z6930,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4898,Z7597,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5825,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6542 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3316,Z7032,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5030 u12 12) u76 76),Z7696,(R u15 Z768 15)⟩,⟨(R u38 Z1926 38),Z6015,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,Z6707,Z2753,Z2753⟩,⟨Z3596,Z7131,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3842,(R Z7410 u88 88),Z88⟩,⟨Z1191,(R Z5221 u84 84),Z1191,Z1191⟩,⟨(R u44 Z2147 44),Z6250,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),Z6837,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z380,(R Z4769 u84 84),(R (R Z7524 u88 88) u104 104),Z380⟩,⟨Z1412,Z5631,Z1412,Z1412⟩,⟨Z2352,Z6415,Z2352,Z2352⟩,⟨Z3226,(R Z6958 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z691,(R (R Z4919 u12 12) u76 76),Z7627,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5843,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6572,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,Z7072,Z3392,Z3392⟩⟩,⟨⟨Z941,(R (R Z5046 u12 12) u76 76),(R Z7716 u104 104),Z941⟩,⟨(R u38 Z1942 38),Z6054,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),Z6727,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3635,(R Z7157 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3878,Z7450,(R Z164 u36 36)⟩,⟨(R u90 Z1265 90),(R Z5289 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2180,(R Z6294 u88 88),Z2180,Z2180⟩,⟨Z3093,(R Z6866 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),Z4808,(R (R Z7546 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1499,Z5701,Z1499,Z1499⟩,⟨Z2377,(R Z6466 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z6978,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z721,(R (R Z4959 u12 12) u76 76),Z7646,Z721⟩,⟨(R u100 Z1798 100),Z5865,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),Z6615,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7092 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z987,(R Z5071 u84 84),(R Z7750 u104 104),Z987⟩,⟨(R Z2025 u104 104),Z6080,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2883,(R Z6772 u104 104),Z2883,Z2883⟩,⟨Z3686,(R Z7312 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4104 u12 12) u76 76),Z7488,Z244⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5450,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R Z2237 u108 108),(R Z6356 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),Z6890,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,Z4876,(R Z7571 u104 104),Z492⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5741,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6506 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7000,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4995 u12 12) u76 76),Z7674,(R u79 Z747 79)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u100 Z2690 100),(R Z6651 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3540,Z7112,Z3540,Z3540⟩⟩,⟨⟨(R u86 Z1058 86),Z5140,(R Z7801 u104 104),(R u86 Z1058 86)⟩,⟨Z2084,Z6122,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z6795 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3735,Z7339,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7392,(R u65 Z24 65)⟩,⟨Z1155,Z5187,Z1155,Z1155⟩,⟨Z2135,Z6163,Z2135,Z2135⟩,⟨Z2997,(R Z6822 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4748 u12 12) u76 76),(R Z7511 u88 88),(R u79 Z343 79)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨Z2330,(R Z6394 u88 88),Z2330,Z2330⟩,⟨Z3201,Z6944,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z4902,Z7603,(R u79 Z657 79)⟩,⟨Z1617,Z5830,Z1617,Z1617⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5034 u12 12) u76 76),Z7701,(R u79 Z792 79)⟩,⟨(R u38 Z1930 38),Z6028,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2775 u22 22),Z6712,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3603,Z7136,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z7421,(R u65 Z115 65)⟩,⟨Z1201,(R Z5254 u84 84),Z1201,Z1201⟩,⟨(R u44 Z2151 44),Z6260,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),Z6842,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4776 u84 84),(R Z7529 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1427,Z5651,Z1427,Z1427⟩,⟨Z2358,Z6441,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z6964 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,(R (R (R Z4925 u12 12) u76 76) u84 84),Z7631,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5853,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6580,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,Z7078,Z3412,Z3412⟩⟩,⟨⟨Z963,(R (R Z5051 u12 12) u76 76),Z7727,Z963⟩,⟨(R u38 Z1946 38),Z6062,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2850 127),Z6737,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,Z7167,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3885,Z7460,(R u100 Z174 100)⟩,⟨Z1277,(R Z5295 u84 84),Z1277,Z1277⟩,⟨(R Z2184 u108 108),Z6310,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3112,Z6873,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z449 65),Z4812,(R (R Z7551 u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1510,Z5706,Z1510,Z1510⟩,⟨Z2384,Z6472,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4964 u12 12) u76 76),Z7651,(R u15 Z730 15)⟩,⟨Z1808,Z5870,Z1808,Z1808⟩,⟨Z2647,Z6623,Z2647,Z2647⟩,⟨Z3501,Z7097,Z3501,Z3501⟩⟩,⟨⟨(R Z991 u18 18),Z5094,Z7755,(R Z991 u18 18)⟩,⟨(R u38 Z2032 38),Z6094,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2896,(R Z6779 u88 88),Z2896,Z2896⟩,⟨Z3691,(R Z7318 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4120 u12 12) u76 76),(R Z7493 u88 88),(R Z268 u22 22)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5457,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u44 Z2243 44),(R Z6362 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3162 127),Z6895,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4881,Z7579,Z512⟩,⟨(R u86 Z1541 86),Z5747,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6520,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7012,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4999 u12 12) u76 76),Z7683,(R u79 Z751 79)⟩,⟨(R u38 Z1880 38),Z5980,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2707 49),Z6663,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7117,Z3553,Z3553⟩⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5146,(R Z7819 u104 104),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2108,Z6130,Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z6803 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3758,Z7343,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7399 u88 88),(R u65 Z30 65)⟩,⟨(R Z1177 u88 88),Z5192,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2139 44),Z6168,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z3004 90),Z6827,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z360,Z4753,(R (R Z7515 u88 88) u104 104),Z360⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨Z2343,(R Z6399 u88 88),Z2343,Z2343⟩,⟨Z3214,(R Z6949 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R Z4909 u12 12) u76 76),(R Z7612 u104 104),Z669⟩,⟨Z1631,Z5834,Z1631,Z1631⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7058,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5038 u12 12) u76 76),(R Z7705 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),Z6038,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6718,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3615,Z7148,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7427 u104 104),(R u65 Z126 65)⟩,⟨(R Z1208 u22 22),(R Z5260 u84 84),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2155,(R Z6268 u104 104),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6854,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4781 u84 84),(R Z7537 u88 88),Z406⟩,⟨Z1464,Z5660,Z1464,Z1464⟩,⟨(R u38 Z2363 38),Z6446,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3242 63),Z6969,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,(R (R (R Z4931 u12 12) u76 76) u84 84),Z7635,Z712⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5857,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2606 49),Z6595,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3418,(R Z7083 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5055 u12 12) u76 76),Z7731,(R (R Z967 u81 81) u84 84)⟩,⟨Z2001,Z6068,Z2001,Z2001⟩,⟨Z2870,Z6744,Z2870,Z2870⟩,⟨Z3649,Z7171,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4056 u12 12) u76 76) u84 84),(R Z7470 u104 104),(R u1 Z213 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5307 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2189,(R Z6324 u104 104),Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z6881,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z459,Z4848,(R Z7556 u88 88),Z459⟩,⟨(R (R Z1526 u22 22) u26 26),Z5729,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2393,Z6488,Z2393,Z2393⟩,⟨(R u127 Z3261 127),Z6988,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4984 u12 12) u76 76),(R Z7660 u104 104),(R u15 Z737 15)⟩,⟨(R u100 Z1854 100),Z5903,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2668 u36 36),(R Z6631 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3514,Z7103,Z3514,Z3514⟩⟩,⟨⟨(R Z1044 u22 22),Z5101,Z7767,(R Z1044 u22 22)⟩,⟨Z2039,Z6099,Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u104 104),Z6785,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3704,(R Z7325 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4715,(R Z7498 u88 88),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5462,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6372 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6918 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4888,Z7585,(R u79 Z551 79)⟩,⟨(R u90 Z1545 90),Z5752,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,Z6530,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7018 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5005 u12 12) u76 76),Z7687,(R u79 Z755 79)⟩,⟨Z1913,Z5990,Z1913,Z1913⟩,⟨(R u113 Z2732 113),Z6671,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R Z7121 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z5168,(R Z7827 u104 104),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2113,Z6136,Z2113,Z2113⟩,⟨Z2961,Z6808,Z2961,Z2961⟩,⟨Z3762,Z7350,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,Z7361,(R u1 Z6 1)⟩,⟨Z1129,Z5177,(R Z7832 u104 104),Z1129⟩,⟨Z2122,Z6147,Z2122,Z2122⟩,⟨(R Z2988 u26 26),Z6814,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4739 u12 12) u76 76),(R Z7503 u88 88),(R u15 Z320 15)⟩,⟨Z1345,Z5487,Z1345,Z1345⟩,⟨Z2300,(R Z6379 u88 88),Z2300,Z2300⟩,⟨Z3190,Z6924,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z622 15),Z4894,Z7594,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5822,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),Z6538,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3298 127),Z7025,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5010 u12 12) u76 76),Z7693,(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),(R Z6004 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),Z6696,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3586,Z7127,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7407 u88 88),(R u1 Z40 1)⟩,⟨Z1188,(R Z5218 u84 84),Z1188,Z1188⟩,⟨Z2144,Z6244,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6833,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z372,Z4765,(R Z7521 u88 88),Z372⟩,⟨Z1399,Z5595,Z1399,Z1399⟩,⟨Z2349,Z6410,Z2349,Z2349⟩,⟨Z3222,(R Z6955 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z688,(R (R Z4916 u12 12) u76 76),Z7620,Z688⟩,⟨(R Z1657 u88 88),Z5839,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),Z6567,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R Z7068 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z925,(R (R Z5043 u12 12) u76 76),(R Z7712 u104 104),Z925⟩,⟨(R u38 Z1939 38),Z6050,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2834 127),Z6723,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,(R Z7154 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7441,Z139⟩,⟨(R Z1260 u26 26),(R Z5267 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2170,Z6288,Z2170,Z2170⟩,⟨Z3086,Z6862,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),Z4805,(R Z7543 u88 88),(R u1 Z426 1)⟩,⟨Z1495,Z5694,Z1495,Z1495⟩,⟨(R u38 Z2368 38),Z6456,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3250 127),Z6974,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,(R (R (R Z4936 u12 12) u76 76) u84 84),Z7642,Z718⟩,⟨(R Z1789 u36 36),Z5862,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6604 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R Z7088 u88 88) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z978,(R Z5065 u84 84),Z7746,Z978⟩,⟨Z2019,(R Z6076 u104 104),Z2019,Z2019⟩,⟨Z2880,Z6767,Z2880,Z2880⟩,⟨Z3680,(R Z7309 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4092 u12 12) u76 76),Z7484,(R u65 Z233 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5312 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2229,Z6346,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z6887 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4856,(R Z7565 u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),Z5737,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),Z6496,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3266 63),Z6995,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4989 u12 12) u76 76),(R Z7670 u104 104),(R u79 Z744 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5947,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2678,(R Z6644 u104 104),Z2678,Z2678⟩,⟨Z3524,Z7109,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z1052 86),Z5135,Z7796,(R u86 Z1052 86)⟩,⟨Z2050,Z6112,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6792,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3729,Z7333,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z7380 u104 104),(R u1 Z12 1)⟩,⟨Z1151,Z5183,Z7852,Z1151⟩,⟨Z2131,Z6159,Z2131,Z2131⟩,⟨Z2992,Z6818,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4745 u12 12) u76 76),(R Z7508 u88 88),(R u79 Z335 79)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨Z2326,(R Z6388 u88 88),Z2326,Z2326⟩,⟨Z3197,Z6931,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z4899,(R Z7598 u104 104),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5826,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6543 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7033,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5031 u12 12) u76 76),Z7697,(R u79 Z786 79)⟩,⟨(R u38 Z1927 38),Z6016,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2755,Z6708,Z2755,Z2755⟩,⟨Z3598,Z7133,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,Z7412,(R u1 Z91 1)⟩,⟨Z1192,(R Z5235 u84 84),Z1192,Z1192⟩,⟨(R u44 Z2148 44),Z6251,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),Z6838,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z390,(R Z4771 u84 84),(R Z7525 u88 88),Z390⟩,⟨(R (R Z1420 u12 12) u26 26),Z5639,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2354,Z6416,Z2354,Z2354⟩,⟨Z3227,Z6960,Z3227,Z3227⟩⟩,⟨⟨Z694,(R (R Z4920 u12 12) u76 76),Z7628,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5847,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6575 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7074,Z3395,Z3395⟩⟩,⟨⟨Z960,(R (R Z5047 u12 12) u76 76),(R Z7717 u104 104),Z960⟩,⟨(R u38 Z1943 38),Z6056,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2846 127),Z6729,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z7159,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3879,Z7451,(R (R Z165 u12 12) u36 36)⟩,⟨(R u90 Z1267 90),(R Z5290 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2181,Z6298,Z2181,Z2181⟩,⟨Z3099,(R Z6867 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),Z4809,(R (R Z7548 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1500,Z5702,Z1500,Z1500⟩,⟨Z2378,(R Z6467 u104 104),Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6979,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z722,(R (R Z4960 u12 12) u76 76),Z7648,Z722⟩,⟨(R u100 Z1799 100),Z5867,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),Z6616,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7093 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z988,(R Z5072 u84 84),(R Z7751 u104 104),Z988⟩,⟨(R Z2027 u104 104),Z6087,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2884,Z6775,Z2884,Z2884⟩,⟨Z3688,(R (R Z7313 u88 88) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4108 u12 12) u76 76),(R Z7489 u88 88),Z247⟩,⟨(R u90 Z1326 90),Z5451,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2238 u108 108),(R Z6357 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4877,Z7574,(R u90 Z495 90)⟩,⟨(R u90 Z1538 90),Z5743,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6507 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7007,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4996 u12 12) u76 76),Z7676,(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),Z5968,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6652 u104 104),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3542,Z7114,Z3542,Z3542⟩⟩,⟨⟨(R u86 Z1059 86),Z5141,Z7805,(R u86 Z1059 86)⟩,⟨Z2104,Z6124,Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R Z6796 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3739,Z7340,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7395,(R u65 Z25 65)⟩,⟨Z1167,Z5188,Z1167,Z1167⟩,⟨Z2136,Z6164,Z2136,Z2136⟩,⟨(R u90 Z2998 90),Z6823,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4749 u12 12) u76 76),(R Z7512 u88 88),(R u79 Z344 79)⟩,⟨Z1376,Z5502,Z1376,Z1376⟩,⟨Z2338,(R Z6395 u88 88),Z2338,Z2338⟩,⟨Z3208,(R Z6946 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4904 u12 12) u76 76) u84 84),Z7604,(R u79 Z658 79)⟩,⟨Z1627,Z5831,Z1627,Z1627⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z7054 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5035 u12 12) u76 76),Z7702,(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),Z6030,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u86 Z2783 86),Z6713,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3604,Z7143,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,Z7422,(R u65 Z116 65)⟩,⟨Z1202,(R Z5255 u84 84),Z1202,Z1202⟩,⟨(R u44 Z2152 44),Z6264,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),Z6844,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4777 u84 84),(R Z7530 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1433 90),Z5655,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2359 38),Z6442,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3235 63),Z6965,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R (R (R Z4926 u12 12) u76 76) u84 84),Z7632,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5854,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6587,Z2594,Z2594⟩,⟨Z3413,Z7080,Z3413,Z3413⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5052 u12 12) u76 76),Z7728,(R (R Z964 u81 81) u84 84)⟩,⟨Z1977,Z6063,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6738,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,Z7168,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3886,(R Z7461 u104 104),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1280,(R Z5297 u84 84),Z1280,Z1280⟩,⟨(R Z2185 u108 108),Z6311,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3115,Z6878,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),Z4835,(R Z7553 u88 88),(R u65 Z450 65)⟩,⟨Z1516,Z5707,Z1516,Z1516⟩,⟨Z2386,Z6484,Z2386,Z2386⟩,⟨(R u127 Z3258 127),Z6983,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4965 u12 12) u76 76),(R Z7653 u104 104),(R u15 Z732 15)⟩,⟨Z1817,Z5871,Z1817,Z1817⟩,⟨Z2652,Z6624,Z2652,Z2652⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩,⟨⟨(R Z992 u18 18),Z5098,Z7758,(R Z992 u18 18)⟩,⟨(R u38 Z2033 38),Z6095,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2906 u104 104),Z6782,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3697,(R Z7319 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z275,Z4668,(R (R Z7494 u88 88) u104 104),Z275⟩,⟨(R u90 Z1330 90),Z5458,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2245 44),(R Z6363 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3163 127),Z6897,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4882,(R Z7581 u104 104),(R u15 Z529 15)⟩,⟨Z1542,Z5749,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6524,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z7013,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5000 u12 12) u76 76),Z7684,(R u79 Z752 79)⟩,⟨Z1885,Z5982,Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6664,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,Z7118,Z3557,Z3557⟩⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),Z5147,(R Z7820 u104 104),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2109,Z6131,Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z6804 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3759,Z7344,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3823,(R Z7400 u88 88),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1179 u88 88),(R Z5209 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2140 44),Z6234,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z3007 90),Z6828,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z365,Z4756,(R Z7516 u88 88),Z365⟩,⟨Z1390,Z5506,Z1390,Z1390⟩,⟨Z2344,(R Z6400 u88 88),Z2344,Z2344⟩,⟨Z3215,(R Z6950 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4910 u12 12) u76 76),(R Z7614 u104 104),Z671⟩,⟨(R Z1653 u88 88),Z5835,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),Z6562,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z7061 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5039 u12 12) u76 76),Z7706,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1935 38),Z6040,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩,⟨Z3616,Z7149,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z7434,(R u65 Z127 65)⟩,⟨Z1235,(R Z5261 u84 84),Z1235,Z1235⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨Z3068,Z6855,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R Z4782 u84 84),(R Z7538 u88 88),(R u1 Z408 1)⟩,⟨Z1465,Z5661,Z1465,Z1465⟩,⟨Z2364,Z6448,Z2364,Z2364⟩,⟨(R u63 Z3244 63),Z6970,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z714,(R (R (R Z4932 u12 12) u76 76) u84 84),(R Z7636 u104 104),Z714⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z7084 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5056 u12 12) u76 76),Z7732,(R Z969 u81 81)⟩,⟨Z2002,Z6070,Z2002,Z2002⟩,⟨Z2871,Z6746,Z2871,Z2871⟩,⟨Z3651,Z7172,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4064 u12 12) u76 76),(R Z7471 u104 104),(R u65 Z221 65)⟩,⟨(R u90 Z1317 90),(R Z5308 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2191 44),Z6326,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3121 u108 108),Z6882,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4851,(R Z7561 u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨(R u86 Z1528 86),Z5730,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2395 u102 102),Z6490,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3262 127),Z6989,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4985 u12 12) u76 76),Z7663,(R u15 Z739 15)⟩,⟨(R u100 Z1860 100),Z5907,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2670 u36 36),(R Z6632 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3517,Z7105,Z3517,Z3517⟩⟩,⟨⟨(R Z1045 u22 22),Z5124,Z7768,(R Z1045 u22 22)⟩,⟨Z2040,Z6100,Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),Z6787,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3706,Z7329,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4733 u12 12) u76 76),(R Z7499 u88 88),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1337 90),Z5463,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R Z6374 u88 88) u104 104),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3175,Z6919,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4890,Z7586,(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),Z5817,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u44 Z2465 44),Z6532,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3294 127),(R Z7019 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5006 u12 12) u76 76),Z7688,(R u79 Z757 79)⟩,⟨Z1917,Z5992,Z1917,Z1917⟩,⟨(R u113 Z2733 113),Z6672,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,Z7122,Z3572,Z3572⟩⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),Z5170,(R Z7828 u104 104),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2115,Z6139,Z2115,Z2115⟩,⟨Z2965,Z6809,Z2965,Z2965⟩,⟨Z3763,Z7354,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36714 ok36714)
