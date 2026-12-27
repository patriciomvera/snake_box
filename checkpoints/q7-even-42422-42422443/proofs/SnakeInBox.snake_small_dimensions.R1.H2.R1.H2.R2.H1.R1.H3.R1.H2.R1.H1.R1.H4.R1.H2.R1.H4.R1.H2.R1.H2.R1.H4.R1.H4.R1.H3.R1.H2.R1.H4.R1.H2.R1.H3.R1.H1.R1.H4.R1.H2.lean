import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s25697 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 119861129461846) (lf 15100813465) (lf 15100813465)) (node (lf 15638012041) (lf 14966030410) (lf 15638012041) (lf 15638012041)) (node (lf 16577781943) (lf 9002839868166017318962) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812045835) (lf 8043483061248158040088) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 860285394489851912) (lf 11745452199) (lf 11745452199)) (node (lf 16711950551) (lf 7305757404690416893960) (lf 16711950551) (lf 16711950551)) (lf 2105591)) (node (node (lf 29138736029715) (lf 819740901605031964) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098981675520925844) (lf 122605479165972) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1925351) (lf 1044943972181000204) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 6107144219) (lf 1135043453861691436) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1098983323848310826) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211023) (lf 846777889042399268) (lf 7584211023) (lf 7584211023)) (lf 3178845))) (node (node (node (lf 7158066364012550996100) (lf 1335408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8043744296414825070664) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714383) (lf 846751500762972168) (lf 16040714383) (lf 16040714383)) (node (lf 17249018101) (lf 846777889579302968) (lf 17249018101) (lf 17249018101))) (node (node (lf 1171471) (lf 7600869289869380583448) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 1099000913752653832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 1098953083654324232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067569)) (node (node (lf 12147957909) (lf 9298122869240100470812) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 105015977410596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1908965) (lf 6936723450620822208532) (lf 1908965) (lf 1908965)) (lf 3326251)) (node (node (lf 51129505521685) (lf 102266661453876) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 1099000916571226162) (lf 1564735) (lf 1564735)) (node (lf 7852679251) (lf 115454224400420) (lf 7852679251) (lf 7852679251)) (lf 3178857))) (node (node (node (lf 1543577607) (lf 9664036880) (lf 1543577607) (lf 1543577607)) (node (lf 1515657) (lf 1008926170815397978) (lf 1515657) (lf 1515657)) (node (lf 12470404365078690807826) (lf 828737101985251336) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255135803) (lf 1098979471933538360) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 136349643374616) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 103360468844556) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 134148203511820) (lf 778331) (lf 778331)) (lf 3326211)) (node (node (lf 12282159251) (lf 927840484519739436) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 134153237332004) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 846758098370002964) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 103364630364308) (lf 102266795671606) (lf 103364630364308) (lf 103364630364308)) (node (lf 11953940559313576148996) (lf 1004411581171810364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727597867061) (lf 846767993974652966) (lf 68727597867061) (lf 68727597867061)) (lf 3342709))) (node (node (node (lf 1122313) (lf 119856431841296) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 12818571332) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834326425623) (lf 765686708410073096) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 108856617779268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 1116978477548273692) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 134153237331980) (lf 64325524299797) (lf 64325524299797)) (node (lf 843877) (lf 891813885987192844) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 101715094462613) (lf 15033172012) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393243) (lf 1044940128051331110) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449960523) (lf 891803990382395428) (lf 7449960523) (lf 7449960523)) (lf 3457359)) (node (node (lf 1564823) (lf 136351925076026) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 14966030404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712114357) (lf 846770192997908522) (lf 16712114357) (lf 16712114357)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13423108168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 138552827412566) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 122609640112210) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528440393833) (lf 8560136024794692288562) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5033287691) (lf 9297861658262689251352) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 860290892048072712) (lf 16040452263) (lf 16040452263)) (node (lf 1843353) (lf 8560136001704948105224) (lf 1843353) (lf 1843353)) (lf 2056439)) (node (node (lf 10182836931263069331474) (lf 113260167282716) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 65424633258023) (lf 1004418175557320724) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 127550328897548) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 12550643867) (lf 100067235512366) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 860290894866645042) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943823) (lf 945857082320945188) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 16644595832) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 9298140907827865796680) (lf 12282355879) (lf 12282355879)) (node (lf 1695889) (lf 945830694041518088) (lf 1695889) (lf 1695889)) (node (lf 16712114361) (lf 846777891189915704) (lf 16712114361) (lf 16712114361))) (node (node (lf 5301739535) (lf 810731503327019032) (lf 5301739535) (lf 5301739535)) (node (lf 102816485367955) (lf 12818087948) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126021967331868826) (lf 81366276538380) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8657969249)) (node (node (lf 12147925125) (lf 1134992876326748188) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 108864469516324) (lf 1515577) (lf 1515577)) (node (lf 7449944167) (lf 765693305077186580) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 51131384569877) (lf 119858847760436) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 105015709040696) (lf 1564859) (lf 1564859)) (node (lf 7718199347) (lf 108857825738788) (lf 7718199347) (lf 7718199347)) (lf 3506539))) (node (node (node (lf 4764917767) (lf 1134986279256424464) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 1135030259722092640) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 945830694041714696) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 103360267583548) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 9150512885654113337368) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299827) (lf 14965833740) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827035) (lf 828755793682972684) (lf 1827035) (lf 1827035)) (lf 3227913)) (node (node (lf 7896026202252887867526) (lf 98963563118636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116994424628740248) (lf 1004400584578973734) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66527500755017) (lf 891794094777991188) (lf 66527500755017) (lf 66527500755017)) (lf 3162439)) (node (node (lf 188431) (lf 12214730806) (lf 188431) (lf 188431)) (node (lf 47833655336967) (lf 1044940129527726140) (lf 47833655336967) (lf 47833655336967)) (node (lf 13724936101522781798452) (lf 6789203553321033809962) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 138548129792016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 127558314950719) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134471) (lf 7305712368694143107080) (lf 14430134471) (lf 14430134471)) (node (lf 17249050869) (lf 1099005860212703300) (lf 17249050869) (lf 17249050869))) (node (node (lf 5570256915) (lf 7379481341585722294300) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025331) (lf 81370236092436) (lf 134702591025331) (lf 134702591025331)) (node (lf 942183) (lf 1098979471933243404) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 88520954912905) (lf 981894675969933356) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260044443) (lf 860285396771553322) (lf 138001260044443) (lf 138001260044443)) (node (lf 13355992209000575352874) (lf 93463052107812) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3195219)) (node (node (lf 8191210140627507527822) (lf 117661166649416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 134148203995204) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547829) (lf 891806189405896746) (lf 16443547829) (lf 16443547829)) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 13825761358) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 15033303136) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 134155384815708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13872528070710259515448) (lf 945853783786160178) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 93468824289419) (lf 1008889885857513496) (lf 93468824289419) (lf 93468824289419)) (node (lf 1433745) (lf 891817738707189768) (lf 1433745) (lf 1433745)) (node (lf 16711950489) (lf 945830694041976840) (lf 16711950489) (lf 16711950489)) (lf 2023663)) (node (node (lf 99516071190675) (lf 10469900316) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 1099000914557960212) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 801722100888141844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 12550627467) (lf 123156980039726) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 891817741525762098) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040714415) (lf 103358656905252) (lf 16040714415) (lf 16040714415)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 83572547584016) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 9298276015816687157320) (lf 15503646887) (lf 15503646887)) (node (lf 1843401) (lf 6567707497755597504520) (lf 1843401) (lf 1843401)) (node (lf 9445854497302812360888) (lf 101160036368440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731956875) (lf 7379517368183718068248) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 105014769303564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718605853) (lf 1098959680723648524) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 3691192343) (lf 11677319212) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 14965882916) (lf 66524279119897) (lf 66524279119897)) (node (lf 6912794663) (lf 801722102096216084) (lf 6912794663) (lf 6912794663)) (lf 3211577)) (node (node (lf 85837127663781805736280084) (lf 138550545711156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 122607895281720) (lf 581699) (lf 581699)) (node (lf 16443662515) (lf 127550328897572) (lf 16443662515) (lf 16443662515)) (lf 3457393))) (node (node (node (lf 11208302727) (lf 7896017190651223769104) (lf 11208302727) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 105012488036360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8929206034056095482002) (lf 6936723444023752441864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 8560181066288524214332) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 9150593950447406153752) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538930286629) (lf 115461539381260) (lf 33538930286629) (lf 33538930286629)) (node (lf 70925010313249) (lf 1044928579017981964) (lf 70925010313249) (lf 70925010313249)) (lf 3178765)) (node (node (lf 18143619751945) (lf 1008906378532012076) (lf 18143619751945) (lf 18143619751945)) (node (lf 94902964506261946789871642) (lf 1004406082137194534) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136904835915977) (lf 9002902902068126203924) (lf 136904835915977) (lf 136904835915977)) (lf 3424585)) (node (node (lf 1319055) (lf 8265105215404137693238) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 122608834625604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905641320629) (lf 6936804527508742930474) (lf 136905641320629) (lf 136905641320629)) (lf 3219847))) (node (node (node (lf 10268778631) (lf 9298140877041540218896) (lf 10268778631) (lf 10268778631)) (node (lf 1351112876580175884) (lf 860268901815189512) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14430036119) (lf 828737102790721544) (lf 14430036119) (lf 14430036119)) (lf 1153060609606975676)) (node (node (lf 12013707411) (lf 7379508363183486566428) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 860280997248581652) (lf 103916265447573) (lf 103916265447573)) (node (lf 876579) (lf 103360267517964) (lf 876579) (lf 876579)) (lf 3424537)) (node (node (lf 12416393365) (lf 1117005965339246636) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 860290894329774122) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943787) (lf 1098971775351734308) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 6509830173) (lf 136352864600136) (lf 6509830173) (lf 6509830173)) (node (lf 1477237857281671176) (lf 122608834805830) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7986667575) (lf 891806189674348586) (lf 7986667575) (lf 7986667575)) (lf 98959536521251)))) (node (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 16912449648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 74769206706184) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905775554745) (lf 9002902918560800620594) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 80999653353768227677749252) (lf 95667712540696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439150206995) (lf 122604674056200) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133398278171) (lf 891787497976676360) (lf 51133398278171) (lf 51133398278171)) (lf 1958079)) (node (node (lf 12147925139) (lf 8265042150715703230492) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 105015306240036) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 891794094777729044) (lf 7047258149) (lf 7047258149)) (lf 3309863)) (node (node (lf 1286173) (lf 9298059828740921819182) (lf 1286173) (lf 1286173)) (node (lf 1135011022429913244) (lf 122607492628530) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 202318730371182) (lf 1044938474622779428) (lf 202318730371182) (lf 202318730371182)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 85771570872336) (lf 10000343173) (lf 10000343173)) (node (lf 1368201) (lf 1008919573745631310) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 891813887463702584) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 117657945423896) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 122607492284428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846287716380) (lf 4563697676) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3260675)) (node (node (lf 5838921751) (lf 819754091852234796) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 6376095780) (lf 12416639157) (lf 12416639157)) (node (lf 15638257831) (lf 6936804515414115024916) (lf 15638257831) (lf 15638257831)) (lf 3277117)) (node (node (lf 846764701413228692) (lf 9298059832039456702516) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 1099000916973879352) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 765703200681836582) (lf 16846315699) (lf 16846315699)) (lf 3178869))) (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 12818571300) (lf 102816082649227) (lf 102816082649227)) (node (lf 2007189) (lf 6789167505832317108232) (lf 2007189) (lf 2007189)) (node (lf 68727732084829) (lf 8560235109484052758588) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10805715081) (lf 10469343260) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 6376095756) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695200) (lf 97862709297164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326221)) (node (node (lf 10330428900450345598996) (lf 13422362668) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 1004411579695415334) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241481) (lf 9003056024455457079316) (lf 15638241481) (lf 15638241481)) (lf 3293515)) (node (node (lf 1269903) (lf 113262180548666) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 115461539381316) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980582645) (lf 7748461266753439596586) (lf 16980582645) (lf 16980582645)) (lf 3359103))) (node (node (node (lf 13490069641) (lf 6641530511643681980440) (lf 13490069641) (lf 13490069641)) (node (lf 11142112669538808283150) (lf 860278797419986952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761481) (lf 828737104401334280) (lf 1761481) (lf 1761481)) (lf 1007727)) (node (node (lf 14161240211) (lf 810733702350274588) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 1004403881905946644) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1925349) (lf 115454224400396) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 6789122479188201341064) (lf 1135026961187029036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064504349) (lf 105014769565738) (lf 33539064504349) (lf 33539064504349)) (node (lf 16913350884) (lf 891810587452260388) (lf 16913350884) (lf 16913350884)) (lf 3359067)) (node (node (lf 10805813401) (lf 123159127523406) (lf 10805813401) (lf 10805813401)) (node (lf 15638012103) (lf 1099000917913403462) (lf 15638012103) (lf 15638012103)) (node (lf 16712130743) (lf 1098971775352143914) (lf 16712130743) (lf 16712130743)) (lf 548908))))) (node (node (node (node (node (lf 155655) (lf 12483584058) (lf 155655) (lf 155655)) (node (lf 1008894837687255184) (lf 123159664394326) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 58829979639883) (lf 127558314950730) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577650871) (lf 846774591044419634) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 8264843990133075312664) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 1004400582565707784) (lf 11745452175) (lf 11745452175)) (node (lf 15101255833) (lf 846751501702889480) (lf 15101255833) (lf 15101255833)) (lf 2105583)) (node (node (lf 29139004497941) (lf 9150404801462079504412) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 1004411578487455764) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 1098987168514752524) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 6107389979) (lf 98967723868206) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 1099000916034355242) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584210991) (lf 101159633616932) (lf 7584210991) (lf 7584210991)) (lf 3244381))) (node (node (node (lf 1089541) (lf 917571) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109418018) (lf 8265105225299742343240) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1071978770998018190) (lf 74771354189832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303956283577) (lf 7305757431078695960632) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973579) (lf 7896017195049270280216) (lf 1140973579) (lf 1140973579)) (node (lf 102816619602099) (lf 105013292728332) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357895706) (lf 9002956938666584981512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067553)) (node (node (lf 99516339626117) (lf 981870488190664732) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 122608163455012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443580645) (lf 9002758786880050085908) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 51129505521677) (lf 109963242962996) (lf 51129505521677) (lf 51129505521677)) (node (lf 516155) (lf 860290895269298232) (lf 516155) (lf 516155)) (node (lf 7852679219) (lf 6174572580) (lf 7852679219) (lf 7852679219)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 900799095143497744) (lf 2617319431) (lf 2617319431)) (node (lf 1908921) (lf 9150593986731289870426) (lf 1908921) (lf 1908921)) (node (lf 12470512451469747699730) (lf 846751500763168776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599027) (lf 891816085010546748) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 138548666662936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 122608163454988) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 765703198936973324) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 12282159239) (lf 963869282075574316) (lf 12282159239) (lf 12282159239)) (node (lf 12416622745) (lf 134148203995172) (lf 12416622745) (lf 12416622745)) (node (lf 15503777959) (lf 7305757411287486660628) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 103364831715476) (lf 109963377180726) (lf 103364831715476) (lf 103364831715476)) (node (lf 1459221259480481796) (lf 122608163569724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13724936103172250681444) (lf 7305757421183091310630) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3252619))) (node (node (node (lf 40133315338247) (lf 123154966773776) (lf 40133315338247) (lf 40133315338247)) (node (lf 1053937981793255562) (lf 122608834625599) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672326) (lf 8560054936911655288840) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020102025499227422780) (lf 108857825738820) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570207763) (lf 1134992876326191132) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 134148203995148) (lf 64324987297813) (lf 64324987297813)) (node (lf 876645) (lf 101160036270092) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 10268893333) (lf 917548) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 1044957720237375526) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255266891) (lf 91265639432228) (lf 8255266891) (lf 8255266891)) (lf 3490127)) (node (node (lf 1826967) (lf 138550948364346) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 127556167467076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980549861) (lf 846770194608521258) (lf 16980549861) (lf 16980549861)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 123159932829786) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 1044957723190165586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528440393785) (lf 9002857882564526833714) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5033517067) (lf 810731499300421656) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 1004406080123928584) (lf 16040452239) (lf 16040452239)) (node (lf 2040009) (lf 9002857859474782650376) (lf 2040009) (lf 2040009)) (lf 2056431)) (node (node (lf 10182836929063844724740) (lf 117658213859356) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 122605479362580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 134148203970572) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 14698127515) (lf 102266258800686) (lf 14698127515) (lf 14698127515)) (node (lf 11658900734477227950124) (lf 1004406082942500914) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16040943791) (lf 101161244229668) (lf 16040943791) (lf 16040943791)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 1008916275210747976) (lf 11745419399) (lf 11745419399)) (node (lf 15101190345) (lf 74772964802568) (lf 15101190345) (lf 15101190345)) (node (lf 17249018089) (lf 8560136028093227171896) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301723147) (lf 9150395792063801491480) (lf 5301723147) (lf 5301723147)) (node (lf 133603213615283) (lf 6375637004) (lf 133603213615283) (lf 133603213615283)) (node (lf 137453853434010) (lf 828743699054886924) (lf 137453853434010) (lf 137453853434010)) (lf 17249050873)) (node (node (lf 6641530511650192507012) (lf 9298275991627431346204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 122608834625572) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986815079) (lf 9002776801278559600660) (lf 7986815079) (lf 7986815079)) (lf 3195187)) (node (node (lf 51131384569869) (lf 123157382692916) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 122607895085112) (lf 1564855) (lf 1564855)) (node (lf 16577896691) (lf 1044943972181000228) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 7379481334988652527632) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 9298276029010826690656) (lf 32438747504683) (lf 32438747504683)) (node (lf 16309248211) (lf 74772964999176) (lf 16309248211) (lf 16309248211)) (node (lf 16846315739) (lf 1044938474622844988) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035172900632860393480) (lf 8265123213309972791320) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 122608834625548) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827031) (lf 93463052107788) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 1253401) (lf 1135006070465789996) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 860288695038050342) (lf 1531963) (lf 1531963)) (node (lf 66528037642313) (lf 1044916484390289428) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)) (node (node (lf 86441664369572614215221262) (lf 136351656640566) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 1044957721713770556) (lf 56630687948871) (lf 56630687948871)) (node (lf 13724936103172250566708) (lf 6936777505910978658346) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3506553))) (node (node (node (lf 9740205138888510980100) (lf 8265042144118633463824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 127556167467103) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650899) (lf 8560090965708674318344) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719037) (lf 1044943972181180486) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 7600842270470639566876) (lf 5570453523) (lf 5570453523)) (node (lf 103915996995733) (lf 122605478903828) (lf 103915996995733) (lf 103915996995733)) (node (lf 843843) (lf 103358656905228) (lf 843843) (lf 843843)) (lf 3293461)) (node (node (lf 101715631349909) (lf 1008916274136809516) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010609527555859234970) (lf 828755794152849450) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1958123) (lf 93463454760996) (lf 1958123) (lf 1958123)) (lf 3227987)) (node (node (lf 1318945) (lf 119860189937736) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 134155384815684) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298276040563618513076) (lf 93463454973994) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13087473688)))) (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 136354475212896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695823) (lf 1099005865245966440) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259417144) (lf 1044932977064706098) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 24740152582155) (lf 83570400264216) (lf 24740152582155) (lf 24740152582155)) (node (lf 1425552) (lf 1004411577682149384) (lf 1425552) (lf 1425552)) (node (lf 1117015867253129368) (lf 74772965261320) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2023647)) (node (node (lf 10268876947) (lf 136349911810076) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 105014500835364) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 828743699055018004) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 14698111115) (lf 11677859886) (lf 14698111115) (lf 14698111115)) (node (lf 139100905971869) (lf 1004411580500721714) (lf 139100905971869) (lf 139100905971869)) (node (lf 1076488969238724782) (lf 103359059558436) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 8043465042451602014224) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427527) (lf 8265105228598277226574) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646737) (lf 6936642379230459625480) (lf 1646737) (lf 1646737)) (node (lf 2056315) (lf 101161244327992) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 102264782405656) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 93464864047116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057693) (lf 91262015537164) (lf 68725987057693) (lf 68725987057693)) (lf 3187075)) (node (node (lf 5838675991) (lf 900815587817930796) (lf 5838675991) (lf 5838675991)) (node (lf 1405154423445291032) (lf 115461539381284) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16040927463) (lf 7305712375291212873748) (lf 16040927463) (lf 16040927463)) (lf 3277113)) (node (node (lf 85837127663781805736280076) (lf 7600959377255090946100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1044940129259290680) (lf 614467) (lf 614467)) (node (lf 16577880275) (lf 134148203970596) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 8264952072126085890064) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 12818571276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2007251) (lf 747672309497905160) (lf 2007251) (lf 2007251)) (node (lf 16846119099) (lf 9002902924058358759484) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971768328) (lf 9298167903037351002136) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538930286613) (lf 115455096930316) (lf 33538930286613) (lf 33538930286613)) (node (lf 1585337444088922204) (lf 828760191729549324) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3244301)) (node (node (lf 31338296188949) (lf 1135007169977434156) (lf 31338296188949) (lf 31338296188949)) (node (lf 94905178124558541550600218) (lf 105014501081126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16712016103) (lf 1098959680724090900) (lf 16712016103) (lf 16712016103)) (lf 3162443)) (node (node (lf 1564833) (lf 9150548930943806783542) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 12818399300) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980549875) (lf 828755794488393770) (lf 16980549875) (lf 16980549875)) (lf 3391869))) (node (node (node (lf 13490004103) (lf 1008885488885170192) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 1004384089891045384) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 7305739390291907379208) (lf 16577650839) (lf 16577650839)) (lf 1056887)) (node (node (lf 12013723795) (lf 7600869292068403839004) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 1004396185324437524) (lf 134702859493557) (lf 134702859493557)) (node (lf 942115) (lf 1044938474622779404) (lf 942115) (lf 942115)) (lf 3473689)) (node (node (lf 10805780617) (lf 1117010363385823276) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 105014769516586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 828760191729549348) (lf 16846250155) (lf 16846250155)) (lf 3473751)) (node (node (lf 2214797329) (lf 138551887888456) (lf 2214797329) (lf 2214797329)) (node (lf 1646791) (lf 1044943978019749958) (lf 1646791) (lf 1646791)) (node (lf 16712130803) (lf 8560181056392919564330) (lf 16712130803) (lf 16712130803)) (lf 98960543219756)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 138555109113976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12322920488879339913230) (lf 765686706262343688) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130793) (lf 1098976173398507570) (lf 16712130793) (lf 16712130793))) (node (node (lf 9887580933094851559428) (lf 6862999526919656341528) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 1044940126038065160) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 891787499184635912) (lf 67626206978123) (lf 67626206978123)) (lf 9445859000902036996286)) (node (node (lf 10537345173) (lf 9298059818845317169180) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418983) (lf 122607492284452) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 81368826806292) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 51129237069845) (lf 100067638165556) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198940) (lf 1044940128856637490) (lf 138551150198940) (lf 138551150198940)) (node (lf 1657395039200723048) (lf 1098981670956531748) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260771))) (node (node (node (lf 9933226117) (lf 8043483056850111528976) (lf 9933226117) (lf 9933226117)) (node (lf 1908903) (lf 8265123247394833252438) (lf 1908903) (lf 1908903)) (node (lf 50033618214931) (lf 9002677715489687502856) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332411) (lf 8560181064089500958776) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706443) (lf 119856968712216) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 105015708942348) (lf 1482805) (lf 1482805)) (node (lf 1567320846489067548) (lf 108856349065228) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3285391)) (node (node (lf 10268893331) (lf 837768490630152236) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 14966030372) (lf 101717107974297) (lf 101717107974297)) (node (lf 16040911047) (lf 828743699860488212) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 87971467575444) (lf 8265123228703135580212) (lf 87971467575444) (lf 87971467575444)) (node (lf 1459221259681833026) (lf 105015977476156) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16309182643) (lf 765703201084489766) (lf 16309182643) (lf 16309182643)) (lf 3195253))) (node (node (node (lf 13355901063) (lf 109960827043856) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 122606687084582) (lf 129205167055019) (lf 129205167055019)) (node (lf 16376283284) (lf 6936741458422261956616) (lf 16376283284) (lf 16376283284)) (node (lf 70926889558109) (lf 1044938474623041596) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1187977) (lf 900805692213264412) (lf 1187977) (lf 1187977)) (node (lf 64325255864341) (lf 14966030348) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585337444088922144) (lf 1098976173398310924) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375377)) (node (node (lf 10330428900450345598984) (lf 13825065004) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 122606687174694) (lf 138001394393267) (lf 138001394393267)) (node (lf 16712016073) (lf 765703198936973348) (lf 16712016073) (lf 16712016073)) (lf 3342667)) (node (node (lf 1564827) (lf 117660227125306) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 115455096930372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104933028021) (lf 828755796099006506) (lf 139104933028021) (lf 139104933028021)) (lf 3383707))) (node (node (node (lf 13490135177) (lf 6862891440528599253016) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 1004393985495842824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040023) (lf 8560117987306438590472) (lf 2040023) (lf 2040023)) (lf 974959)) (node (node (lf 14161436819) (lf 6863008536317934354460) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675520925874) (lf 1004406080929234964) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1990885) (lf 6174572556) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 1269787) (lf 1117015860944044076) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 122606955757610) (lf 68723570860085) (lf 68723570860085)) (node (lf 1957999) (lf 97862709297188) (lf 1957999) (lf 1957999)) (lf 3440987)) (node (node (lf 10805813393) (lf 13825343566) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 115455096930378) (lf 13490512009) (lf 13490512009)) (node (lf 16577880279) (lf 9003056036550084984874) (lf 16577880279) (lf 16577880279)) (lf 1597484))))) (node (node (node (node (node (lf 155659) (lf 13087752250) (lf 155659) (lf 155659)) (node (lf 303139) (lf 14362214486) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 134148203995210) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150697582724241866934) (lf 846774591447072818) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 702645112269930520) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 860288693024784392) (lf 16040452267) (lf 16040452267)) (node (lf 1843401) (lf 7748479262460251439112) (lf 1843401) (lf 1843401)) (lf 2105567)) (node (node (lf 83417800140907063963435012) (lf 102265050841116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 81370236403732) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 134148203823116) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 10537361555) (lf 7379508373079091216430) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 860288695843356722) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960527) (lf 891813885987192868) (lf 7449960527) (lf 7449960527)) (lf 3277149))) (node (node (node (lf 872488965) (lf 1597552) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8265123239698251857992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695945) (lf 891787497707765768) (lf 1695945) (lf 1695945)) (node (lf 16712114409) (lf 846777889981956152) (lf 16712114409) (lf 16712114409))) (node (node (lf 1140973575) (lf 8043591147639215128600) (lf 1140973575) (lf 1140973575)) (node (lf 100617462112403) (lf 81370235961356) (lf 100617462112403) (lf 100617462112403)) (node (lf 137453853434066) (lf 1044909887320719368) (lf 137453853434066) (lf 137453853434066)) (lf 8658034801)) (node (node (lf 10537312389) (lf 1008892085954936860) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 12818350116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2007269) (lf 6789167512429386874900) (lf 2007269) (lf 2007269)) (lf 3359023)) (node (node (lf 33537050976269) (lf 113261777895476) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 1004406083345154104) (lf 516151) (lf 516151)) (node (lf 8255332435) (lf 127550328700964) (lf 8255332435) (lf 8255332435)) (lf 3260777))) (node (node (node (lf 4764803079) (lf 1008885487811002384) (lf 4764803079) (lf 4764803079)) (node (lf 1908873) (lf 1135026961187209306) (lf 1908873) (lf 1908873)) (node (lf 12470512453668770955282) (lf 74771354386440) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599019) (lf 103359059623996) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 7896107267041817853976) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 12818350092) (lf 33538661834789) (lf 33538661834789)) (node (lf 778319) (lf 846767993437601804) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 14429642887) (lf 981883680853491756) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 134155384815652) (lf 16711622837) (lf 16711622837)) (node (lf 9076870068535266164902) (lf 8560136008302017871892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 270351) (lf 113261912113206) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1004418178241675324) (lf 1630279) (lf 1630279)) (node (lf 13724936103172250681396) (lf 846767995585265702) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3375481))) (node (node (node (lf 40133852209157) (lf 9664593936) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053944578863022218) (lf 14965882943) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 6789203534629336137736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599029) (lf 1098987168514752580) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570224147) (lf 6641611578635998052380) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447603) (lf 134155384815628) (lf 103916265447603) (lf 103916265447603)) (node (lf 942181) (lf 945857082320945164) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 10268893321) (lf 16643981356) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 1098983323579875366) (lf 138001260109995) (lf 138001260109995)) (node (lf 8255266859) (lf 828755793682972708) (lf 8255266859) (lf 8255266859)) (lf 3539279)) (node (node (lf 1564815) (lf 8043681238323460374586) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 127558314950724) (lf 1646665) (lf 1646665)) (node (lf 139104664461493) (lf 8560136020396645777450) (lf 139104664461493) (lf 139104664461493)) (lf 10939924496)))) (node (node (node (node (lf 1138821) (lf 13423370312) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 14630649946) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 1099000918718709842) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926621122665) (lf 891810587452407858) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476787339) (lf 10200907800) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 105012487815176) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646745) (lf 891787497708224520) (lf 1646745) (lf 1646745)) (lf 2056415)) (node (node (lf 10182836931262867980292) (lf 119857237147676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 1044957719029415956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 1099005860212703244) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 12550627475) (lf 109962840309806) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 105015306387506) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911055) (lf 1044936275599491108) (lf 16040911055) (lf 16040911055)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 5756068777307456864272) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 9150593976835685220424) (lf 15503581351) (lf 15503581351)) (node (lf 13893181585) (lf 1044909887320064008) (lf 13893181585) (lf 13893181585)) (node (lf 17249018041) (lf 9002857885863061717048) (lf 17249018041) (lf 17249018041))) (node (node (lf 5301723143) (lf 9297969744653746339864) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 14965571596) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 846758097832804364) (lf 68725987057755) (lf 68725987057755)) (lf 17249050849)) (node (node (lf 1237015) (lf 810743593928343596) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 12818399268) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047274567) (lf 6789203541226405904404) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 12080513076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 1004411580903374904) (lf 1564847) (lf 1564847)) (node (lf 16846332147) (lf 1098987168514752548) (lf 16846332147) (lf 16846332147)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (node (lf 25841543503883) (lf 1135043453861691504) (lf 25841543503883) (lf 25841543503883)) (node (lf 14698569875) (lf 1044909887320260616) (lf 14698569875) (lf 14698569875)) (node (lf 16846315707) (lf 1098981670956597308) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224988445433233416) (lf 9150566928849641881624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 6375948300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 93463454760972) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 13745439023113) (lf 837769590141796396) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 1004403883113906214) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282160193960349040712) (lf 1098959680724041748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511)) (node (node (lf 1319067) (lf 138550679928886) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 1099000917242314812) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104933028083) (lf 801734198334734378) (lf 139104933028083) (lf 139104933028083)) (lf 3539321))) (node (node (node (lf 9740205143286557491204) (lf 9298086833846011674640) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124898317) (lf 105012487356424) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134423) (lf 9002812823478508863496) (lf 14430134423) (lf 14430134423)) (node (lf 17249050813) (lf 9003056051943247773766) (lf 17249050813) (lf 17249050813))) (node (node (lf 10134659219) (lf 6715425576528734748700) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460787) (lf 860278798225293332) (lf 134702859460787) (lf 134702859460787)) (node (lf 843811) (lf 103359059558412) (lf 843811) (lf 843811)) (lf 3326229)) (node (node (lf 10805780629) (lf 1117002666804314156) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 860288695306485802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056427) (lf 93464662720548) (lf 2056427) (lf 2056427)) (lf 3277139)) (node (node (lf 2214830105) (lf 123158724870216) (lf 2214830105) (lf 2214830105)) (node (lf 57729259970569) (lf 122608834658374) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147479) (lf 1044928579018194986) (lf 8121147479) (lf 8121147479)) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 138553498501216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 61028197556295) (lf 1099005867393450088) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775554793) (lf 1098976173398458418) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 24740152582149) (lf 1116976278525018136) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 122604673908744) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1044909887320522760) (lf 1794139) (lf 1794139)) (lf 2023615)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 122606686879780) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852597349) (lf 846758097832935444) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 14698373275) (lf 136351119769646) (lf 14698373275) (lf 14698373275)) (node (lf 103916332548252) (lf 105015306436658) (lf 103916332548252) (lf 103916332548252)) (node (lf 1657395039200723048) (lf 945859281344233508) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 9150269686876188377104) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8265123242996786741326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843345) (lf 666607516205088776) (lf 1843345) (lf 1843345)) (node (lf 8389615723) (lf 1044936275599589432) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745239183) (lf 109961363914776) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 105015306240012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1567320846489067610) (lf 101158828146700) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3195139)) (node (node (lf 3691175955) (lf 927837185984806956) (lf 3691175955) (lf 3691175955)) (node (lf 11511308765289750364184) (lf 122609640030244) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577798375) (lf 8560090972305744085012) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 103914386186389) (lf 8043681235024925491252) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 1044957721445335096) (lf 680003) (lf 680003)) (node (lf 16577880243) (lf 1099005860212703268) (lf 16577880243) (lf 16577880243)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 9297969740255699828752) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 122605479125012) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728661) (lf 747672309900558344) (lf 1728661) (lf 1728661)) (node (lf 9298289549712696230074) (lf 1044938474622894140) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956873) (lf 9298275989428408090648) (lf 9731956873) (lf 9731956873)) (node (lf 64325524332597) (lf 122609640030220) (lf 64325524332597) (lf 64325524332597)) (node (lf 1585320401457348640) (lf 846774590507466764) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260685)) (node (node (lf 31337759285257) (lf 12482723884) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 122606687125542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638257865) (lf 9002956945263654748180) (lf 15638257865) (lf 15638257865)) (lf 3244363)) (node (node (lf 1826977) (lf 1008906379606097974) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 6375948356) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104664576181) (lf 7305739408983605051434) (lf 139104664576181) (lf 139104664576181)) (lf 3416479))) (node (node (node (lf 10268778629) (lf 9298167898639304491024) (lf 10268778629) (lf 10268778629)) (node (lf 25841409253391) (lf 105012487553032) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 828737103193374728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056879)) (node (node (lf 14161207443) (lf 8043591149838238384156) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 860285395295158292) (lf 134702591025301) (lf 134702591025301)) (node (lf 106994141370981130044981282) (lf 1098981670956531724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 12416458905) (lf 1135024762163740716) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 122606955561002) (lf 1548349) (lf 1548349)) (node (lf 2072811) (lf 846774590507466788) (lf 2072811) (lf 2072811)) (lf 3490135)) (node (node (lf 6509830169) (lf 117661569302606) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 1044957722384859206) (lf 15638012103) (lf 15638012103)) (node (lf 16712130791) (lf 1044928579018244138) (lf 16712130791) (lf 16712130791)) (lf 100060054863916)))) (node (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 7896134315027861192776) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 801715503818178568) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 1098976173398655026) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887652990688889487364) (lf 98966247473176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92487031319406406334308386) (lf 1044957718224109576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398212635) (lf 9002902895471056437256) (lf 51133398212635) (lf 51133398212635)) (lf 2105473)) (node (node (lf 99516071190661) (lf 7896134290838605381660) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 105015708942372) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564517) (lf 1044916484390027284) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 33537051025421) (lf 7379517383576880857140) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429913244) (lf 1044957721042681906) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 202318730371176) (lf 108856349327396) (lf 202318730371176) (lf 202318730371176)) (lf 3309923))) (node (node (node (lf 1105927) (lf 8264843985735028801552) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 9150566962934502342742) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 765686706262540296) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255266907) (lf 945857082992246840) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222791) (lf 123155503644696) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 122607894986764) (lf 33538930286643) (lf 33538930286643)) (node (lf 1826911) (lf 6174310412) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 10268893319) (lf 12080021548) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297269) (lf 127556167467044) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911015) (lf 828743701471100948) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 846764701413228692) (lf 9298167918430513791028) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459205866317692932) (lf 122608163520572) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9224480056519836713138) (lf 6936777503711955402790) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 105014501302310) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 765686708007419912) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 1098981670956793916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319057) (lf 981870486713892892) (lf 1319057) (lf 1319057)) (node (lf 33538661720085) (lf 127556167467020) (lf 33538661720085) (lf 33538661720085)) (node (lf 2105569) (lf 846777889042399244) (lf 2105569) (lf 2105569)) (lf 3408145)) (node (node (lf 10330428900450345582600) (lf 14362001452) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399583387) (lf 1004418176765280294) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117020816129425608) (lf 846767993437601828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359055)) (node (node (lf 1826971) (lf 123157785346106) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 122609640030276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712114405) (lf 8560118005998136262698) (lf 16712114405) (lf 16712114405)) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 85772107743256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567594819598) (lf 860280996443275272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761433) (lf 9002839845076273135624) (lf 1761433) (lf 1761433)) (lf 115457138689183988937637950)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 105013293121556) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876163) (lf 127550328700940) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 1946378251) (lf 1135030259721961516) (lf 1946378251) (lf 1946378251)) (node (lf 33539064438813) (lf 1044940128319766570) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584211051) (lf 1044932977064558628) (lf 7584211051) (lf 7584211051)) (lf 3490139)) (node (node (lf 15100813469) (lf 136353267253326) (lf 15100813469) (lf 15100813469)) (node (lf 1908937) (lf 122609640030282) (lf 1908937) (lf 1908937)) (node (lf 16577880247) (lf 6936804531906789441586) (lf 16577880247) (lf 16577880247)) (lf 11678277678))))) (node (node (node (node (node (lf 286739) (lf 13422362659) (lf 286739) (lf 286739)) (node (lf 319523) (lf 136353804124246) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 134155384815690) (lf 58829979607051) (lf 58829979607051)) (node (lf 2039929) (lf 846774592655032370) (lf 2039929) (lf 2039929))) (node (node (lf 2885804043) (lf 9150287705672744402968) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 1004403881100640264) (lf 11745419407) (lf 11745419407)) (node (lf 2040033) (lf 846751502910849032) (lf 2040033) (lf 2040033)) (lf 2105535)) (node (node (lf 10182728842672787832836) (lf 109961632350236) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 122605479215124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892515) (lf 1044950569250865164) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 10537361547) (lf 9297969756748374245422) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1004403883919212594) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449731119) (lf 101160036270116) (lf 7449731119) (lf 7449731119)) (lf 3293533))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 9150566955237920948296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1843407) (lf 74771756843016) (lf 1843407) (lf 1843407)) (node (lf 136905641238713) (lf 7748479288848530505784) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154255887) (lf 8264952076524132401176) (lf 3154255887) (lf 3154255887)) (node (lf 133602945179827) (lf 122605478772748) (lf 133602945179827) (lf 133602945179827)) (node (lf 122060489244826) (lf 9003056017858387312648) (lf 122060489244826) (lf 122060489244826)) (lf 8658034785)) (node (node (lf 12147990677) (lf 9298167905236374257692) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 14965833764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 6936741465019331723284) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 51129237020685) (lf 117659824472116) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 101159633674296) (lf 516143) (lf 516143)) (node (lf 8255332403) (lf 134148203773988) (lf 8255332403) (lf 8255332403)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 1116971880478507024) (lf 2617368583) (lf 2617368583)) (node (lf 127555698213000) (lf 9298276025712291807322) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698602707) (lf 891787497707962376) (lf 14698602707) (lf 14698602707)) (node (lf 16980599003) (lf 945859281344299068) (lf 16980599003) (lf 16980599003))) (node (node (lf 9346855575561) (lf 8043708241229526974488) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834773) (lf 6375899148) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843423) (lf 91264028819468) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 14429905047) (lf 1008905279020367916) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 860285396503117862) (lf 16711622809) (lf 16711622809)) (node (lf 1908841) (lf 9002857866071852417044) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 221199) (lf 123157516910646) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 122608163717180) (lf 47834058006599) (lf 47834058006599)) (node (lf 13724918087124272316468) (lf 9002857875967457067046) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 122609640030271) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 801715505026449416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598973) (lf 127550328897604) (lf 16980598973) (lf 16980598973))) (node (node (lf 3422773267) (lf 6715398554930970476572) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740181) (lf 105013292859412) (lf 101716973740181) (lf 101716973740181)) (node (lf 876647) (lf 101161244229644) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 12416393367) (lf 16912449580) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109979) (lf 1099000915765919782) (lf 138001260109979) (lf 138001260109979)) (node (lf 7181262891) (lf 846770192460890148) (lf 7181262891) (lf 7181262891)) (lf 3162451)) (node (node (lf 1826959) (lf 113263120072776) (lf 1826959) (lf 1826959)) (node (lf 57729259987013) (lf 134153237332036) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980549813) (lf 9002857878166480322602) (lf 16980549813) (lf 16980549813)) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 13825064995) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 138553095848026) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 127558314950748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306077753) (lf 97861501485106) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476885643) (lf 981868287690637336) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 122604673859592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2039961) (lf 74771757301768) (lf 2039961) (lf 2039961)) (lf 2056383)) (node (node (lf 10182836931263069331460) (lf 123155772080156) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730988573316399126) (lf 1098983322371915796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990819) (lf 765693303332306964) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 14698111123) (lf 113261375242286) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 122607492431922) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911023) (lf 1098979471933243428) (lf 16040911023) (lf 16040911023)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 6641512492847125954576) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 9298167929425630068808) (lf 12282290311) (lf 12282290311)) (node (lf 15101190289) (lf 666607514057605128) (lf 15101190289) (lf 15101190289)) (node (lf 16712016057) (lf 891813885987291192) (lf 16712016057) (lf 16712016057))) (node (node (lf 5301985295) (lf 100065759117336) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 122606686879756) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 81368424022028) (lf 53332555816989) (lf 53332555816989)) (lf 141304157634784)) (node (node (lf 1677910035) (lf 819750793317302316) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 6375948324) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274535) (lf 6936777493816350752788) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 136351522422836) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 1004418177973239864) (lf 565315) (lf 565315)) (node (lf 16443662547) (lf 1044950569250865188) (lf 16443662547) (lf 16443662547)) (lf 3441009))) (node (node (node (lf 10134560903) (lf 7379508356586416799760) (lf 10134560903) (lf 10134560903)) (node (lf 58827831894059) (lf 122604673818632) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309182611) (lf 1098953083654012936) (lf 16309182611) (lf 16309182611)) (node (lf 16846250203) (lf 891816086486958140) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784716) (lf 9298140881439586730008) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 14965882892) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843297) (lf 93464662720524) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 31337759301653) (lf 12214255660) (lf 31337759301653) (lf 31337759301653)) (node (lf 32439015923739) (lf 860290894061338662) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196222757368004680) (lf 8560181044298291658772) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342663)) (node (node (lf 1319063) (lf 7896107283534492270646) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 108864469516356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712114419) (lf 9002812842170206535722) (lf 16712114419) (lf 16712114419)) (lf 3187075))) (node (node (node (lf 9740205143287027277828) (lf 8265123208911926280208) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538124849165) (lf 122604673400840) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650887) (lf 6936804508817045258248) (lf 16577650887) (lf 16577650887)) (lf 16980549821)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 1004393986301149204) (lf 134702322573461) (lf 134702322573461)) (node (lf 942187) (lf 945859281344233484) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 10268876937) (lf 1135017065582231596) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 1004403883382341674) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925291) (lf 1044928579017981988) (lf 1925291) (lf 1925291)) (lf 3359063)) (node (node (lf 2214830097) (lf 13422690376) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857281687560) (lf 1004418178912763974) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8121147447) (lf 1098971775351947306) (lf 8121147447) (lf 8121147447)) (lf 981870486713819164)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 16643981424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435743043599) (lf 666607512983797768) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130805) (lf 8560181060790966075442) (lf 16712130805) (lf 16712130805))) (node (node (lf 24740957921293) (lf 1134990677302935576) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 1004418174752014344) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398278219) (lf 1098953083654275080) (lf 51133398278219) (lf 51133398278219)) (lf 1958111)) (node (node (lf 10537312403) (lf 8043681221830785957916) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 105014769303588) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258181) (lf 81368424153108) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 8265042160611307880494) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150198964) (lf 1004418177570586674) (lf 138551150198964) (lf 138551150198964)) (node (lf 202317723713640) (lf 103360267517988) (lf 202317723713640) (lf 202317723713640)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 6715317483540607893520) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 9150566958536455831630) (lf 1515687) (lf 1515687)) (node (lf 123159128375440) (lf 7305577260705321746440) (lf 123159128375440) (lf 123159128375440)) (node (lf 8389615707) (lf 1098979471933341752) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 113259898847256) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 97862910623756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1567305453124927516) (lf 103358119837708) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3219847)) (node (node (lf 5838659603) (lf 1008901980485435436) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058262892568) (lf 12818546724) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 15638257863) (lf 9002812830075578630164) (lf 15638257863) (lf 15638257863)) (lf 3522875)) (node (node (lf 103914654638229) (lf 8265042163909842763828) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 1098983324787834936) (lf 1630403) (lf 1630403)) (node (lf 16846315731) (lf 6936741474914936373286) (lf 16846315731) (lf 16846315731)) (lf 3539313))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 14965792804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16443400341) (lf 7748380183268449107976) (lf 16443400341) (lf 16443400341)) (node (lf 2072701) (lf 1098981670956646460) (lf 2072701) (lf 2072701))) (node (node (lf 1187983) (lf 810733698323677212) (lf 1187983) (lf 1187983)) (node (lf 31339638464533) (lf 12818546700) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450695200) (lf 97861098684428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293453)) (node (node (lf 10330320810210796666888) (lf 102262098051116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 891817740720455718) (lf 103916399648939) (lf 103916399648939)) (node (lf 16712016101) (lf 1098959680724238356) (lf 16712016101) (lf 16712016101)) (lf 3260747)) (node (node (lf 1269911) (lf 109963645616186) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 14965882948) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104933028069) (lf 828755794891046954) (lf 139104933028069) (lf 139104933028069)) (lf 3539325))) (node (node (node (lf 13490004101) (lf 702645107706527768) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810471) (lf 122604673597448) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843415) (lf 7748461248061741924360) (lf 1843415) (lf 1843415)) (lf 1007735)) (node (node (lf 12013756563) (lf 8264952078723155656732) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 1004400583371014164) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892581) (lf 108856349327372) (lf 1892581) (lf 1892581)) (lf 3522841)) (node (node (lf 12416393353) (lf 1008926169741606956) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 891817740988891178) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072805) (lf 97861098684452) (lf 2072805) (lf 2072805)) (lf 3539287)) (node (node (lf 6509830161) (lf 119860592590926) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 1098987173548294214) (lf 13490512009) (lf 13490512009)) (node (lf 16712130775) (lf 1098971775351996458) (lf 16712130775) (lf 16712130775)) (lf 1335340)))) (node (node (node (node (lf 1335443) (lf 917539) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 8043708267617806041160) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165199) (lf 828737101985054728) (lf 13893165199) (lf 13893165199)) (node (lf 141303956283625) (lf 9003056040948131495986) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9887652997285959254020) (lf 7379508360984463310872) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031301390908245950482) (lf 1098983321566609416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626072694811) (lf 1044909887320571912) (lf 67626072694811) (lf 67626072694811)) (lf 8658067577)) (node (node (lf 10268876933) (lf 8043708243428550230044) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 122607894986788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778560549) (lf 1098959680723779604) (lf 6778560549) (lf 6778560549)) (lf 3195179)) (node (node (lf 51129237069837) (lf 7896026217641687826484) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150149788) (lf 1098983324385181746) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990771) (lf 4966613028) (lf 1990771) (lf 1990771)) (lf 3342691))) (node (node (node (lf 1006706695) (lf 9297861653864642740240) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 1008923971792142422) (lf 15637733513) (lf 15637733513)) (node (lf 12470512453668972421186) (lf 801715503818375176) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255266875) (lf 1044936275599786040) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706439) (lf 10201464856) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 105015977410572) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 127550328438796) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 12282175639) (lf 900818886352863276) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 127558314950692) (lf 12416639129) (lf 12416639129)) (node (lf 16577781959) (lf 9002839851673342902292) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 103364831715482) (lf 1135006070466281524) (lf 103364831715482) (lf 103364831715482)) (node (lf 11953940559313576148996) (lf 891817742196850748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007157) (lf 9002812839971183280166) (lf 2007157) (lf 2007157)) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 14965833791) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426781003847) (lf 7305676339897124077576) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227619388) (lf 9003056046445689634876) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1204243) (lf 1008892084880769052) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 127558314950668) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843361) (lf 101159633616908) (lf 1843361) (lf 1843361)) (lf 3440913)) (node (node (lf 84122774184073) (lf 14630469676) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393259) (lf 122606687322150) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925227) (lf 91264028819492) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 1237135) (lf 12483166266) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 6376095812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905641205941) (lf 9002839863767970807850) (lf 136905641205941) (lf 136905641205941)) (lf 3473791))) (node (node (node (lf 1138699) (lf 7600761203478323494936) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1004396184519131144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101255881) (lf 846751501300236296) (lf 15101255881) (lf 15101255881)) (lf 2105595)) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574676) (lf 81370236354580) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1876131) (lf 134148203773964) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 3959660571) (lf 136347495825452) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 1044957720505810986) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584211047) (lf 1098976173398310948) (lf 7584211047) (lf 7584211047)) (lf 3539291)) (node (node (lf 10805780625) (lf 138552290541646) (lf 10805780625) (lf 10805780625)) (node (lf 1646729) (lf 6376095818) (lf 1646729) (lf 1646729)) (node (lf 16577781975) (lf 828760192534904882) (lf 16577781975) (lf 16577781975)) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p25697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1032187c3a5061d09fe1d3827e8433081410c4215840a0852128c20904a1086e102821a8543082c150429d84160a7239ec3b71d01110e1da8442879f0ec41e7443f876a10fa220c3b50881128e26084a28833131420c47018e7a1c0239bc73d0e6d1bde39e86f68dcb1cf437241cb8f2a072a3b1c7950ec51cee3ca877c8dc71e5437146f58f2a1bd2004c73b00111c4e39d87128db31cec36c46cf8e761b3a35ec7890d791e1e3c487868daf1e2436b47b18f661ec23b0c7b30ec11dc63e487708ea31f243a847bd8faa1f4a391c7d50e451e6e3ed879a8d831f6c36047798fb61de23b7c7db0edd1d763ed875c8e6b1f6c39a47ab8f561ef23c2c7ab0f091ce63d587388e671eac39947838f861e0a3aac7c30ea91b4e3e186d28e631f4439847998f9e1e62358c7cf0d611d9e3e787668cfb1f7c33e47a98fc619f23cfc7e10cf91e763ee867c8f371f6433e45698f5215a227ac79b09e91e663cc84f48e0f1e7c27a47058f3a13d20e5c70503951c0e38181ca8e031c1c0e546ff8e02072a360c6ff0395002636080088d7b1af400446b98d72002235ac6b500111ac6358800886ab0e8c1aa435187460d421a9c3a306a5128626084a088c7130c231446589861192233c4c308cd106e262841a88170ecc205440f8766103a204c3b3081111161da844489af12fc26b44d3897e134a26ac4bf09a93c961078f249e2f0ea478b4ea189923a82781c3a91e0513660fb84d89dd7159c7754233817a08ca767c5bb1d9d3ad61d78eb49d77014c75d4e9f87523a7a147c3ad051d108e266842284bf083c12f4263841e098a130c20f04c1129626484a49d0b0844742432187560c82192c3ab06490c9e1d5832686e70ea41b9436d87520db21b5c3a906d508d6106823484cb083c13242b184220ac215ac211056911461dc845087c30edc1f04475899611d218fc3ab063d0c8e1d583228573084415c42b384220aca15bc211056d099e107826687c70edc1f143df876e0f7a1edc3b707b50f761db83dc8953132425444a78992129a255c4c909553c861db8f20838708440e14eb787563ada79cc5230bd53cde0ac8f358f1e1bc63e486f09e6700d41e04f319dca0f02797c5030bd51dd63ca87748e5b1f243964f2d9e4e171a795c5c71e530f04793c7450f7d3c96141808d04c53c8e37587be9e4301742a183e29e3f02f405c802087830ebc1e04f1d8c8e19c278dc1f10f2e06c437ec73d0df93c660ff81789e2f19241b644db897e136a78ac3ab027e0c7a789c78f0f8f1f243e34f1185020982787c3af006a042c77283c09e0b244c782896486df0ea41b74f0d839a075c0bc47218e761c82785cf0703f2075c0de4f098572008412c819106e114f62a0853d0d350a7e105829e9e0f07e40bc4f0586fa2782781c64906dd3a663d386cd8f121b32392ce990e493c06053827c9dff07ec77ec3911df10dc61d483709df70ea432483709df306240df46618d3e17043304ef78a2e153a77ac20901060942779c58f0b161442778c887106a025c44a4eef87da145c1e04eed9d063bb44cd832f135d3bb6741889c9dd7082404582548e8b1e243a246eb8f121baa774c5250cde17aa773c3af034e3ad47618ee58e8e1bb639d86ec9dc713e427d86549dc3148429c8ec684671a3c3458233051d3b7e2c187911dbb1ecc3d885989db7160c1d380a704f53b662c1859889b312fc35484d89daf1c743844ed59d8e1aac34d4ed3876e133426583e29da3022c12947298f9e1ca2767c0fb08a10c2e1d2830a9d9b1b1c3a043bf80560efa765c7db0e493b263c686f98faa1be2763c6450c8614423c9c7950f253b1626483a90ca61a6a0e1c5bb01f60ad20e0c1c1039a070a761c2cf01c20432760c51904313afe0358ebd8e161b1e3e886c687770ebc1dd4ebb89fa13dc1fb83de87870ebc1e146bf8e8a1afc75cc7111ce91aee35d87bd0b913ade301814706451d4e3a987cf0e7d085e018820904d6147c10b416982d2057c0f44eb58a3600d41e14eb381c60432758c51d05c6086a757c1f10396135c37f87db0f153ab60868eab8e1e1ba63d586e89d53185430f869a9d4f04cc2f6815b1d4b184c751c6f50f2a1f2a750c647095105ae30d862b0d3505860b0816b0255058607681e902c204aa74fc65106d903b607780ed03d139fe266859108451c6e10882ef1cfd0cee09f833b02f11b0e361871a9d3b1c643a6c7890e993a6e33e859b0fb23a663ed87ac8e931f3c3a946b38d661d2238ec7cf0e391db635d876c9d2f14b41e747a38a9e1ade35b87a29d2b00ac0148e93804a32e2748c7550f861daa38bc7d10e2d1d6635f87588e3f1c5c3e8871e9d1f345c6c182f11b211c563e787149d1b1e44370c7b30dc13a2e0a1814100413a2609e813b00413a1e323818b09513a1617380f105693a0e7418331065a22ba741c9cb06562302740c3e1084a0f8a73fc0f10b620ad273ec1cf03ae06fa73dc5150c1e170a73cc1d103b206fa73ac205042d39ce1068503055e08d2738ce731cea39c273bccd5196e0b3467a4e759cea366c15f8e0a9ce739cc16a82bd05a235fa73ac2c305b235d2738ce711ce739cc16482df1ae539ce6c782c51c0139c66c08dfd059a38b2737c05500b207a21dec3af0779305e7378c17004a00a46544c179cde30bc0178c169cdf009c01680331831) (q (ReplayFast.packedGroup 6 0x40d281cc083013940de11c8a8ca06b08e45485033847229f2818c02907d601141d687470d9e01ac817c0c5052540b61d587470e821b3c38986b700da1e242a7814b05760cc43038349176d40ae3ba879ea05308ec0a74f678ace1032397cf670e5d3dde28c8f770f11409e0148788a04b147416682189d7b3af473a5023898a02bc0e54fff81c20b2c7ff46bd8d7a1c42810c3ab075a407e2a1805d0469407601982d702aa3ffa5a9c501002608d2589c6570b91053e5a98b13006e147c0a782bb20373d741e150198e26086280bc085202b1c4436b809ea02711a4808c05307c1403e0458567081d40160cc9004a01b0e044aa46f58e5e1bd40ac498993120cbc44c500b81b601f2804c3a90756401e07d85bb0571401632b839aa007084c386809c9feb285c19789c89fe30eb41494b6587520eb47b84b4f8b620aca5a3c083013d053e0a78b128e1b1b4c386414f9fe22d1c0a782cd16ca0b145a78b6187523fca53cc3ab02e218a41a4414f829e090c0a78ff1168e0eac5b0851916a600dc3c487110e1e1d143d583c107da29e40bb83490c0e18a47fa500187520e5a7ffc10b1d561e227fec60706913fbe1f5852d008a0f420a7c14f16a53f3e0198b5782162bb67558218829f053c0a5851f006e086438886eb16ae2bb47f7810a9f630f9c2968ef696af053c28f803704321c443a2816f14f23ec41a783e507d22d5c2478b4b8a6e2976290855c869f00dc7e742798a6e0f820a7cb4b07563bb47fe8625029d054e45388a5095a22b20a7cb4b1ffa3fc45a3824708b22bb40308a5d01b622740a7815307520e841d689831342213405380d10db63b2c360834f04f13ff67fe803716a53ff65a58b6507563bb47f88b470b4614743038ff99ff208627fdc7ab0b8d3fc61d483ab05660ac47d085b101be2bb45b282e30066147410c87110e1e1bac3d5810b1fe2052c30383491dda2d2a7fcc5c71fef1eac3874ff596ca168c2e34ff38cde0e5a7f8c3a907560acc2cf85b10b8e2d927f7c3a90756037c07082b1168d3fb61d186390f353fae01b86bf07753dee2dc8f7a9fd318e43314fe78066084a7f2c5d30bc63bca7d3c1f701523e9c26d476183f606fa33ac0a90ee61dbc3b0878b083619d47eb4fe38052147416c8fe180da3af410c4fdf808600ac0368ecd07793f7609986a71fb707d40ac86f10f1e136a254c19509513f6605880b300413f5e0fb84da9fab04cc2f684649fa70a542df82fe9fa31ec433e4fcf8a3e0f027e6c78f0f221f1c3d886130cf616527a0c1f1030212bc7a084d6861b0cbc09885ef0619238e7e68979095e238a7e6c4ad096623727e5c14708e93d860fa8f609f9312b44444fc78c6e3b0a7e2c5ed0c2103d607c80f503d13f0e0df8ef9030e09927e0c3a9031207a27dfc18906e1056e033815a9ebf3d7c7d280209f7b1aa431b84ad0cc53eee114828e9f733c9c2e14fb78aba091a7dac1b701d93ece15d8fa11ce13e4e7c983c09e6b15bc131435387223cd20c1c64103061cd41a94fb182e205bc1234faf83fa3be27bfc79b1efd3dd605481ef1eea3a340674fad8d5207dc7c447038226047c01046fb8e06033a0d6c6fb03593eae02182269f5300e403e4fa788321d843c84fa5830a045c0dd4fa38f6a16627d0c0f105613e7e228845a9f3b07cc7c44ec38d463b0a7cdc19309553e6600a812a9ed307bc740c0971d011d7e7b4875e8ecb1c043b24f978de21bfa7cac6d90e8d3e4e2a78f918d6e1d027c7c0391d620082390c72109ad3e363b8878e9f173d6c1e04f898b0202a47404f878ede1e2c26d4f858e4a16627c1c185030e00820adc13102b51c0e37087029e6b062477d415d89b63cd40ae4f818eba3dfe3d685989efb17ec34d4f7b8b6a1a6a7bcc58704f53dde2a786b70e15194632883709eeb12cc35184d69ee705fc31c83529ee315bc1304f6f8c8e3d2a7b6c24b06a53dae3ce8f698ee2119a7b3c79309b53d9678085989ec716042cc4f6189b63cd40ad4f5f824a06ea7aec2191eb71c4c3a34f599d1a136a7abc1df02f13d5674583249ea702bc20d4f4389661362254c653095113660f8809709b23d0c3c881c70dc2033a7a8c3c70be204e42334f3f827e0c8a3ebc5811e7d1bf637e87d69e9f0ab418f4f4d827e0c927a5c18b09553d262a183e09e8f18dc2514f4383e23d0a7a2c1f9023606ea777c6390fb2160c12587ad1d961cd4777827a8b3b065432984aa8b2f167433a85969e8713647a0cec903653cfe05484189e7b1b840684f3b8c8e12aa788c581078e106a784c6b10e7d3c0677084da9ddf071c1a94ee789ae3b863c987b48dcb1b9406846fb81a61b8437d4ed18eda1d0a761c4d70cc61c863de878c8e0f1c843834ec18f361e2a758c04d009e07a2757c6bd0e093a5e0e5879e9d03033c2cc86e58dca1eda3f1c51b1e5513d63d584f48fc302a406847978e6e1e5a3efc0fb0b760ada3eec2111e111f6e25f8eae8fb31a8476c47d580563bba3e9c20d1e211f461d38f008f9f083477043bf875e0efa3e4c0351dcd1f0e2b38ed08f670ec474b479580663ac23c4c2051d811df601a8ec284270814109427b874e09ea12ac20904a9095e104825684a708241294411876610421e8c3b107a10c361d2830c844f081c1134223840e088a112c207044909f61d3827c84f30e9c13c440d8766) (ReplayFast.packedGroup 6 0x415629b83dea01709bc805503d8a12099281dc44300060f4281ac2df04de086a814c56f09520992810c6470949406e1408f34a033146473a500b85ba0694756821a81030ed407480810d6140260ba816703d14016297804304493fce29683eb008a0f3a7d7c52f1f553e8e38b86b49da31bb40854af58c063f2a568c03704352a8e1c88fae8e7700bc0148c2287333b441e140879552022456280370a3e0e6455a8aa3157e021c16580e104361c44375873b02190e665628aa901120e6457a851f006e2b4276cc51f172b00dc10c4ad180a22ad45518abb01c20b2c18282190e121ca414f85a908a62b421cccaa9158a147c01b8089156a2a8c07082cb172a2b845768398972b168c16580e117292bd657a8bf38a3e2f4e01b901a97231c443a283c295eb2e4457a82e3173d0e6617983a907560434085819902960e642ec8348979f0ea41798ff2972b00cc28e821907521c4438786eb0f56043480285c897230b341658b0e956303ac5584ad78a3e00dc73a46bf8d7e0f0a558c5a90889021e1348b651561011e1038087008e0022361c6c30e8d294e35886e68d1f1a3c34386708e7706a456b414f82aa053a38dc7150449053e1f68f0e81132aa4044851f158902267f8871b15460224562814f00a200dc06282d704321c443668a9115ba09145364089958a00dc38d814f2012294c5688aa3157602242518ae081130b8c04444a387520eac2d882e90565022610c85a101c60ed4028820707421c24388870f0ece1bac3d58443088a3acc08585c70b9217b40998637096206040f6869f0c263a9c3e580430e76072c358808909452a46021815500d11c6e38d8ac4849f088412787988e370eac1d48fa1057600dc38d87c1a0321f0238dc3ab07523e8417582bb177e167c38d8ae1157e172432e8ad6829f0ea41d58ac5006e053c38d8bbf1f42167c15d82e70f121c3c3d58ae1157629e630785c6829f2a8c5628037029e1e2438887451d6a00dc3c487110e8a1bac1d7900907520eac5688ae101c616c43ea83c102160ae453683e50296298600780152015053e80483a907560aec15985b108b501460a78a9120b61464028802914c229e481d82bb0f121c443a28bf3158929e65308ed9156929865308a9100a200a476c905b0a32053c5e98b9507da0efc81d874705761c4c3c44a61810a0ecc54880510052018476c905b0a320814814814f20420e8453c87890e121c4438586b30d9a1d1435b8bf3171a2f3c53090551722402429683d1079e2e24358806b0a9a153c5ec81370b02105c0f980e90d4a072c7d14051829e0eac1d6903d206a41845df8503046a014482e5061952200cc01b8afca06f125c2075035829e40f481d82bb1522416c3c487110e8a14648109035206d40f676c903d029d417e0628ff0a06701ac74c854c9db3053c82f906320c2053c76c8a9104d640ca831ca9120be053c76c906520b614648318bf2a0cb2b141358b72a0bf417c548905b0a3208140a79021074241940308e750e121c4438586b30d9a1d1435b8bf314c22f3c562905517220ec42968b8920920f44035854f03e604cc35880c701ce03ac38087771fa9419682f8a9120b6146473a905f1522416c28c814f20421c443a29035206e053a81ad0350781418e3a38713029e417c548905b0a3240a453c8788a0c308e4536505f829e08e482eca91005200dc546505b829e08e482e902915ba416c5489029029e09ac76c8b7ca0bb40a4751505ba0522a4454d80291cea40a4388874517c62fce548802917e60f02548c14f04722a4453a80251551416682c802b004a2b1282cca8d006229b282bc52d0a9941565468045179d2a465488b2497232a341f58bce952340a459e8517029e408411c8a9107821d0435b87470d9e08dc5948a75163a3ec45c4860f02aa2e445a04bf3a052053c81083ed07d22fca829c0e30215414601b802b14e9413e4e1832f13e14136312855ca09703840718b1920122cca824c08517a5411e16c82189dd700ac1e08ecd00d51d363a687048e0f159c3838eeaa06300ac3a387410d9e1adc036832f1ded40b6197894e95230f9c1f68a909db30ea41d583ad16a709845a9825e9d473a8c28c851716493a8e5f1851f1679304e1808bbf05f52fde07586b0977f0ea41d58bb781e20ae25d1c03902de0ffc03e4b9b82663f1475181588fa33b6439287d0972311645734b89808a01b25c2cb6516f92da628485ea94f30ea415d903b14f22c945c69047058a2f9c7f98bba94f30aec81d902107562da459e8b2916320f9c5c28b1d047a29d4015804514f22d042d182c91642400432b83c10e8e1d0c36787ab00da170c5b0c14b1ff929e65b482bb20762c645c28b1d14f22b9c1638b6116412e1615d83a905860af45a08ff316412da615d8b8516d20b1415f8b891736400401b902117212e6e01b90210cde2e465e48bbf17460f9c1e09031047a2a225c4c03720422fdc6098bb70a5a0f9c11e8a9f008a40b41e04b69a07640845cf8b9117362da401b90491ce92da61d48b6516d209a47f98b88a0930f9c7c54b85857640ec16682d9046e2e12823cb25059a2e32822c6b71f61410e01b90419f16086281fc04502aa01b281ec239150140ee1d483ab075a0acc1588503002a08d25a7c3a907562f9c5a78b8c97230ea41d58b91169e2fda81ac3e707da))) (q (q (ReplayFast.packedGroup 6 0xb3c3be80e10b8e07b40cd829f115612cc2e448ab898e132c25e84c9099a28ec51a81391faa02ac37fc7710dfd22a66078105182a146c1e187430b421cfc3b3843f088a038c58680df02661e143a38713029622a4030803911560aec83a812b03324182454c51b07861d1c38988a91157086459f48a9953a146c1e1873f0ece168422280e301d2037c0028105087e04cc3a187850e8e1b6453484c7097a132426690751152196c2e088ab0916290c51b81f50966056437786c115be02a404d48ab85762c34082814b098e132c26484cd1fb612dc512819907d204ac5fa800b07b922a63c287ab0a3612d47ee85c28fdf181c24946d580a63b4a35dc6bb0e85041656f86d5020a114c605410588b2303c6018497020a07747a28be5006202141d98acb099613242668b0d034e038c24687ef123e041c48b86e7078e1ac45fa803d07b91b566078c151806021446588ab119e2c340d3809f0daa1b5c3748711020e001c45448cf919622ac60a810517ca146c1e187470e262cfc10d82d902e22ed2465c03117c922ae60a8105099613244558be50a360f0c3a187ab1196302c1dc8ecf173a048408d85a3167e09bc1668bcb0b92195c1cf48cb982a2f9428d83c30e8e1b3c39f87670e92300c04281051596168424b840b088a2ac406f8b9d024205c40b7848d153a22b45fa83c7171122b60f184cb0d26133479083db064a140c15a48ab961a069c59f851d05c62bb408748a98f2a2cfa453c3c31eb62b42452ced10e8d21fe0d38c0e815b118422f8417082a3a5a055c0ab015a1ac231ccf270785041626381d503ba13246078639110206ec22c81048c1715bc2bc41538b6218a42f54105981e18e460a810502a6182c56f8b3f059a2e7443f826b16fe223e1ab839690ff303c43f84c7111e12b4448488f8992223a43fcc0f099218e40828153182a233c59f82cd173a21dc605887b892e300a305cc0f0c7204140a98c1517960b7c59f4105820a2c3460784c7099218e40938880820b305460784c7099218e444081990c1607540ee80ff037a21ec15d82e5173a2cfc07080330a3a2bb4082487b981e18e460a815305c62cfa0a9c4c70992054a31ccb3f10fe19bc31c8b0d10f63054171889c90ef132c2648ace8c7321fc3378c1515be21ec43f8639167e303c2638877114a12bc45388a91121229626488a51152223a43bc87910ee22a6166826b173a2dfc44dc35707291afe01b86be8c732cfc31c8b9d10fe21ec44e82cd0cde305231cc87f15be0e4443d86570c163e84078830306220adc5b1859f0b62305459f851d005e18e430385c30f7e1d141e18be48c7300bc30584c70996124c1f28be50c72090454e487f90fe1a3434284590ce121fe43d868d0d0a19c44568bcb161a0b7459f487b8c161a34342887b0bce19c243dc2bb0cae0b9433782f1173a30545868b3f01c2168c28e803302163c8c2e4460b981e1a3434286930992232c31888d30ce2226c1c988a90c16233425788868c17303c5da86851196234c346889b0ce20e4c454838f182a29a426486a70c1622ec25e84cd095e21fc43d86411d362212454c4c71179228611885109137232c346868511a619c43498631182a2ed46078a69098e41d4455860b114e1a9c25e84c9099a229445084af10f20e4444d88a90c823a6e2c08e9a91a7303c263907d099222ea465cc0f098e132483d88ad20fe179c440c88111a6232c25988ce91a712bc25888d2a0ff41ec4568c0f03aa077483f8127037941fe26483931176131c83ec8bd095a230a456cc0f098e07540ee84c9114e229425684af115a21e422c866f037941ee5da8b3f05ae41e622c8b0c9ef302bc7bc5077959e116a83ac2d9167d41c61fd9068a0db00dc59f506b9dca041a833c6d30d913e76770859a95972b2c60784c70996280c26581dd099228042578f4512152b2e26588b895871d1c3678f9d17112ae656f906b0a2e2b2c5619067154e00d41e087470dda2ae456d81a9021a0b745564ab98996132406f80e301c22b5455c85bb08a1419e56f8acb158641ac28b845908aa2b6c5728ad50cba168483683c10e861eac2e482df15592b3e1dc8ece959741b4835851707821cfc3a387410ece1c4c35b90670c0e2b2c8388aa7159e2b94556907385c60862567cee90b5e16c456d8ad515722ac424b8acea0e30aec10c8aac959741ac836851707821d0435b906708b22b94565860f05e22af2565d06b20da145c1e087410d6e419c26586070e8e1b3c838845915ca1834389873f0e2a1334556821905b22af4839824114de3e745658f21155e3ebc18183489f3b1d0435b87470d9e1cfc359852d1fe601142a68f9d00d541ce26384cb20d6145c1e087410d6e419c30387470d9e41c4249907307fe29ba839c4cb099a2e247ef906fa0de2b2a838c4cb099a052c0b78a6f171201b4565804320df3c84557506d806e2ab2835c4cb099a0f941f683e714de2b2c834c05307b9419e28b84cb099a3ec45658f21155e14bc2a783e507da0f740298a6e9f93194c0ca83708c73010c03686c50d9e1c543a3822709c20f022d3c5a70c720a827a4c05d1e91220e1c78f02910322047e48882a0c70cfc19240d989be036421b5061897212dc32d8f60a0bb012c1125037810a40da618cc31059a0b3c6174c3198620b8c61f505b89de111275cc6d71d71) (ReplayFast.packedGroup 6 0x1b040048bed00863c845ad46738b0a18f4018851707861d0c3d584ef095a170c304860d0f361e7c3c58705038a136a294c09f015a301c37980070062041428b83c30e7e1d9c35984f109de0ebc294863d0cb22fb41f386730dde10ec360839d8156020c2c2839c8e0b1d8c20c46f78dee1ea2377c4ef09ce40ea360c43b079a1ac2339c65917da1dec5ad865b87fe05bc34284c709961a4c249823d0c61196626584cd20e114a60b780610062145c1e187430f0a1eac3a386d90e7e1d9c26384c9099a10fc222800501be04dc2948a35118e07d40ab83ff0dde1bc450f876f0f1e0f9c26d867308cd02b6379809f000e00c4082851707861cfc3b3871509de139c34284c7099607540ee8693010a159c24b868d087e111400180df015a2e0c5d08b450cb22a8401c816f07fe124c31882e7047a04ac5b381bf044e0d5c18182b08cb31d0435b87470e261b3c018851707da1d643c4854d0cb201b43528331173502b6277809f0de6001c01881050a2e0f0c39f8767092e1114074843f026e037c0018749010a102c34685670e821adc3a187850f561d1c36c855f09ce02b433e86c10b86171c32e82d90e0a1d645418a8b14fe196c1ab800d04c91d6628b8a688e0b04143428693099205c42468631150e0fb451346c18a2e0f0c3a187850e8e1c4c367860f0d82052c0b88a8707da01b2360c60d0c1e181c26384cb092610cc36084b50b821e22360c3e5097a13247ee8833015207dc26d806d0f16293c360467d810a14a626384cb00c200e40b785290cb7170c2e3865b057604ac0cc809b096e02a40fb8f5901a102b6277809f0de6001c01881050a2e0f0c39f8767092e1114074843f026e037c3a4808508161d0c3c287ab0e8e1b6425e80ad007205bc33e85c30b8e196c15d812b0332026c25b80a903ee136c3c58a570d8119f60b784c7099614a63038a3a815b027c37980070062041428b83c30e821adc26384cb015a29dc1f6867d0c0e183c29484928cfb139c2a740ad813e1bcc0038031020a145c1e1873f0ece1d0435b84e707ca02b42a7452982e22c7a056c1050c1a18242778a57015a29da003c455020a131c2658bd717d62f7428a85a10a52181c3078bab02e2124c1ff8769000e19f45934007892e0ecc81b87570eb21db4382800708891da626584cd0a5e14b4383cb551e422f4233ec4bd14be158408286090c1a158c33e87b109ce00bc1f285a10a2a2a3c05687690d6e16642a640ad8ac212f42b1879f0eea1e4c1f28497010a131c26484cd087e1114001813701d2119c32c84db015a28d232cc1a301921dfc04d452997d611545ee85a1020a145452f84bd0e0e22b45c78b27040a14a4273856716ea19643d187ba8cb3170c2e386570cba0aec4478bbc8a53125c2d08515076640dc3ab87590f561db438285c3087e1114294852b0a5a196432d81371ed522b62d0868d0ece1ee42e382cd164d1c1e5f5845517ba125c2d081050a2a0214342869307ca22b43188a3717a20fac2968a8f047a2d54103804b0e0e2e3c35c802f164d1c1e11e8b55040e00e40b881d503ba03c4173812b037e1c1c1a082b08e0f0ecc1a5835716ea2c9c1358706946f11545ee80850996133479083db07ba2d54281803d00a6081c54780250d722e3c1a08e848d730ecc34680eb0d7122b61f284c7099613242668a37147a124c1e38121022605c45e889af175622b41618b8e893b127424d8e96923f132c2668b671e422fe2467c0f1056d1bce379845518111bce04f81051822233c5f0851507861d0435b85690de6181c245891f153229a61f6854e923f131c26680db086d1bce04f81051822233c5f0851507861d0435b84c7099629a43078bb102e2124c1ff84c70996027c0828c11119e2f8428a83c30e821adc534860f176205c4249860d123e0fcc082809f182214542b48c0117c20f0c3a086b70a9a2a643a386cf0e7e1acc5f880451fe60f4420a84611dd601b406481591dba1bca534c10517c2247c2b485150a9d28ee1ff8492923f131c26583e507da124c0b78a98919f00c45f0456989961334297852d16be3c845f8439d88321d8c2b4409f820a07540ee845916162c1c0dd8085119e247c580851700620f0c39f87470db2027c0d5839d15f5247e15d8aeb0a3200bc46e87110e8a0f0c58048dd8a3200bc10d48cf88b2233a469c48b086d233e4678afb04de2baa467c5250cde2bac135860b15e51a3624b8ab0873b19bc3b38749073a1a345848497206e2ac42b38af706ae2bca346c66f0a4a1a3426581dd09920ee4767860b06e512862d880f105de0ada082c4a115be041459f826f04d62f2c5bf88cb8ade22a6292887f8cde15e2250c10520f221fc45484a103aa077426481bb11b922a622c810490ff21fc56f487b8a3e2b42250c10508a61284605477fa0ce01aa3bdc04b0a620f3a082c10517c91ae63b686b8820b41b408247378872116a2d3cf130c25041608288a9094321ec60741059152305428d83c30e861eac39f87290e8e041453484cb097a132460583b91d9e2e7402384551619011e2d186ed0a360ebc167877d01c217242e381ed0302169c150829f096212841c081310ef61dfc39687370e020c340238f729153305428d83c30e861eac3a386ed0e7e1ca41d7810514d2132c26488a918160ee47678b9d0416168c6078455161a)) (q (ReplayFast.packedGroup 6 0x39607180e101ce1c142dd80e4815b2d641db81010cfa00a428c82190e1e1eac3888745098e132c80e8b570cb6052c11e83e50926181c314891f015a171a11ec3c116a9053e15d82e305ba0b5c165891f0cb603942d886291dd2132c26686c08203196437940e78996132406f80e308a21c12056c4cb099216842d187051d9e0392020c03320e500fe2a385270a5e14b401f867d0daa010427780ad0cb6152422c891e815b1b5439b40418a5e14b401f867d029e2d6407382d7047a196a01fc52d0a5e151c31e852d0a5e02b448f876907da00ac0a7877f0a56138427484bd059e0f0439f87470ece1bb436780e510ee1c1401f80e30886041c2228181008100fe297852d015a247c0a782cf01ca21dc382876907da00ac27083c10e7e1d9c2748101088a0544296852f0ed202b448f814f020200fc3bf814d097a14ac27483ed005613841e0873f0ece0b3c07288770e0a110c23387770e0212642b440e589961334339403f87da00ac27083c10e7e13ac276803f0d62028c77540ad8a5a14bc3b483ed005613842748459015a114c1e085690e0a1cfc0718767088a125c072404180de01b40f78041007e1bfc2334549829e0b64073414f8ed21dd401a84e1029e14b42978549123e18a43ce83c10e8e1c4c377479d8a5a14bc0a783ed009219f22a4c775006a1524073477f899613345318f2114b5152627085488eeb14b429784e10a8e13bc0738459006e247c2a4d04109c213a42a48ff88ecb00cc0854737847a2d62360cbc11e422d42339cb931e422d220a7c52f0a5a196c36088770ce619f437b870501c6053a382c4cb099a2d747908bee8def151c26846738ce602b437b84e10ed22e4437b84e10ddf0864073467382de19ca360c6ef015a1b0437bc03301cd1b0636080e6829f13840a787688d831bbc056852f0a5a196c27085270996133410c87110d9a1bdc790865914f6055436046f78a5e14b432d86ef015a2e4c07086f7203a19f237bc52f0a5a1bce11c8b588ddf14bc296854701fe18f6002863c8d83132c26683db1da60f9401e806c8cfb132c2668a931e4229ea339c4590a8e039c297852d0cb613842748685098e132c349891f0c62183c24983e50ed200dc795465b899613345d68f21169918f626584cd20dd183627d85788b0b1c5436245638b9200dc79440e78996133407345298996133483444f180863f82268c00509a113be0028aa6882f105c49444d195722b2224ecf911ded126e1928fa088c700640954417948a12bc5244415852608dc147440f81e204aa1e6c0eb05410e761f683be83470fb4818419f89d2171a09bc2f1073d03a62b7826481cf14bc296809f962a3c845954049898e132c1ff800782ee124a002c105099607540ee84bd099a027c0028b0b160e29540dd8b110766021428a8b0100620f0c39f87470e821c543a486cf0db21adc0568007081e13c42b0856300922c0c790865915de29cc02183ed0ce61ac477b806d044e04d4304860f0c1a1bdc0ac404996222c2c580851500620f0c39f8749010a07540ee81bb000e103c2b1856109e2102c05686b30766132c26483e7082e1cdc02483d1144201141ff8a7280930f9c28a803107861cfc1e686b1026e02b428a803107861d0435b87430f0a295426584bd09922c241dc8ecf15ee039c02485ed1ded012623287770ee21c043ce81a309a212da003c0ad0a2a00c41e187430f561cfc35983b314aa132c25e84c9092e126c58483b91d9e2bdc10585a3000e182430687990ac2100c3cf877501d2118c23283e700920f3a074c4c70996133451984af123902b626584cd0a5e14b45778f211605001e2d185c7059a2baa002c6f3013e041422a8007075e145c0188005015a2ff460385a107861cfc0728799040a2cc2072c4cb099a14bc2968b5b1e422fb2056c031020a145c1d78455099612f42668085033e299c60680e507da1f54056873f0e8e1d0435987150e921b3c36c86b7081e1034339849b01d22fbc7908b5d0a5e010c7d782251fbe153c2a685ef0b0604c4306849c81d314b4022841501d1067e01890370ea60f0a072c1050a2e115426384cb152e05bc32c83c317de1d0435b83ff0926181c7d840058de6027c0038031020a145c1d7845509ce00145fe8c0d010a15842b183c30e7e1d1c3a186d90f561e140728a970cb22fbc1f3819f0096196c5ae419f88aa19645f786b317fa021460684f109de1ac43d980df080619f2072c0310a2e0f0c3a086b70e8e1b3c39f86b308aa299c26384bd099a0fb407280c5086e0fcc5f7804501d30f442a7806d0c1218348158fd481cb02b4018851707861d1c36c867307da1d0435b8a67097a026c0cf87591dd6182430680411d2d02b61f68517007e1bba002c4ef0de6027c0038031020a145c25e83c30e7e1d1c35987670db202b45328c070a522a541f6839d088a001400180e501d218f42c286730d821bbe0638eea8d831d9420c46738062068c064809a8c7b13242668ff30e0a287a1cec3ed14ca00c428b83c30e821adc39f87150d66139c26584bd099a18f424c839d1fe62fb47908b5b00863ebc1128fdf0a9e3bac2a685ef0b0604c430680c701923a5a1cec63d07da2994018851707861cfc3b386b30e8e13c41d784bd0ce61bbc21d839d0d811bbe26384cb0dde288c382c3f317d91b0626584cd0876) (ReplayFast.packedGroup 6 0x18fe04781e88c7704e43ed45a583ae0c8a27ac13113a509fe25f8a4f0b4908862f783a7015e1e8c39387cb0f3e09fc51086110c7618fc110851509e906c631b84b1030206c23edc4af03021f6a6bcc57104c11e5e027814886a307c40bf8b910f2e0d4237ec5d50b79198628185090b2506c60d886fd0cc134d60c882629a671a2c34882af1a3334641934d1d8a16164a68cc1d706e5329e22584a4993b15ac2bc4c31841a08441904c158d161a0c3384c0f8a6615722a6c58d0a99302e1c388d8980f0ce411482a70641300e8168964877308441dc85bb0a212ff6153832297eb36ac1f48da48ebf02a43af44d583e220e20d9c1b309a92fbe046826297db075c23a4aed83ea04c45764be5815e1d7e09c875e8e431c847f446778b8219da3afc3c70be21d7a5e5c88d066224f22efc3450bbd2f061ab8260976b1a9c26d40c3803200540614aed9e6e1352553c147064d119609c846489af3c6c26b46738ce62a9c5da8db483673b240d94a8b95da2a2a33bc65f0cee18422cac54b0b292ed616782e31af91d7e3af841a973b0ce41804b9b83ea2d325cbc1d7064d0c2e098830a8d6b1b1c35a472f8d4e1cba5cac3c7172717b4233472f83ea1cba5c8c6a909b5134e35484d2954f19cc68e467d8cfa2a9a5c5cfd5140513d627a85c896ff152c5a64b758392106a397c72f06192d8e1c1891096bb0fb41f58d9c96b714b47bb4b59806e0f0a154c2fd05520e6a076c0ed02912d5e5098595138d2d461b181e8969b1aa47ce84da96933e5c0ac4b3f81ee07a23cdc0290f360fac0228ebe961b051c192471b8e361c22585c01500f92c1e298905c94f303dc53c4af3805e3ae481c4aed986230ec1658c6c95bf0d5c17e4ad585c613b2568cef71f220eea565c35707352ae642b832d10992ac61fe8436955f22fc1988a16954f36b468c82cf1af12a7635385a6952b06541b9406f9d9a01ba0adc5ef1d4a056a545cc31189d29fe64e8ca707ce325a53dc05b08e20f8253cc359056d29a635381f509b5297e52f896494cb360c5328c408e3f1c7c112487f801a21fa533c0451dd529961f48d848bbf1a0c34885df0aae18c22cac6a50b29298e1ae826494bf0cb44a74a5b878e119a52bc0f105692956076812a94a73a6403548d3890e234a527c6411d81291624f8942947b010c7754a3b81ea114251bc1210601169e2d384da946b08a41924a2384521e52510c5ef0c25287e76683be92533c4c26d45958bde1654309891d8f8e1eba463c745073922b64aa837b12cd22ae04286b8914f294c086487f802601f22c2c02b07da010c802858500d520ce0998f608fdf014c1ef42a18b46038415047d581c213a231ec0290c791ae610586b882bb07d40ae47d18a2a29e23e6c4ad1f8d1f160198ffe8f87160c3e8415b83e6056a3ddc37f1ddd1bfe29986fe8b4b07c42d244438066110a06cc3ff01b11ea601883c28f470e9c811479d87123d0a36ac1430da916be30185ae8f3700a480c4795827e418a39dc0370e751e0e10487c28eff08143ca477789923a1a023c04716c51dd61cb839f03120dca1cec517073913b628f84ec8ed3145c5ca47378a6614d434d430b8bde0c2a383c05b07b91c160eb81cf03751bfe2b585210a211bce29d83de8ddf015c0f446d5845e0c92360c52f044919f633e82cd0596354233ecd3305c63862339c6731c3e0b8c69a4673859a0b2c6ac463d9d7a01a22f5cf7b056d16be2298fca8b4b12bc26b4569892e1a3425c87830ed515362c485108a931a842cc452b8152160420d44ed806e229a0d9c1f1036513ae3538fc489d3168c14f44bd898e13245128917096628a224fc6a703ea3e1c7ea449985c60b3c58d445f85d20ad20cdc0e301c22e5a0a9c4cb099216bc22840498a8e13440248525164e14642298bdd01c600cc564900b177a19bc0cd823d05760b5c1658bab02a62e3a1e8c5b10bd508f60198ead0431066e0d38be082a33b9408640498a8e1344024823d013e0f9c28b803f006a038c1e087470e821bb438986b70886153c0a88107066204320a8caad034e2cea024c23d013e0f9c28b8547009200dc0cd8abd000a038c1e0900b0e8e2e94389821711962dba0a6c56f10fd01265568b1f013e0f9c01f85170a8e001401683c10e821adc2a7854d0d4a181c3a386cf0e7e1d9c359823d01c616fc25e8a57009229dc0228ff317120f447758581029a054422f8fc501521f143e687010f36127c2d28444847b114c0238ad5047a151c002802d013e0f9c28b83c10e8e1c4c0168b3508870b5c10c423d846e2eba0cdc237008d053e59d81a9164504060808b1b05ba2e2a080c2cb058e2c8a023c547008e0014557404796be027c5aa83e70202145c1e0873f0ece1d240238b5d029e2abc5ad849720b640da023cb5503360f9404f83b10a2e04041e087430f561d1c376873f0e52132c26483b91d9e2d241058439029e296c25e845316be2d9c16785a3008d066e04f8b550a2e04041f38b55099613241dc8ecf1692053c263845316ce0b3c2d18f0f1e56052c3f7414f8996132407180e116ba2b3c5a44101806e2c52073c2050f2a3b5c3e140ad804e40fa04fc0ad013d011e3be8f2b1e1e172414f819b0342011c25988aa813f132c266809e815b151c056863c81cb132c2668706815b0394080867d029e407405682370cb5)))) (q (q (ReplayFast.packedGroup 6 0xb9c15845dd8b0e2f92270c3bb1e4e1f4214fc52f060a153c3d087150e52089c001829e8413082404186b0829b2cec5f08adb005e053428f8e750e221d143d4414d840a17745f083af006e147c35d871f1532300456d814d000a021427083bf1e12010c084823b16bd1c7e266871f17e2132c838471f8bba1c7c084804b020a00fc35d8be10a3e0d3c6b4873f0e821c5435b82270a9e0cb41208bb08e3f2b6c0a6c5dd0a4609ac1378b7b029a2f1a35dcbe107ca1aec54c852917e20f9c12281048d770f9426584cd07da0fa4082907317e117762ee8b7b04d62b6a2eecc110a3a177401982e315b62f847ae87a88bbb304438f81050ade147438d865715b62f842ee82d904862ec22eec5dd0d761ea25ccc7a91e4e3bba3e0c51d0f823bba38fc547000a2b6a38dc5210af1138607180e109c117762d185a109c32e6443b8c0884a7177427184e10e3e094a2eece750bba1c24273871d04a5177638d8e748b9f17742e78510a0eb0eb42c7869aa0e714dc1ed418f8326063a5edd04117b541be0ca865306dd063e0c7802082b70cbc0ad44758a6e11d2325c64b0c9e1442836cfc514b9419e28d87a88bf714d42fd8510a027069c3ab84118f0a12da1fdc3fb2025022e26284c10116159c2085063807205bc03e5061a0ba2f6a50ec4c5098612fc50e84851465416e26284c120b50a762d182cd053941762d084c1098610fa82dc0850815410e0d384b6a083130426180e3088140fe20587490f013eae2d4829e9cdf009403541a38a5e010c39f81a30e2a3eaa233cb911f1a119a6f6c3ab0bf21a6a6f4c05d208117de2fb86309a6339bc11a4cd9a07e0b8c1668d30988f37a46f683eb18b92fd665e82cd19b12d766238b5d17e941062a183de988f313462283e7188d40fe68b82cf1aed16de7bd82b28b5b16dc2d9869a8b5716b42d5869aa06319241b9502d822e049478f45f38bea17cc2884b9382662e4a7ebc6a91fad40ae0fd81baa0470e347df501d87b6303c805c53f0d35400e05787269fff1cdc2ae4ff9841a0a3a087c237021d015e02b83dc9fd7160c37e4fe98b0609f439286fc8e4f160c2cc872504f91bf635286fc8b371604352854b0b361ebc3da87710e4d3f8609f8178990b391c72c83ed19093f2e122824302f13ede106850709fe3eda393c7630e4d3f1e4ac89a3070a27ca7e2c4f70a0215e27cec5810ebd3e1e2b68578821f08e40bc410980920412000c10f0002042235ec6bd042529261db8f8694831aa43518a18924b290452484b112492a460138a909d0f1a9c7434eb983e63ae26c2c6a51b09301e2fe8c0686170cbc1854f538b0e3d4a586c60316193e5e3278f4a95870fac5614f8b8bce0c02379c41d0de53e1e29d85109ee7023c1b180f7032d3dae02986f29ecf14cc2c94f619b3233cc1358de49eb712bc4f54d698a3e410a6adccb304da356a665cd6904d209bc66540e784d6039a4e8c13102662742773c6a91dce16627acc2a31e2d3d1628c83eb008a3afa616c53b083a164a612cc2507ce30b2617cc2f189539b61f683e91cd93d0e23d83da9e6f09fc4f64f2b81163d9a6b4cd6904da32e2661c26f04d2330a60dc269183530be6278c45183230bc3e48c3e987b09b461e4f2990f6147c01b8f8a9e47146c6da4f1b808601146b04f138b461722777c5a10b9118f6021863c9dc3010c75fc0291d7e0862037c3bf005601ba76ec08304d6400a527ca4f121d3b4e483895906fa275a768cc03111906ce0f881b29d9f0ff41234a4f93ba0df44b049e5865e27124e9c18102fe27924dcc9b9149d208e1258f788dfb152c2cd45958d161a4437e45058a3e3faa269c4d31dc2165a110c56b0d321a2c34b86830522036c2148435086619842828e6b0b261bfc29e853b0b2a208c1108343048d208e1c98761038239f40c381850246347401045958d061a441a28ec884431bfc2bb82470af6208c194833913a616544dc86a71eca0882680c3e91a012ff610682469047230450b8a13103f07d413f42219fea179c1108c14874f049c180427f8d523d92110c6a703ea12fc1c7865705761a2c2bd899313922084411881f12c624444ef83a70bde04c40bf824b04fe08845068bfd13f5274e2bd89d28b2b22fc45a8595115d3b262ed8630994f14bc7bb4bfd994e1532450c3391862051c5868bfd11412bce1358af29a6b3c5c69a8f029d831a2c0c68b3f06e524a629283d089d71a9c49484ea9d13075c0ef80911d113af60258226870f049c0e0437b86f20dec48a41b1870e06c275cc1ed10712436256890c9d5b34e46fe82cb1b01169e35385ed0b4d3a5e74b88b49d4b2134433833110612ae655c88668b4b0a8c2d2836e90af219c418832f10ad3a6e1eb805e9d333af40364e978662268a1e6c5a3079906ce0bf81b29d0f1a7c50a472189661c8259fc6990d2e03cc59f4e6b8a0e14342c94dad8e2a3eba6cec5b1056936163538a109a3b02cc02f49b983e207d443e49b5937226dc25689b4955f2abc4d64c0f8a760f6a4cfc4f7133d2dd600b8013001608bc745805e96af38b469c82cf1bf9283e48a84af141d273e0998131139d293e45e81ed121d28862908c0e93a728444f6854b16ad267e27c85928fb717b44cf45058a0a34723e5ce6b07d2399a3d1c0f706b20ac23cfc05707bd1c9e2f683c716ea119a2b8c57104c5) (q (ReplayFast.packedGroup 6 0x6e600e81b89dbb00748164ed5803a3e0a2f9c01d0be53b2600e8f549d13007474448a1803a22825bac01d16e9153600e854c8dff007437f4ec7803a3f9275ec01d1fb11c0e00e87029d5f00747af4e8b803a3bca73fc01d1f1d1f7600e87dc8f9f00743e74e63803a3b5272ec01d1d8d38ee00e8e8a804300740104511803a1442386c0310e1a0f0219ec211041a0cf44024bc780620ef240ac1db10291c860f8872096770dd45e3492f80ba2cea156c18d055924b607b892e904300bc49642a58a3e0a9240dc5190885087e0a0821e90230e3c7ac46bb81e21aea34fc01d04e6093c78f46778d3e19da390c6a30e41200e0178edc82b329a419781590f1d1fde1278273052610d43fb47fd818a1ff23fbc7f71022084410784ff1e2e093c12588029023202440d824f1042160c354842910223e147bc4809849e1ff613982928fd70b346f347e9903607d43f447e580622d1a127c80910361ff414887fd049e20843f287eb102114ae295875d0f5a3d8a413d0310729205e09381ba901310d43fe84890fca2024410824f102202a42c087e903e6019c3f086db0dc61d743da8f110dfa205c2408826901310c44044e0783be0a3a127c0c10b22093a27fc4ff0a1a15e252dce5d1b2e0b34703465f8d42197a517c21102420bf23b7c58b051d18460fe81ba883706241cb81c086170f1c3ae876f083619ec52d42ad855a0dca0acc5ef02621bc439687c702b20c2c30880ff1fa5289630b86210d3524665178919096228925d8cf4917623d322fac5f50a8937ce01a80e320d60f026efc1f103de218a628cc511b860fa46e04c89991231fc1f58e4a99130fa41f38c889b9b146c1e04d5b8d523f6a66cc3eb1c5d31ce63983e718f5330e1f483ed1c753296211843699371aac76447318e621c2a60dc3ed1be530461c681fb1df130262fc8324980300ac2854bf58d1219c235ac6b500d9056e352854b02b52fc66618d5a8877324c64d83e719490f2e1e5843b1d5d2f9e2198492972b37341668df895fb08d412340cb8db6032a50fc067015207cc0998b951e7a1dca05bc0b7084520ae1e38f52904b1cfc069481d9b1e377c1358ce8902b077434d4399806e147c1cc868c900b17e419047ff8e2a0eda3fdc7490e7e1ea21b5c18906d51afe28f86be8ff30ad418182268fdb0a8c190831f0d121fe20d1c1a30739161e28d8eea8a17287c03644fd892e403a1dbc5311d7900765f3881d003a1fb40f883b70ffe20941a9c58304fd007657e801d0852205200ec4fd10560edc1a9801d10090d4e1db87ff015e161c5f3881d104a1aa43fd824b1f0a09ea00ec01d0a16098c1a94be7886a2bf61db829289fb195c27e850b0af10ede14883b695b72bf456d48299842306c60c48199b6635ec1618d8a901b2fd468547e78b0209fa248c2a305f50ede41283b7102a1f9c5f38491103a1fae35481f70b023d92248c431076e2054412880d00ce1fac24184911032166c4144be78fce20941db881501522f9c40e81f701a21b843c88fd697cf0edc40a858101522f9c06884310db61b8c406875d0f6a3c4437e8819090220a25f3c1f309121faa1dbc591076d19d61e386751ea10ede1db80c10845073e0eb81cf03792f961f58e629107220c32482ef0ce12f8e0608e7e9733146c5cc4adf95be0c025f0c1f91f812f6631086ae978f2f1c16f8ada978f2f1c68f82c91a212f1e16382e11afd2eee0fa88be976b11a422d4bb18a7e180c80844d783e212bc26b4ba9896607c4761450199b214025c9c56b0ada1a6a5c6c77117252d4618c8b5096f719fc2de4b6989f22da25b9c9c9117e0cac4d645d78b9a175c288409d810a02720a8c0e102a12d7e0fb8bb4853f168c161829e969f3cc40004aa78c062a9a24ec3ed093a0e72280c5011b4d10f602283b50d661ac421e8fee9677150c11b8eb704692c9628184fb0ab92bf616682df05c634ba56dcadb05960b747054adb9a8e0b1469b437b91de0dec4824ac58e8e0f0a54cc4cb1ef92a367bd82b8927308a4193492f86b20ae2496c51d2069034e28f87a8819b03340e280d28e030e9409887008ff3075c1b747f59f220e723d0c6a70c7518fe021851707da3baa12fc25f011a18fa3bfc6a91dbe3f5a075c0eb1f551c7e28c82148aaf154c2ab851081db03b40f4470d9f2a026a35ec50709fe1572280ccd91c2a0b2c6a642a58a2e3c8a14cc02f04361c3404c42978a0213e42ae424f841e3fe210fc2a5063d06e67c181b8840f2c941d58a990f42093c5629049005e081c57e821f171a2d3c1718b3b1271087e02883ab05961c7c10f8938840f2c94562802f20921e841278a9900a2081c1d483ab1f422e3438f821f0fea24e414c82bf1752090c1208be3151a010c7d18fae843f081c14d8297043e1fcc35e471f87560eb44968297125d093e1d5894f049e2e3454c8b2500a20a6c1828ba90e3e2eec17882f315fa021c5f3803320921dfc3848051040e0eb43fc8ada8e3f2a641a6871e849f0aec54c8b2500a2081c1d483ab075a401c0448bd9005e0ed45af8afd177e0bbc2cf850917ce098428e821316e61c245bd824f12612dee1d5894e96bf0eac15d894f16770eac1d4900717b20ed45928051011200bc82480e3040e0eb4109870915b71ac410f893095330ea44aa87a1964a2d94832471f96ca2dca35dc3a90756) (ReplayFast.packedGroup 6 0xefc003849b88b22d121dfc1a1000e11640ee8003098e133428f803716b21d1c367871317a62b5c15d82d9057e0b445d08bcd077e2a8402283e900d612660628ab0877f078c3498ae504d62e0c1ab823909350686003845508b2000c26384cb175e2ee42d0851b03422a1c200816f09262c7c3038b590e8e1d0c38987ab0b862af432b82171efa2dba0d0c1dd07d2001c22c80031772146c1df87470d9e00ac0ee804500d606840628f828343131c2658b8902963e8a003c1dd00061a5c22d88770a62001c274849903422ee45c387c915790686274803510ee08fc3588ba116ce0c140d083c30a3e2d12358c8770a361ac45e98b1a8d633ad439f872901c21ac2274c00310ee08fc57c8b1115ee2bbc28d830503422d6457540078a62078c001869708b621dc0ee84cb03aa13240bc8765000e2be45888a7315ee146c2d183e905860f0c3f1873f0e8e1d0c39486cf0f56172432b871709d2037c228872b8a121c6a38bc32f1711001e43b80030e2e2a1c5dc8b8707d2146c1fe80068e2f21dc38b82db05822e8238bc877098e132c264871701be03842288a831742167c1f481550a363ad45a7874303321eac58988808e2f1cac38b86e70e7e042c75a815515411cae5418ba102aa3eaa38bc7290e2e1ac62d186b10fa91c5e55083e902aa229479e46b18a363ad47d58743065e3fea298c0030d2e116c43b81dd07622eac5808beb171e0b6c10580e10efa14c4547804502aa042c37386b117ae0214564453181c2000c5d582db03ba08fc5aa853100960c14274872b0e2e089a3becb0100662c9a3b2c765006a00ac53947659602009c54746f78eca037c0cd82ed05691a5e31283fd03c6131c26581d51f96124a25ec4bd0d2e2be41688afa8d2f0b5c16e8ba4897b2c7c57582d3164511063b2800101c63d920f3cb3520a62baa0eecff916563fe45e88003175a147c01b83c30e8e1c4c2218bd316060b6422c8bf883431ffc39f4177860a0eda0a8d025163d040619589c6809300e40954003846e000a003c3bb0e861eac3a386ed059e168c3be85c90332195c25e4003898e132c7af8003009218a40034049809229dc58a80031ebe131c265862909262c9c0a581011f2a0412080cb27162a29dc0808b2b07d23f7a080c4cb099a41ca024c04904860412024c1010dee14647af80490006131c26584530c52124c0a5817702a23f7c54b8df3034e29ba0a8c4c70006132c7af8629092605dc0a5845302021bdc019804917ba2a3c071804300da1b2c3748107029f069c56441018dee3d7c00184c709961a4c26686290926052c0bb87c50202402c54782e90b620fac5e883dd002a1e5415a41018a32012401f84cb099a0f9c5ac8bd307da1cfc15d8a9315061c541ee85b1007a00543fc40039ebe18a400140478a2e2b42001c2430d2e13bc02381e7020a0f947af84cb099214940018b27029e145c1dd87430f0a05440808acf07a2195c59884b882a30f94606887702a1000e7af83290486011c0f386970a4a07540ee81bd09de04141f285190006146401f85bf099613241dd8d690e7e1d0c3a0810105ba1d9c3c286b7159e0f445e2854f0cae038c5e18497097212d422081a109d5000e1f284c7099a2ef40d482dd11ae23cc47b88f9047a09bc1208fad00063afc547469784863db20f3c243020a3d7c15d82f505d213bc22981e682a32c9c58d814f0a2e0eec01a815083cf30340cd851917a608f40d48bbc808f090c7af81e30d260bcc219848d06920c0c193804705261a5c0f3889b051d011e26484cb159e041401f80470d2e079c0cc829304e60a3c11183570e3212841cb87450f0e13bc32b8fd91f1e12e2805cb270f8a2e3a7b6c0ff09a130361f28aeb164e2cd40a780e3077b00d40868ee5077912f626384c9123212f425784ad12352c2626484cb1eda2b3c6068b089ff3132c26683f920e53c4e28e82cd1e2520f62d085a3107a2cd27afc243020a3d6441f8ff917d62b2400281a701fe0b8c22d823d10ee3d7a7fcc83f020a3d6426584c916b21d1c3898ed91ff22b9400280ff20ee12627fcc2e309a120fe5a28b27155a001407f87c908b620f643b8b1a907720fc41d84ad10793f961f985449fb3145c01a83c29fa72a0c1ce8b8e9f573ad401a88a49f470ff42494f9587da3f7a7c8c3e71ad13e3e5ee849717ad3e0608281a302111f5e2c086a91f021f5a7c2cacf175d3e0e26384cd0ab610da7bec56f0e352cc659884971669027e021809e9ef304cc7ed4c0d981a0b8c59a4f6d89322c4457582cd15ed126624c8ba105962d127b2c1a917893d7e0708b8e9ebb16f42884f598a2a14645a24f5590ee2e3a662c3a9098e1ab43248e9c819707cc0654bf197e236dc662826b1ab93d4e2f884649ea315d42bb85f29e7b00d41de4f31817602fc38145638a3e158a4ddc8f7096226ea13dc27b0cf23db2696c2e31a593c9e7d78b6186062d820d9c09703652d862a78b6100d93c8e0ed81d303751bbe02d86ee9e3f39fc0dd4f179daa06ea788cd9b059e35d23a6c0bf00410f3e3a683ce888b038c2224f0980be0082779c983134626944cd85dd134d3b7e34886830c61032e054813300ce0c2c06546fd83e6019c372c6e50df93a7629d900a8baf3a74583401d803a175a2abc01d0aad173e00e85ce8c97007432545fb803a17ea0c7c01d031d))) (q (q (ReplayFast.packedGroup 6 0xe5c40b839a8f8b0da413247a58c8e065a3cac59d08a11df63ef859d159d1d9665a8d8b034e344a3acc4b3095a245a39bc1910e570634010471783a23d5a37bc3ab027e078a377c0bb016210da374c1fb074d1b2e088811d0d3d1ac656d8f111a291a6e22384a48d2f147c5ac46938d3e0a3a02cc515059a3afa02ac05900aa078a036c04507d60554013806c8d0b0d8c0f1465b8a363cca32cc03909e117ae09287048b6f023c0f145ad83c63b5427845ab8a421f3c7c3400380061bba2b1c0031d3914f60018f1e8a63000c5124529800616da278c00314a913be0018b9289d3000c5f044e180062d42076c00301d905ae001816a89af000c804425f8006097a268c0031519133600190748997000c2f544c980063ffa263c0030b5912f600185aa8937000c80e4499800634c2221c0031bd905a600181688883000c39b440180063dea1dfc0031f690e9e0018fc081eb000c07a4299800639fa126c0031d6108fe001853c847b000c73141e980063aa20b0c00302c1079e001869a83c7000c0f4419b800616b451d41538726179c1d3415180061bbc1ef414f8006083433286690aea14f4288414d805e00b4689410b8ade16741304109834a09bc14c41058b42158a072c18109ad02b60148f76813f00a4278407b86063ff2025cb69115100fe01883c0800f002c7cc4005807201ec2074003829a027c22c809f015a001c025814b020a131c2658f5908aa124c1f28005000600fc5938b35168a1684270403f80060014025814b098e027c05684cb09260f9422a8007020a3d6401f8bd317d62f7430785a101c9000e0028007020a3d640018b1f17a62eaa002c007013e03fc0028003157a012c0a584c7013e02b4265849307ca001c0828f59007e0cc42a787a70e8a0eec59382d917d503962a78007020a3d643d387a50e8a1eac1dd87d117d5027e072845b10ee10e4003869300061a14318809f020a2c2417e8f59135e183c5a28bd317d50396025800709de027c0aa810508a60394195832f021219640858b2717ba1464071814f0479042e00381050a2e3f645e98741208a2caa084c007020a2a3c53b851717a5041e4d489ab095a26c2072c09f000e0414084804b09de05540728fd90e7e1d1c38a8713076e206c595865914ed03965938a8f0a32110c32c87090ffe2f4204fc00709de04140018bab1fb21d1c3898035013e116c5dc887702a22e1a04fc00709de04140018bab1fb21d0435b809f0a2e2c7c5e982bb097a0b2c5c385b11dd1027e303848b00062eac0038105007e1d645438fb1077d012e001810b01ca001c08281070212054c3e28b8701fe146426484cb159e2ebc0718fcf097a1a4c0f1821d064a16c415d82b306ae2dbc1da8033013e2a1c1028bab16b2196439f8747175a1c54389804b160e39d4126800882a7042c0018007000a2af2085c00709a2000c34981e3000e041c084821d064a0414072851908860b5c7e7871101be1bac0a9819b088216c437b4107800e04140728519020e042c07f82d70f8a116c5e98f548217041c072800709de001408582d915c9042e003810501ca041c34980030d0a18c428c84c709922f4c5f5860f135e04840938887119a12bc468410780062af4003810501ca14640018bab16b21d1c37680050006132c26481a7005a041c08580e31f0a2e1a072cb2703ce00d407241e7800e041428b809f07861d0c3d5823f14ee14a459583e70802042422c81e68803000c58f8007020a1a142638693099218c45a2860f107a289c51684ad1cf5042e00180e102160b041678bb8877f14a45d6423f87ca001c07280ff03ce042441f41e780062c7c04f8a77000e041428b83c30e821adc3a386ed0e7e1c5401f854f0c1e19645a28b2b08a60edc19681e681cb001c0028aac813f027c593802b0801027e00383bf047e0f9404f84ef0052100407280431fc611645f540e581ca04240228fe317d510060038105077e08fc1f2803f1f020e7424e8fdf0e8e183c20043bf847e0f94003810500060efc5d5423f800e0414001823f17560fb41dfc39d00563f7c3a383bf0cb508fe003809f09de131c05684cb0926048422c8105007e08fc24c860f05b212745934499800e027c2778459020a2fac1f6839d00563f7c3a38401923e0efe3678b88847f001c08289af0c1e2fac5a281d587da35a2056c00700061a1434984590c61027e00380030d0a1a4c07f823f077e027c0ea84530c61027e07f823f077e21dc003810500060f9404f8bab170e145c0708f0f05962c7a04fc3e501fe08fc1df8877004e01840038105013e1b2c36786e90e8e3f4c07082c10215027e013806d015a027a0eac0ff03aa078c030800302f2131c2658492877f000c003845b175e3e045ee423f81fe018421c845b0006001c08481a1843a091a003c245000e11640d08beb00062eac11f82d9164d08fe11f81a1151e001c22c8beb08aa2f742d084c709962c9c014851d04321c3c3d585c70c0e3e8a11fc1a1151e001c22c8beb08aa2f740018bab098e132408d8121164e00a416c87c103bb26ec25984ad11e906860ee823f077e001c0d081dd093620f428d84c702de132c20084930c0e000c0f18693064a12642e385c305760b0c32b8b1b01e21cac15a44998f7e1d148338aac83bb0efc2748a770a36077426384cd008a0fa424c8eea89d3) (ReplayFast.packedGroup 6 0x1f7607987dc8d632cec3584f1f9bc2200c6754f118066086a787c6690cca2e4a15cd02305713b2627b8f2e9cff0adc33084ca81e703cc73f4ae595ca258a343c6950d0e18c2758c52509de19942bc4ac58db22b12698c0f701e634c41594ea98d5618c274ec661097939ee11e8b130fed370e1c489b0806700dc0194abd8d562af26b3c6ab0ce12e4e1d58b92907b3b5441e4bd386022f4c17e4caf8062359a019c02f006632ba133c18904cd3246225864a9843020c35c481f8b06207a1c0ca190702277a5e2c2211625248e2678922914305bc5e2414f8aee053a084c2dd021106e63fb81b88e433084390469b8c062282326c64d1cf5193e2dc8c9088bf193c34d41938b62117a0a0c193094d01e60a08f4e80ef16e46e1407380ee01cc03c8809004108fe10e823e89e71a947e6443d89e610f2441c38f110513861d584e08f430e943d04e9185ba0b7c69f492d85fa24b41804d7b85be0b246bd4103937222f450a890f1416040c5094e3f98623b2271ccd8b1c6638e47c88e3e9cff03dc0f14e7b85560db2731c3690ca939465d782fe84cf023c1334e2d97962592434c86903cd34a6390893c981722b449e47219816259a1c0c3810e412cfe59f82b099230d6c1594a45928e26bc522888a95eb124c22a8af48dd30e7c3748396823b12cc4c04115822a048c0104111823a04440104827904e0e7a075cc9101d6319a514c2eb063d246e76a8d28847f014411f49198e0a04946f6489b91360e5a3acc9190eb2246c2578a289c570d9c0f14e23831e129a6b6c26b18b532f665e826d1ad9333e1378269199d37ce6758d9104d637826f6c1d7012238ea6f1cc2111dd2afe5b28abe9ba30df44774dc386ce03dc15c4c6f9c4631bc6c08f451c55365666e8d8104d637426b8c371031a1f441b64cf19bc633c41358d9699eb1164043410599d633d46778105196d2dc618981e2957f2c8455f826b16e12ef65de88b494ef093453b4d67806a32a22ffc5ff0a89353e0488ed503220e6a6a4cdd319be09ac6c14d318752078a1e8c2ed07a134a639b839a9a03147c51e4c5f873e0e6c1728a94922b317c482837f122933ce02280431b8533861bb89d6944b000c51281e28bef2a1c2fb849a86f7317c1bd4c8986d22052631c1470c060a8c1934c5f87120df44f14c4780be3b5261cc9f306fe275a61bd04f1169309625e840105fd30861c183851229306e2dc82fa8c7318e42e146f596623cfa098c1310dea0c32531c08f14c52d4625e8b50981b074c0f081789813023c1324bf98a422ed25f5ca7903c5184e352861297c32a641b94a678cfa14045458a670cfa14041f48a8a97bb14e424c4bd78a4229747e2866d0cce132212dc25b07352f4e151839a9247105c25984ad12452f4608c8020979b0bc41a44b15962a097a5e2c00717452f0e0b2887e97833e347a9490d896624325dec8af117222642ee88b6977319bc2928bb589de15e25d7d00708b52a563298a9488d711ac2494bad8c1e35c25b4c52516d215e25d5c5770aea2cc2429c01310a506c615285008207040c0d84ba5847e12625d0c48b091a0d225c9cb3103cd2e3e6c78d73059e344a5c3cb87184a0fb468044438d56110a5b7cb6f19712e1e67b8cfd07d6308a07ec0fd004104064d5810111792e0e1a186ca953315b4326851090d32a642ff851090c321a443087cd10c511ae235845a96df32ec1f38cbe939b273450d4afb938e2bec5094b67874a02a43d04b5983ea20c25aac4df08ee21425a8c4c708b52d3e00e8ede968b158c1ef4b35966a352c61c83e91a9d2cd659a83ed07ce30da59acc3507d63522576caed13852cc630085fd0a2112ae0c784aa965711e43024a2b84ca142415c418383061e2a311c6a50d4e28aa30cc6190c46079a593c50115160fb43394b238c0a079a58fc56f0a21214e00c814890a3078c076814901ea116a417c82f10a23f7442943bf877e06dc0da8a7686bb0d741ca4b1b86ba023c0744b1586ba078a589c6670cda079a588c4d706922c2630e862d03cd2c0e23781e69603270c19689f094bf33cc52f8cea95f70cbc45e4af98712230a365c1d103be1b2c0bc4af798de38841f48e2295df307c66f83e919c12bae586849295cb24441be89de95a3183c7264acb976a124a564cc471592306c62f4ac987ce0fa46314abd8be618c2558c097120d058e0b1816d03c529be6448a6f1c850a7e3078515053d2ab633886890a8a3972550cd2902aa374a4e6c9cd065e230a47ac8f519e52a5e51d857895270874028840106362a3e2778510951b11ec7a441bd83b207440de4a878d1219fc3184a27944e241a541cf5b120d0a36290856f051929de0a481e294e714bc6e14a6f9ca20fb464042e39c5a0b8c69c4a5f87da3082146c579075a0a3429c8a558aba28ee2f9823c945b19a425e47f58fea415a346cd671b2e364c6ba8d9509fa3a443464a27871227ca512c47107b926ee6cc83ed1885247e021852f206505ce33086fe82cb05940b981e2922f0b6c6cd48f58c1e33d2479c23f0469233665f860f1981229676a81e2913707ec0c481ba90ef297c49e483f873e2b2c17e483d81220082325c64b0949205e079814880fb1f8c027813f00f91ffe80a82128ff33fd445f47e398120c9429a855c8083147402047d58ade2f0204ec02f01391f4620082b48f9f)) (q (ReplayFast.packedGroup 6 0x25ec423897f03de1f9a472d0330c1a39c452b83ff1ff903de15a80f7056521562b78f248eff261c4df88550efe26f2416c8f711f220b44725033a066269a81ac5751a6940ce22d84790efa1ac26e1cdc31a5140c669c8e29034e3372816c90f070625825b1cb6312c516e60788a570b720ac25d6c2850b25172e2e58d9495a33e647ba85cb84de172a466c60f1ad2332c5688e4a8c1f23345d6826d0c1e366a5d6cbad1add409667c87c119fd36666b48c431aba231c6cc501d8ade34d47b85015929e04c44464ff997c60a4a5e0c3391ff1272e5098a0713962f0426d500b8d5a19c2804c3291fff11e470e89aa905b160c416827e9ffb0ff47fc4ffb8ade3dc45f78f651a6920b60fa882c9ff3091c7e7c229052537464d08dd112793c763568f1c9f33337c6b48cb485170a2c1494f838d260a4a748c33f1fc1269e4d7845b087211e44d5889d093e269a5c5cb8b1179333e6678cf09b1f08a45864983911625244a38f991281245e6c785051c6d0b8e4c18fcf13550b8617082d59f060b5448b8d1485ab0b541698d1e85c30b8c7488d8f05c2344a34ac6810d2913560fb84d4972b2e546c0460f8c1e36627c1c2d705a20b646a34e578e7e1d242054b579f062d5a702c6910d2536ae11d8b0c9b4b155411882468ca307643284d939c0a395c1668d929ae3061c04847a38ada0ea474f8d7107560c54277464f8c9e1e8c5d248fd94f206ea397c72f11f935860db81b504992c2e26e86ae8d8736ac6b08cbb0d821b0c3d4400f801e2c2a5f6cbed054a369c28a8da49fbf39245f98d969f3f14bc023436786921abc1d58367064d1bce1d482b087ef014c1fb86f29af71a046bd853f0e7917d62fa8e7a9d8726ec6c847db8bde1f6a634c3e718d1326664c8c9f07ce323a729c4771fb12a667268e5307d2322a48ec4771f3d20be41789ae86e72a6448e82af06e52e5e33286690991292e59882af172e3c0a476c27f0cf23b0a2f8c5f108cd21e647688790e5e23da521ca43149513d63518f7909ea3f6a7ecce510b3a3f620acc1f502b10b266be8d99059236d27eec6a50b3109461a682509f9f0d4c4d64e5984522e8270ec89d1ef2269a533c9db1ef222ca0d8c1b114cd2bb64f68aed1169382643e890b093e244a610c6c31f5d24760eb8359064d184e4d6854b0b2e2474309481586260c541b3c367102a078a1bdc3a906f500960128dc11bc2380c7228e47008630826d6ce091cb100fe7ef8dad1b3235746c88c431f5e1b0c01f4dad8e762fb46d64a4d896612c450548899c3a116a3a6c74d111124ae32e87c0924f11543be803b11a20c9a475c8eb04fd1a8e74386a30d522932490cfcf03cd1d3649589211fba249a05dc0bb0e993fde623812503813fd62778c2d03cd15362a68fd29b5b39d428287091c9637046d68c7e940314145008fbe84371cec28e821b1fee3c4a7f1ccbf17e633f2797c0f309a128062828f2e917728047bc88ba9fbf32dc2828cea9fb341dc17f4bf58d022fd27e9c3d50bfd3ee653f82df16b937366e6851b1f713f3e11f85929f9b020c06281089f8339743384fbf9b22380c1668e4c8b7316e47df436783c60d9c3954bed854a147428c8e68894f2fb42534e55942a09fc50c4e099caa382472583991b313ed66438e4907da396a7d5cd970a0a39227ccc1f50fcd3e560c584a68a5319242944d7b8d121a444344d0583823be44674a5b9af6296a61fcc4f059230fa01fc2a5007d33b667682df1a0938760e186b09af735ec6d982c51c391a5634486910d2a21a2698cd3105693e3e2b185109f1b365c68a81a7196d39b608d8f069ccb260c4ca833111311e9600a87a494ff29fc7368e6507d639a23e2c08f0f89320e64183ed1ca93e164b08a150712243a7c1cf8305b60b0c6974f839a8e0b047054f81806a00ac6194f7d8006078c0a880bb00413cc600181e3011a008238bcf310e2d3db658089a28b6f02342db46cb8d960a3a58acbef1629330e07884ca95f32be443e49c1865e2702639ca2712b1235646a8cc318e5311e73e81bf1cf2311a1bdc37b18153bc64d188b50656270a558cab110b529ce2968a7286cb0d947b640bf828a02fa74dc469181d306e60d8bb68ef711ec5a88f9e817f02fc74d45d78bae1dea74bc0971bdb23f443e832f1225336674b89f091ab38d466c8c7091a3077c6f648c987122732443c1d11dba06ea40bc9ab117a0cc45094685902e1a12416c1f703e220b241acef1110e235441a88c911a1290e2588a429eeb36046b48e2091933dd4464405f83b2017a7bdc5d30bc61442784c3ed0a092ede17d8bb706011cc60488e891e110cde19b873104313db62b986549eaf37a47ab4f6581e60ad25cac5051c412066406881904d62e527afcbe3086d097612e828e9eb32cc41924f57961a0f6c383853f0649231e80288c70e313d562c884369ea71644060828e9e23079c2b1860497a32cc4190486f996a172e1368d648b8b0d8c0cb44e58b9613942e2465f82522f422b8c2850ae11526258886e86e30e142a486790cbd03de07b837085c70b8c6c0472b81e60ada1b7c36d06de09643954ed79dae3c427a7c58113cd1836284860c9e3f3c7c6c844ad943212b45064f3f93e627b425689ea9e7b0d7c1cb48eb8b0616044754f3386260d640f14b3b96763cbe16f82c51c292cee6d382c91aed) (ReplayFast.packedGroup 6 0x95c3d088610d86252a3d0ce09121d1b0e52687a1012e33ea12bcbed182e35a41e08c2f0e7e1d1c78d871d0e2a1bb412b810d12a61b0c0d38b071965254e6d48b071ac5252e4a58a14920b24143338b511e2124162f389049297286c504849f11851f460fb8b5886cf1c841b346f38de61f423facbed0ce619f428087f5151524d62778f8e923306d40954905984a3c443248e5084af343c6548d1b0106159c12b47a18f422ea44b048f9984a181454747a192fa26044ba89790f42254a47bc4c71e2123d630084cc8b7314947e2860d0b71017e01d87050376017c78b48e5875e0ec473044c3897e130c2628a3291bf00742f984cc91af08fc11a477f9cf21dfa07eced501f90d560bf83548d531aa47bc48d1915a1f5c73883a90801233e4f289fc919b1a847c448ad9f660b821c2c385115923262c68fd28d47133c351425d8172097245dc20f163d0f2e1da83ca910b004c6a7487983be24621e7c3b1079d21be29b8f428bef1a1c2fb486d84222a4a41ec60d1f0e1abc59147eb891a1a12307c60f05a20b643f588f4907338f47208e331732339a41ac57d0afe1e623cac79501d112c64be89770962237a417c9c90fce2712416cde104d633aa3ffc59d0c8e3e6c07447eb9bce09ac6cd4103933e040a3ebc2e114ae39c23bbc8d11eb11cbe4648dec8d0b121400245c1854e2cc41928e8b1c0d16e65958bb489eb0d4c3f3893489a3333c65e8cf08207305464e4077a06206ac0d48caa804b3d14643400587fa0fcc1ff842508f2040c00283e517823f6422a807717823f641738329023204a407f82030576202411b8293075a1a7c27a8fc50c1a1abc26886051b0a2ed42dc8025050a079c2e080e902823b8a2e0c2bb023204a434f8025075a09cc07f825906d2197c0f1803d025a17043a68d9918fe3a3c7228e4719d6380c01488aa8b833e147ed8af8804b09cc147868b06da24546788d9918fe009467544f58aea15dc60a8bf50a8a39747ae44d1906a13d45094077800a11e41ff83fd17823f6408c812908aa03fc212810304060aec1f2880905f60774149828705120eb4115828101da008403b81910fba1344306869d0cae1a143978f751f3216e413785c08e5f2334768468591c23c146ca8913020a025c42b4677987a310a2e0c60f10de3dd20c1c02f0ffd040e1c38005890a40cc0c1846302062fd460a85770aea202400283490b820a4c0748e5914960ff47f285108b8300141a483ab06060ca40c1903308f211540818bf5182a195c07f83e5052609cc72c8fbb1ea602840ec81df048609047508efb064e330c34e85b90b8220bc6e88e1d020a025c47b45c1937216e45f680790e9a1fac2e0867713f2218c50885811d0119de25788ba8b8312e425d8e09092e244441c87d7121101e61c18377120900160c182032066118c23c845502062fd460a80070aee15d432b8809000a2d940748f350c920ff403c836f0b7a00e4288822d048d01e603c800705061a12002c3e5000a0a4c49e85711dda2b42002c47901fe39c414980f1081e00141d680230ae23bb43e88a570d3a167c1fe8247043a0f942dc881d1b2a352481683831b9a1cbc43e4571946a077c7dd4183a06603fc0c189af1b0a402433b41dd87fe3b3a0c1c1031cf230540cc85770cae40cc1f2880903ba0ca41a483030ae20a4c1398229048609045f685c10e9a1fac25d84550eee11e411482491cf22fd460a80ff07e62dd47fb8545022e07ac72e82590ce21a740c147eb8f021e1438a8743077631fc7258faf1b811d366438e491b8a231c72d418389b622ec0c18a668b8315dc23c8c151cf208a45fa80ff07e62dd42a281171cba0964338869d0b720ddc53389dc8b7325844468f7912b915c67dd8292895b08a4349441787fe0fcc5ba877e83bb39f45fa8e7101e20a4c51a8fb30b7209641fe80732036091a081d03303ba040c2e043719296235c259894686cf34a46e18de2820740cc256846303ba115430683710ade03a479a871b0952118c23c80ff1cb20d2418187211372080c19483e5084a0ffc01f8f250ae20d9c52d8e77020639543a684170b02025c436436786920c5418983668ac308dc7a9829286e312b439081dd2066115430683e5084a0ffc1fe83711cee1a342b08a0086e30d2418189b907ca233c1888fc9007e33c40818e55082e16044ff41038fa62204526837114d2040a3e9c8f91225118e00684628f8f0d2471d8edd03c512b60ee9033095a170619489af1d0e03fc7ff44ad83ba12b41a4456184d61fac6e544ad83ba40cc1f283f31cf20ffc5ba87c70d5e0eac1818e7d07fa06644048455024a045c7ca85ad00fe07ac3e98237052609cc12c82851986296c41683851f7e39dc6c98dad178e1cfc3a187150e921e1441e85c11caa12ec2b084ad0fce103241ecdc7200a322a1c2c377070a278a416c82d1f7e36b45398046905b0e1450d47d387fa0ffc1f282931cb20964456803e8f8f39e4404877f9ae2045e0928117004101e6114824700f201220eec67711ca26bc1f2842507fe0ff4123821d1306077411488791dda370c7ba41dd87ca1dfc41683891eea3f7c46681dd0ade16743e94677a0660ff41ff82471cf22024092811705260a04115883c86e31e443d8878d0f7a1e3c3e385c1070a19dc1b88331110923e652184b3095e291a470c8e112e2))))) (q (q (q (ReplayFast.packedGroup 6 0x256c484837d13b11b7623b83dc86f3116c234877c80f301e41bc8dd086cb10041b281e68d8740344b34673939e231409c88b08cd7294c2a7463785b22fca307c56307c117c609c85f08a170d9c53744e98bb615dc0c7449f841a017401040259c9e396c0128d9686bb347448d433b8b2639ea158c66d03fd05ce29082910aa605cc54b41ff843a014427781b98cda199c5898289124106561768be0831f1fdc72e8d6682cf059c5374179811e03cc1b18a2a82cf2b241368b8682c7023c1b1903d0e5504f6079867280df036c09e806f023607fc3828fca827b01bc08d81ff1d2201bc08d81ff027a1c140bc413d8686059c247848d00de046c01d81ff08fa031406b84e9027a06e47d28f170562141c287880107c23ba40d8413d80de059c06b8343046e123408d847d1a3a10a40e08f2307b6303c374853f162504ee0878c42823f3a7c285410f987e0b1416f8c6c81ab25641c1890681673cd4413406980560f0c766806880df043c1ae87f700de077c05880b30e06035478c40e5a03a182a037c0db00de043c0908c0d03fe0cec247848908fa0d7418085250bce127a037c1ff00de1bdc08781ff1fc204fc246835d01ca148411d87e281cb116408f80ff091e1224246847d0fee091c7a4822f0e06063c0c8808f01ca37447dc8ed281cb29bc07284d11b2a27c4541860f136d01be2478489091a11f41ae810f02761164148842900de297428187d71de501be14884290bba052c0628247043a3d240288163027a01e40c88f3517da1b7c6658f6d134601bc40e82df188104f677986c3032a22b209dc291021e3c6409e813b1e1a30340ff848f0912123423e835d0852177431b87071e761b7436180790cd63c0a36ecf0d181a1fdc11d803b0c9a3fec39846c38d8629bc7b68e288c6f1abc14886370e4219cc5ab8ec91d3a08d479c82468ce73d9433086f286bb036c08781ff05220d74090848d06763c64606848f1f6e2f5c01d82471d122d4c4658ade86bb0d7408781ff05220e7c1ca83a90cde19cc36e811f02263af40b146dd873e19b41ca864907523f84246848f174a2f5c123466b8386367422d435d8912036c247848d03b62f5c0878f0d091e1164246847d0226047c09080ff06ea3edc148824706ba0e547a481950322008411786dd0cd51b7e5ae8ac904d62e1a36ecbed029603142148ef30cfe2c044f68a831a9201bc63c467f91aa2d7416c8a7e8cd7039443b88d4821f036c0b8810e86f325541bc88d88c7f20a431f8cea8b73316c31f8de081cb236c4b6896b12d2188c072421b859a086a232cf49051e3d4c60741938b72396a087c343021e11f4246848f067e143c2838605049e09cc3fb8211041e209c1ca836103b60e7c00b83e10d7a10a473584650cd6079a087c343067e043c2298429091e1224246847d03fe090c14880d70325128e344867f1d61064e2ee86dd094603cc0c946dd96d21994334866f0aea34d480e84a509a201e455f849b0d8501e603c8dd08d8729bc2dc45dd92b2253c498895b0bba257233ecb5d170e09bc537410f84860cfc0b3848d08fa10a408783dd08cb0a44062845b038606c4779410f83fe043c14884290076005468e83db0a060ad422d845108ca0e544448ef28ce7083c10887f7145e209a326c50309f6157457e463b9e92091a31bc2911de5171604785c48b732a0c4f6450b8c9a1442261c1a7097512c647184b0893f32747e2883c889b11340f9886288cb0ea40ca8f31152911363e888bc8897243450740058482001220bce47092e3912138c5170775095e663826b1b71037e59d8fbe800b037c4048257000a1494334866517420a4c76385751725001612b848d08f21214245823701be2024002866d0cce2e8414988f50aea15dc5d58b930a220a2c1428d33124e0e5420b845a84af123423c848509160fcc12180df10122da4342900117420a4c1cb839f0312095c0928edd036e1f1c12c841684af2fb41f2845b182e10e43be89a70ce61fd433e8a8b0a020e7429680450e7e011c28586b31d0e3fbc7f98fd51ec61ec43b940df81be179c1a180df068a1a141c982f1090a26e422d843908f219b41ba833905760f941fe83f30076305c11b82931ff20eb450e87a10aee09c45a8844b0af6095c226827f117a27e44e38a0b12c2274405483a50302025c37d42718aea10e414983ad040620242888e8b0a4e07ac0cd80a108ca1e844dc8257093e025c7f180cf0dbe1b7437087710e461e441388b9117163dda24fc95d11c2253c4b0895f1b0a0e9431d44659372113624f825683d71ffc226869281bf07ac2928c9d08f2037a0f5c47901be15ac7e284250b262024306868b0af610c41a183450d0a0bc419c83f308b610e411b828b050a130c02f8f4b03d6395412b846504fe18dc50544c38686080c1cd8c5f1d82114206fc3450686037c22c82f10d09037e21883450d5e0ce406f8ff10b71037e1f2843107e60ff41a286af084a3f1419c860d0c0a0d0c404868508b610e411b8293075a079c31980df00be07ac232c4c31296095c35089cb08ca27e450189c71ec616042f683a51fa1119626d882f0fce1e3c2f789f50ee2119224fc85d0fce218a12bca17140a284424f88be81bf0d14357843905260eb40f3863304e608dc172837506860ce415d89b904060e6c1a58ec506be066c22880a101be) (q (ReplayFast.packedGroup 6 0x202423b8c9101ce1b7c50e8313138627ac4f789f113ae17bc32086a51efd017e00284df1012183423b845b181e03d402f8c5f123907ae00280bb09ba137c1a2833906860b9c172842717da00ec1498273057611dc22d8b510622195c1c9838f03d624140cd80a10506039c36f8a1d120e0c4c33989d31562216c0f786fa86270e944e140e792b229fc59a8b8715922d7407386bf0436383a188c8091f8a18141ed81e700be0e6c1a5865306be066c05083110dbe241c4f789f10d4a216c7a78f68862325645c38ac916ba3b5c77a42e781760ce4729419180ce223209ec6ad0aee3f02096c56f1ee2098c0c884988177001409684370ac20014096843702e20bc440483450926049c08c812908aa080c05d813d182a108c1eb83d508e2197c0478f7c827b080c249856f086e20247e2860d16163fe420e8a7b07ae11bc0f38f7d1c46398a096c12d027a158417884dd0ce22fd460a8005101215dc72e82370526151411986dc825b04f426f80051f8a109c096425f905219dc1378d6c825b0bc41a28237052609cc12f8809025a048c623412d97da04b45f886df144e3d841738b070e321d141dd8ab119d50b9e72188c7190104b623b812c827b13740b882f10ade04f4338864918120994009808d06722d5209ec2f109be15bc7e180051f8a109c12f82e705e20d1411b829304e604f212fc47707b504f615d845508ee04b433e8a271b321d346c88c7f1c8e39147018ceb0e7633cc455412d86222562008c243007e0d041a28607086a0044096857708d6359c0c786490a4e0a4409e844b021e19ec06f849d0d7e0b2209ec011007e0d141a0812d08d604f460a8291203a2fd42bb84290866097c0cc831284bf0d14037800708f60f7411b85f4825b004401f8345086a01bc096836703f63be41488385100104b609e803f068a0d043068a57002210cc3038291025a06640fd825f062708dc5f680c507c614a44d18e7701be020c386412d8c1a295c7e28bed00de031423180071e6a08d4294895913463d845f88f9f01bd004609e803f085210d4219834101fe0ca431f8575052200440fd81b51dfe098406b81e3025a0c4c0fd81b501fe01bc23d8a250dbe27bc4f68bbd0d5227a2008c03f086610d4214813d068a18fc33382910cda0d040378463000e26e479a847b0c1e035c06e84f100223d44589857b0bba1b7c340cf3713dd18fe01f8345027a0d041cf81fb05223f1406b86e9025a10cc0da842902a20e5c2ce843501fe0ca4189832900de18b430e847b09de214c13186df1e7e2bb20a4cc8b1c9a0fb472f412b80861ae2059c4630165040e3408b7a807f090c0958291020607ec12f8ef9086a10cc037814906920c0c11b80c5007e112c33d863f12b119ee037837713ba262c459881f13bd18fe037896512c62234498854b0b062e6c4b0444b80de20020c9c7f5135500fe5f683e30a5200fc5f8863f1ec1040e148806f029204f42318f3502560d2411b8433086a10a406b80dd02062fb422587c700de26e4062845505c6408433d83e30a52064c4ac8bf10c7f18fc1358c43147a364233dd02d16c623ac1c184f48a530f8c52f8af31d85112e03787a08257052409e812b03f606d40378349086610d406b81e3055b051c249412b80de05241a4813d052208dc231839f072a3cd433382ad025600445d58d1901ae03747994149827a049c09e82f1086a0b9c15d8291046e0314219842901ba1dcc5f6844b0cf605247ef8f71203a41bc3ac444b827a046417887f702523af433e8a250896023c79a444b85e210d417382bb09a201bc4dc80c508aa1a3422585751a6a14a2225c9151f0a41bc225468d87c6297c401868c8cf731cc81a8ed28b731fdc08b442d885a124a189c06f12c60c4c446425f9cfa3be412f452995ca1bdc3f38a4e827b090c09e447f8cf62a72235c6ab182a14a46b343e39b6e16e46f243b99b2237047708c7e82933c7c0a48bf1147a310a1bcca1b0712244a188c70312c90abe1ef847f07c5095e33686670aea21a20a4c1491ad2095c4018ee118b905266b482571dc2308a02dc05b029106c61a28aca827b01bc21a813d03620abc23583410622035c14880dd086610a408187c70aea15dc249845b06f217fc1dc47c78c1a1abc40a446b855e06c403780d7052203741a48d310a06142427d85b50c1a0d76214833a855f04f435881b1086a01bc14881c113720b8a0d8c13d086a01bc17f81b1044208dc21985750aee2fd41a2849308b60ee42348544836304f417f8345086a01bc35784330852035c14880dd02060ce47978345092611ac22d81e708da38aa09ec43500de0a4411b80d701ba10cc214813d06720d043f187c70cda1c14157846b064d04f6214843301ba035c11b8291086a01bc062835d0fc619b4333813d036220064d582e30feb07d444e41b197da2a2c593850103623bac01e8b448fc700ec27f86e9073e017c02d8f1686bb10cc21a834500de0d742358bc486bb10cc21a803b01ba035c11b84ff068a01bc249845b08d211b41ae47c780de0e5479987a1954e124a3b9c33902b11cc6398854b13da0d4c4c64731932a0d4c509472391360e7a189cd5b12c1058e18981628e432a9c0a3816382c6078a0acc06f129e22344b28d8502b22582157c31301e639fc1578bea86bb0d740f1470392c6256c2cd895c8def) (ReplayFast.packedGroup 6 0x18a66918d4d07da231c3fe8d008c4f090c69f4619986e3db409085e705fa0c0422d838f200d11966fd8d0d04d636d202bcf491ea6015c232460f924624922a4c4b30a91082e1058bf68287050c18f45699c52389c6fe85691c490e2e350838a821b00d40868ee5078517262928b968abb14847e285c90ab917ee01b851f0c710e1634c86830d222fe21bfc3851362195c605837f1341096612c82928bbb0a0412345c98c56186c5fc45b9850a3d9a077c0ef123116ce2b785b704c9169e6ca8b948a9f146c2e4454384523bb228ec19d1691145622a8d888a1707b44464009935e251c004894289d73b5439b839489532da416a446385d60c82222c5111d16097220cc8530b6d089e00c800d04b21a4a03dc07b1ad5085e4978f4880f737ac03d8df1042e0fa420c4217883201ec6f880450a3e0314775407b87e601ec6dd84291bd101ee06d8c61005201ec1138df71bd6085c367874701a6333210bc043018a01ac1f283e907da37c46fa85370a46413203dcc6108c611146f580290086031403586c70e161b1438a806f1db20aec12182911bea085c03d8fae888b0f942228df50a46189c2ae85371be20fa46f5446396f20042222c3ed1bd5106606d8c60800306a400042279bae089c38887451bd6419c66642278a3a00a482342178a5e146401480430a9e1e9c14986cd018a01aa059c5251f0e327430c8b6880db336c70a806d0e221d140698d7e80db01b46bf8b9f044e387c29080b300de106470082171b9e083c2b78bd10852385476c81731d05085e6bf8cdb042e385220cc2270486387a059cd7f088a20241138e1f1afe336c2908b9f04d609bc6e78e0b0ade182c336866708820ff418980b31759089e70a8d7f044e0f9c1f68e1918da014c120841910363802113ce151afe118c76c82bb006e01b46df852f0a320f0439f87410e2a1adc77b84a918da0904700881b065a34dc113803d174512a66bf80370a320f043a086b70e8e1b3c39f871500da36fc297804303463ebc5b08e0088c701b46df8d7f018a036c63683ed1a01111656b8e14887301141f48e6e80db01b411d8e1e80db01b41408dcf04e635fc28c8cdb04d60c44384871d0f06386a17ac51907d6011417a406d888a10e469b823b1c3e35fc11b806d1c0110e62758cdb087235fc017823b1c3e1464254826b1b9e406c817850108c6066404d86d90e8e1ea470a450180de0a4a254c23918da40bc6bf823b1c3e1e6c25444eb888a0aec11d8e1f1afe0a4c0628f45095112ee2fc8ea880db206c38886cd00da12a670c854300ba24bc39e4445847231b221cc0851c3510be0d3800088573aac00040ab834e02aa20ccd37080f036c5d1440590d2183a201c39f0a150f2e47e81c0874b11945f1428b845a0a3a0c2c22b052505f61438246804f10c40138f23079605f41e580271e46199c14586ad030a11dc24d4185804e3c8c1e5866f07260a2c7b784df0d5a133c32b8199091206ec38281851636121c48e845b0b3e2d4433085bb0b6624e45f683491dda0e9425d87850f0e1d0c3df83cf0a02172471b43cf881e0f0a1d2c3a5103238e21e5c02703810a2e01381c1085610bc01386ad0cce18440ed8b1b05262f8c7a9859116063d22119c1bf030e16e20bec48717ad009e26f8fa5004d02ae01790170621009e21a8ff10156009c0da843510121ab422c813d0ce2061c55180e90efe08cc14940ab886a202426f817d05160a4c05581e3050a21e20bec1b508b23052055c68b0d2210d44048aa309be06fc1c98293167e162c45485771d16015622a85bc804f137c0df8435052615dc2ba866710121ab45c98edd086a2024244843109be1ab40df83930cce15d42bb8b1310d22c447a880ed14ee2f5c02a82468013222c0fa86a7099e181c3f987f108ba17b40998949179629a4522846709d620cc2d38fdb0f1614b428a85a107d6011401380e30eba1de405586c50dce1ee40358eb31dde12cc1e58ff3079e1d3c3a580090eda05f422284071e8d0f2e21c84bf0fe216047d38fed127612a44a2840508060f2a055c0e3004e14b43598767106a1e647f98445080602ac20c45959b8e35741668dbc8b0f121c21b41ad83de025c0d6452984d63772263caa118b9123e0d588d888eb3fec0b1901c88d7036c0084123824600ea053c0a70b061bf2185c0a90fc20c2c36d43b985760ee46218d9b1aba3a3c0218586877335a4726851d07710fd61fa90548847232c3b788a8881f00cc65743e380de0aec1708e710ec2103a1c0c38112210eee35e82970a4229742fd8474874b362c35f8e3286bf09e431d43439d1a0332189c52114a90c460178e7485eb00a474c40b3884216442c6856b0d32083c3058b1b1af222ec79a87d5071e0e44212800d0026006417380b302c205a437a848f0c990b9e305866f08b60b3c3058b1b1e7619b4333856f16ca083c12b8b13172607ac7a888f700322f8c79a42cf8b220a86214829283d7131c434845083630b3c150405b88e2016a02fcff100bd039e2a58f0480bf090c120800501ce017c29284370ac2179c30540e780be0bd417988090c520ce42f384dd0a4a32747e2847711f102ee35f8c9280bf08dc00280bb0686017c21b81b11ff1017e1a28339000a02ec404829304e607ac2b582850b220a2c2c78e5305ca017c32b8577071e14442ca8e9b0af6))) (q (q (ReplayFast.packedGroup 6 0x9cc02b80e9003211444d1874d01be011c6d6427d8b0609f218cc66f08e90a7600d844484170ed4105428d81820e92098c5030261099e3e8844c84c70ecc472425d8b16097211ac4cf137201bc26a422389f60dca0ffc7f71fed06961d687dc8337003444241938422170203ec0db00f905662b587a2828f143c525413189f63242096c32f026104163fb836e81e72be444640b58d4a1a84518408f804a15bc1078577011e199407986ad11be0a4a047c47700ca15dc5b2856f041e137c0798abd011e0d0432480b481e701942bb80250ade083c1498f25050a0a0407981050bce3c3c1a48246820b10c4032812d0d5a15dc0138b650ade109c26f81050ffe10640cd80e908b619243388a63071e001c428412d8d5a15dc5b2856f041e21a431585ff0c9211c426f85b281e71ab45b284010aee15bc10780f30bce3c3c26f8d3081e701940138b6509be1ffc079891d0b8a17745b88e84820b15bc1078b31064e3c3c5898707155903ae23b8ace81cb07b40f78830811f2d942b780650aee00941078abd011e2c2205ac41901d1023e142829280cb10c42a386ad0aee009c32b8b65099e00942b78249041e109c26f80650ffe09cc1468243016a0aec04780e90b66004c1fa80e50d1218cc3218eb10cce39742938557176e0bec1818147052a2b3c0758ed31e0a2b9437b85970b361eb439a890b06aa276a075cfdf01d62564558810481d7314454c82230e321c543a287870e1212d420b8ed920ce32da072c4270d5a15dc01288d3099102d6213856f0b722d942bb86ad084e0194107828d0486009c012856f0626140c29b84410a6a1924758866701d2006415b855717a239c46e880b509123bb205acaf7025a18a466e408f8aee19241c784c9088213a2032cb650ade083c7b88f670c921104189405b8bba0a4a012c291004a2d94072846a804b15bc131801300b63f143058433085210d47b8859d011e01fc2898bef0e362d9405a80e500de009456f80db01ba078c22a82bb07be0d2c4dc8247046a0c0c18c849115ea0dd4303815911aa2d7439d821917e61c2438787290e6603ac032833482b327bc3ac89f311da27b2032c06516ba29fc10c8bf30e121c3c39487ab053a171c7098e11087a3832012c56f04c6004c02d8fc5086610a41ef84351ee21674047800d0e3602d407280db018a0e7c1b3840307c626d4012412d9c421afc6c040b79ce6144411882b480b7036c7b886490ade2d94096805b0d56064c05b85210c3611041ae40b79ee203943248d670ade098c0098b65016d016e219805a807f00fc123407780ee40c467381a51a7902de324866d11e6091a02dc0dd0ade01bc21a8493016a03947b889b9025a098c0478019001a2fbc5b2865703c6016c236803f08b603fc278838f11061a7405b854717ba05643fc8afb1e02165a0acc2bb018a056441c81ff15ee29941378aee83ff0aec1dc8f990356241a05bc221016e0aec03789b90cae03140ff8c6f11aa20e44f689ef1f3206ac47541ff8c3219f4768412d886a0394096806f032612ec0ff860317cd07fe0728f710ade098c0478193025a12ec1238bef03fe037427041ff80de3c0c75b866d085a07fa0c9c0e516ca0042096c0e516ca00442b783fd086a083c2908b311ee219245b2806f025a140c1ae8b24825b148410786ff1176110c29c8aea82171a542f98492816b07ec08580b51dfa3dc205ac193016a01bc0858b65004e07ec2b7812d0cce298c0f181470866124c14284428327042c05a806f16ca07ec2b7812d14c60e440f180e9083211cc1428b12825b07ec2b78fc282170a442b7826703f6039403784350ec20dd45b2863f01b61c6c7e28f71086629ec382810b18220044123812d063a2bd4318869d0c82064c4d584db0f1a26c44d489ad0f7a3ef2320c06f0cfe27cc45a89eb13da07d43e6463f8ade2d9458a40e581b6039223acb65145a16c4142901c81cb232c292856f041e039438d8b650cca19a422085110b620a4480e40e5852215bc792863f119614943058b6501ca16c417480dd08e918fe32085250c162d94516863e8c83232c292860b16ca0a1407285b10c7f053c123463b8d56237c55e426d957e2aa41368b168c7332fc6b7826d1ec118ae2bb8e5d10d1164e2b585928a5314a46c6419183222102311c62313e118a6427809711e1189e2928578891f0ce417e425784ae036c61d848f0c523562247c62704ae32c40628d4d1a3e147c587855d085215d4579848f1a562f5c33385b902d5189e219825784ae30ec3148d590c4e32c46a980851aae347c3158d4705aa09bc0d581828c57095c61d8d1f0c5235642908cb11aa602144048d4d006e2c3c11d8d2300860ff42ae8bd70aea19b4333816b0be618ac695826b04a6141413983e91fea3542315c52105ce16e2314ccb11a3e35341f686290c5614146b4826b05aa0afc695863b00d9095e4048d4d1a3e2c3c1ff8cb10c72354402983f704ae10dc2098d571aa60214247863f1f8a0fec6aa80d3092e395a31fc5770aea35ec589448f9aae32c46a381c1091d095e1fb83ff10122c3c2138d571d761fbc8348fc504ae009c6a3848f84de123a31ccd4d048a35641f38d1f069e1cfc3a387410e2a1c4c35b82411a7e1da41228d591a9a3ec419683b70c7118ee14087d48c5734fc11b862a8c7308e4691462b9a3e) (ReplayFast.packedGroup 6 0x32c013809712250336503885f117227d405485810df9024e09a88b7101e204c42e89fd03e6019c099854b1d4e165c19887af0f6a1bc43a887710dc6055c1f783f11faa03341e4803101c6024c04b88a6826b0f1c2cd852b10cd04be45f8865142e281450f89fa8213245436188d88033014413282611812003400c80b902c103965bf854b08fd0356028846a816f17542f28510816701440fc88a4813f0144059401d80a2148430f86150aa613bc00e8bb480d306541cd404380a2010c6a28d150a3232b401780b707ca350404f83c10a0a35a469c873f04d60b8415f87151a4e14942518d2f0c1616c433488bb029e01a205bc0b7186603940288d411a2a32b401780431a8a14643fb80d5078214146b4873f04d60b5438a8d270a4a128c2b7860b063214440a7866900d3149c690856300d2350c19683b681ab01441948d41195a02dc6198d15008635143fb83e71a86014c1fb80d50a4a128c29886bf17e609ac15d8d27095215bc334840481ab350406a8d1481cb090469c40b79a2a010c6a28d4107da018405b85048087091411d8d411866348468a804307ca0fa46a1853714ba189431780d585c22fca021c0511a2a147c6198043069e35a4600873f05761c541218d3905c20cac31283b70952350c1fc85c8816f345461980b71a42068c06a8d38816f30cc68a834f0e8e1c4c81382bb0fee32b41358d2720360a042b78013003208dc7b88d3905c20afc29280b71a5d0356619839d0e8e1c4c7c0878905761d0435b86cf0e7e1c541f68517008614bc793409f9a820f9400280c501b630cc1f98d43008a3bac28f8d1480230144008409d81aa268a04cc2d1057a0b4c688409580e201d439b408983222562043c155085d01ee46788b680d7039475c887c80b301c403a802080a301ac120808700f601ac0288059040e29d453881e103a60eb431f8bcf14fa2a7c1358ad4810f01ec035805100b207840e983ad05c609041788a75150218fc8008bcf14fa195c54f826b043501ee0358051048229b2035c251034101a628b8f9280a3081c015805900d201441d58ea300d6022467a8aa9010e2b745708ab507da0b3414f809f194e2aec0a58607179901ae0348ea300a2010c103802b00c2016410e83ab012a0fb47f880c500de01ec03586070d9e1d1c123834905760bc41798ebf15ce196c5a04095967a417c5798b8480b301a4028821d013a0184123806916ca02740288043040e00ac75183af0d3207941d0832900b2025409a8a6b17922df459e80830622094c384871104ea082436b8415018a042431e809903da04bc28e413596ca016404a8069013a0144021820700563a8c1d7869903ca0e841f68f0914b22c8458b8083082a0314037806b0b0a01ec48f86c50d9209d413b871504121b4c7ee8faf026a02643da850b033a072a02cc069013a01440218207011233d45548add15c22ad41f6905f00b102765b2809d04162a14128c0db1fe1082e0348b65013a082c103805107520e841d5824120a22a2453a8a5114fa09a480c87090e1e1c7439c826d0d7629b45408083058a0d34128894d04aa09dc184856512ae0e2c7bf426d94ea2a245b28a7d00d23a8c0438a711f9a3fc2105ca9b04822eca04ed05f0139076e1ff800e813b01a404e809503b621020d0c069034201420edc32900a208740dfc0db048d027619483ab19ea1a1c04482fb1dda01bc55c4095812a09b203dc0430056145c29783ed0cd501a6105807b04862c7404e806907fa2c94590805103c20ea40e981db07560eb40df8b37035637b40378fcb177e2c6418288ff120223ec41b88e712060d3476d87251fd5082e03d80691642074c0ed820b0c4a06fc347837a841701ec1218069040e027401886250576181c5a08c130a36167c79683c2813b2aa403dc06900a20eac03d8cf515c2022455a82cd04862aec17d8305133501ee034807b012b09bc55f407b8d7e081a034c243040e01a404a820b05c601440f081d307560eb431f8ff100f62ad455d8305129d01ee062851f006e39d438886d715e6027403d420b848a01a41038aa9012a417c10542e387520eac1758fa084172d940188b17041640e428d8ac4841700c402883a914ea2c5c5a08043010640e425086d11632082c22a8b32812b01a410381e103a60eb41228ff1018a02545548a750c7e2c5c59b8b2d05c62d0433782f720010b8e2b380510086146c8338eeb0e7e0f941f48749165240dc7958b33082611a48394095848a3fc40628243040e07840e983ad0c7e025467a8ae10c6e2aea04ac05104d629f45b68d0107ca0fa45bb853714ba189431b8b8080d3081c02881e103a60eb41218245010e0b8c28f809504d63fc4062863f15e229f45b6804302aa01a2171c051048a29d40218243163a2b9c825808720b2081c1d781e103a60eb431f8ff1162e031410486c515210256043820703c2074c1d6851f06221c4436b863f1fe20314579809d16f1011e1218241068a0d0434786ab0ce2121c32186490566191c5fa8c1508f6011c3038657063a0d14008834704ce1fdc2bb823d0cae24f442682e3045a17d402b80e9003211446428a5f029202543e08ec2863b1ac422a814901be32144dd85a10bf5011e1a083450d56181c3fb8241048608dc23d85771ea219c43478c150bea08f432486430c8e004429382b30526)) (q (ReplayFast.packedGroup 6 0xa6433481a10751081e801899083db0de44b24101820227820dcc1d9110d00de6558d3b006e1afc6894037806e344a0b9c66901c500de13580531a4900ae018802b006e30620a9c1f3111904064e088b2816317641d7403f804e00fc19485750bb215dc0588809157a156c7a88553026a3d5414940b18aee15d401f85d9065202c455e842902e502c601f8329004e0834108824f0fee1fa4402839302020d4c5b9403f8652054c01f8bab101210cc06d8fb6807f0ca40a9820f007e009c13381ed102e09d42bd827f155d00fe01f832902a602c40ef83ac8163061c00686d51862083c51a829303f602c4103902a807f0ca40a9820f03da08cc0fd803f0852092c1918261079614240dc426183f606d406b80cc84970ca40a9823303f61b5461881d71d5d00fe0fd8391064a38fc19081df08661c1401c866f057a2c9401f42338652054c1498fcf146a17ac71f41ed8fee07b473e81c10daa0c9408b81870ec23f3a107c393070d07b60e78bf4828708bc0a141eb8daa06360fd82330381054e19481531dd906264c48994826705fc125827a812b04cc0f980670615024e2bb857506f501de2c5858f04e6093c76f8b4f0a4a3272029c02505260a0442a80250ade07741d985dd00a603a4604832c80a701dc2b785790a4a3f14306828103ba0ecc2ee828510aa00942ce805320222f8c21b80d909ba024c0eb8b1b06c60da40c68189063e0bec071860511420b12049c165019a003c1da891c80a70a0403b856f0af214947e281dd076617740128477086e2f8c02983fb20c6116a03bc28103ba0ecc2ee85770766009414082850ade215410787ff0622109c26e84df04c201dc1968165019a0994007864904da2e4c3cb4077804e195c012856f041e075c58d8f7318120da40c6831f155a0254136863b03d6179c77681ed00ee15a446c8093013909863f78261198a3022188c7ff0ade0094107843717c6014c1889063157a116c1fd84690a06124c22880f902c90ece14280250ade083c122871b076601947af4403871e3e2a200cdf91a1609ac6d943a18742155a1fbc53308520a442c9434386862d7a16fc2df17e50fd641d854910e212bc43a43f18a360f0a1f7c06f05d217641a483150b62084433485250cca0b4c21a85af00de2f9a1f1cf5305410f7e26f8202857f11bc15f43c991ea0a721e3c41d07b5073e3378459038106f6139824f1d1501c678581cf037a01c201ac0351efd0f0601a8b48877f00d438043b9806a3fb20e5c03503950ede0fc81bb0e0a07640388f0c876b013c7d443b38aea14dc184408d811a03a2168c64905a10ebe5438d66875b00946b842a985520e7a1d5c45f0d290ae63188a870bf20ae415a43578a46068428841a992de21240338896825f1bfc2918a5d025e1442045c47720d100d601a83ab20b61d2439f808b06ae1a5c0d48ae88757022c1ab8035098212fc5ff8b05034e12dc3c287430d2e2cba1d4c5250cd215d40f485108117116404541a9967206a459743a59152143400e829686af00d41ab875720b62f521abc76d011611642298bdb15fd0c4629286690aea1994188418b8316184201ac08b006a11645524035811613142608ac7006a2b342298ad320821dac3b687550e86102427183c283633b2452e412f8ada04ba0d4c085098a130481f81a881170d5c1d281b1158e022c57f905b0eae1db422a906086af06c41d2851b0752022c1d28aa506ae1cfc3b3905d08aa2b4a1abc697155506c604583a5159a2f5458290670e7e1d9c82e845517f5022e1d284c1097e022c1d683a50756022a0d4c4c1097e410a045c4c5098212fc5638acd1d6a2b6439f87430e521d243c2808b0816102425b8ab300fe157c0d4826515820d2c1ab81b1156d0eb65ea8eb517fe0eb43a143ab8756130425f905b20262f7a1d6c1a708210eae28d83a98ff6416a1d2cb4317d23014571905b0e9220921d0c57302d50e2e7a88c9a81670e9c15e407180de202403a80710165000e00183dc86f72d3c105426189be09821b9c28905250dbe03b88d886cb2e4c379435d9da20d5674b8856869b361c6c484971b150cee1358782859b2e3c1668257059601b2166c2cd1a590a2e2c7828a866b2594446896302b6253a197c8d903de2102028c345193500fe028803e865b01445e1432b80a2157218ec0510b910c660288d60862701442db431180a21012184c051062507ae02881ea860b0144327416380a2058a178c0510e4105ce0288172837301440dc417980a205e2171c05106c90b56028833a85a7014449a42d180a2330a162c0510ef50afe0288f10857b0144395429f80a22ed214cc051094509de0288bb884eb0144589426d80a221a2130c051144909560288b5084a701441df416580a20592128c05117ad09360288b10847b01445d2421b80a22c22105c0511475081e02885ac83db014432c415180a205420a7c051029d000e028800283d301442b141e780a214f20f2c0510a61078e02884ee81db0144076416b80a205aa0f0c05109ad074e02884ca8347014426441a180a212f20cec05109350656028849882d301440b440f580a203d20b0c0510531055e028824c826b014411e412f80a207a2071c05103cd033602881e2819722542a58892812f26bc49f89491282166c4a14093825e033404986a50d42219c46089fd1436) (ReplayFast.packedGroup 6 0x18141d5836306f212c2092c12501b6004404f82f3070d04960e780d4821f10d4087880905320494356857500be17642448f7b069218042668292824b043c02f809e80ff0dd403f8670821f0014213805f0256049426e824308ee122424384df021e00147e283db026e13e4120823703fe0d241b3830314de25644d181591e4a058c5588e7682b30de412f8bf1062237ca09bc0051f8a0f6c3058579053e05643028315062e0c0c1bf824114de25644d1837904be2fc418880de825700143068489090e043a092c05f000a1224243810f025600142448487021e04dc244848709be049402f8005021e20241cb834903160e9c71d825910f1062e40481b9052505860c5891c82570e7c0fe81ba821f15dc0958667004e202412082370526023c0878691037a017c1a4819b0729043e2ba857710121ab45c9810e82572fd460a813d0482090c11b8293011e151423b8056821f017c1a4408b95ca293c76980e51e0901fe03c864906cd008e0458241068e090c1a28341046e0c642ec8293004e1aac32b8607101218740f1831b182a086c32482b3086e15dc2b0802317c6070410580e9078a1154293816100fe011c095893d0112043a095c2670256043c1bb82d910b2019c4eb412b97da0c741a68da31abe367c6bb8c45025636821a6c3c30e861eac2728db5093a313a18ecbf304de409218dc0271eaa09d218cc293004e2024281850909f63d54105408b804e1764404830b1ace0e4c0458f5f05250c2e32286430aae2a1a16cc8bd115e22fc2f888b88377106c0dd41b19ff210740d0412f825e31a4635412f87d20fb470b401d87fa007418581b11f8a29742e8812e83630e943fb401d85b20e9416c830b003a06c2185c31d0cde00763fb801c85b3156c2198b690cd220242aa82d90aea0d5a16cc55b08662da414988091d8d001e831816f000d0b4e38f887b1fce352a0b2c69f02c90afe41f8300800b10cc00240498ae61f12007c00f1f520c64024420f867e0d0424941e9852213d2049c031155e0b6440b408b812610a4045409390121aac33381e908f6024c107816a8117022c355886f0bed022e1658f6b0fde14fc13a808b057d0b2e6f48b4b048d0afe21b8f570fee0c2c33485e30ba6176433282d305960afa185c06f0616124c83980b086173d5c23d847108d20eec16d850305220c2a169c6690bc6174c33786650fee0b4a16dc7ef1bd2091a085c10b0a6a2972085c06f086a15dc2ba810b041a06fa16cc3531cc90b360378eec859715ac52442c3848636aa08fc5e72015044e166811305b2047a160c3b90f5909a61768bae8497046c1db40bb8176312a111c689094905862838160828f14240a3420f8a760f1a0afc1d902bd04c62878130839b3054556419b8a06088a0bcc01b033504f63fb813c82c313dc2a641598ade05620a3c4fb028d057e0e68178829b0a8c18f41338de60c6c125411f85860b6c688411384ae01b416082cc821b0e240f884b31dce19e45d440d99f8a182c08f4023804600ae015873b1d263112011c02d01b6008c2128113001d00ce3558f5101c5008e06d8241004600ca069c15f076900ce029803304723e0a064cdad1cb500ce40486910d0616242c685cf048a18c2016c40f006632e40168d16818b3b2c39a81328103185c310829e808b014c018c2690b9609a404d8d49018a09ac6ed8031103a22a422b855f1bb2375c0698753206d00c604d8d4904d203141358ddb20ce1cfc3a4810d0a5200c42af8dd7206e0532018d0670e861eac3a387130d9e1cfc3b3826b0596011428184fb0a1e183432186570cda375c789854f1b920aec07885bb06ca376401884971baa10fc1f9845d078d01163a4826b08aa37640188dd507e6375c04284970732102c6e484131eae083a018c7670d6609ac5b58205006203fc1f3852d2076118402287b30102104c06c8c590872031c5c480c90781036606d816f007203641ff81db10fe20243c48161057603ba022c03d008a101c62c42cb8b42053622a8dd8821b419c3a187ab0a3e0ff419582510cae199c33686070c3605ac2e181e307ee167c4048556818b09a46b28d871b16026c6a48515006213f43a4873f178e0f0c1f883e50a2e053440e409b806e09a46a4809b0a3e1ea43a38713018a010440e40c5806e09ac6ed81a705321494454866f0ad603146e480e10596043204dc26901360a6429288a90cde15ac06287651a9200dc6b980e1021a0aec1bd410d821a0ef428b83e5029b0e9429440c583ca0f4204dcd4904d2362c6b280830eca053401b881d07e21f2439f87471ae61d2436c809b018a361c8078f2b092a0d3420980eb159e11e421b437b8cde0a643ba4269999209a41bd439181b622821bdcce719be3324671837b006e32d434b873f0e9213f422a8ce486f7337c6748eb50e8e1c4c0208cb484d332d42928ce319ce0a6466f826919ba19bc64e81e507a2114c669839919c90de67b0863904d209bc668436992e62254423896d012a25c21b1c60f0eb2152c3e9432580863e3416b90308647010c75682d7058235d2188cc21073905ce3328172850b078c792831301d20a1464480cc846b08d46ef890e86171f5c22542c58aa613a215ec1b5036e033213fc7051e0d068e0b581a284f704540dd42618c5a1aba125c0e306b6074a119c6a309b5083e1758a568343)))) (q (q (ReplayFast.packedGroup 6 0x149400f85110ad60064058810b02e5006606d800517fa091c1188017003e1494288856b053200440f28b68802f036c0028247045e01fc5fe80250866004421a806f002e10a47ab818d06ce29bc2d3801919b21d6454384a50956115401d401781b60014123822f00fe0a440128011086a01bc058818d1372024c00b407f81b600141238bfd00fe08bc044866f0109022606e80d7004a0044374839f03ae35c4757408581b60014123807f045e03745fe80d70866004421a806f097602240668085007613aa044c433086a01bc1564085836a0e541ac8eb7092501fe06d8005048e03741488011010a19bc03f40859f8a1c8c1cf81b5032901fe06d8005048e0374148901f004a10cc008806f0cda199c18288d7047a002c077811313461b7c49e401f8ba61832008c0250021005e4b18435003d0046008806f086a26e4148801712c6007e4b083531261005e0028031002e0a44219801100de10d44dc801f00fe021404487f910222b92044cb9106a61e440c4898d0f6220440738596810b2bec4088a4e80ff00140188017052210cc008806f086a26e400f807f0e62021203fc0050062005c148801f002210d4037807f010b264c48887f91422285c45f881114d2277c3c580c5015e10a44fd407f800a00c400b8291002201bc21a89b9003e165c3da87ad0f263b2c5c88afb132220444ee8823085227e200bc017003d00fe03784351372258c4ac895b12c216045bf8964803f10d400f8a11085210cc21a8011003e01bc4dc890f142a27b44fc88bd0d4216042cc87b50f6e1d8c1488085132201fc057882b043a280c63189c7077e06042ce8a0a803f004400f806f086a26e4214803f00a204343f389fe80a31f9c4ad403f8fce242200fc01112c628641c08911071216740444011803e036c1c382f30021007e0fd806f003e00fc0648291010a07ec037801f007e10a40648291015a2904028809f03ea136c3c587911d961ec44c980d51431027e21480ad03ea027a028c96300a207d40f44085886a0212056c1fb00de007c01f80c9015a014206ac7d913be1f6441189fa810b021450840ad80de0a4405688be81930e3477c405180de223200fc025052200c44b1806f111a24c440f843512c1006e3778090802f005c00d82210192005c10d81be80371a2402840178442176c317816b0c36192400b839303d6306a00bc5db0c5e08840b586470c92037406b806f0616006c00b801f04220cf40cb82fd08f603b2064c0c90c5e176c1068221061605aa064c20d000a0e2a05fc8d5017700c44ac40ad9132230c3dd88b2813f0d4c3f3898e811301bc5dd8a190f9a2832042c961142a26443dd89dc80ff081c4fc4077800a01da03cc5350a6609d47e2406d92ca01fc4ac405f8a32067c056404991de21f41988912808f23344e6403d9b022fcc710402b8bbe06f200cc4d11f5500160028241048601e408780190c1a3f1421b805f046e0a4c2b0859117c629ec024802b08de00f4130828505c605d4193847b069100f60a090288057043c03c80191f8a183421b856105262f8c0248591018209cc0158237013e104c02f820f0e7a011c01e8013002a03a481482b50696021403680bb017e03545f98adb02e2022413780c9118e165206ac0df020d02fe5f680bf1b3e36844558d76817f0f0c39f87150e5202fc6da8d7d05920f346d740bfa00a0fb47e38d5c8177296c49e8fdf04de358c6d188c71b6101b605d806d101a33ec0ea8d08817732dc65c80bb197d01b60368cff19d6037c4958cf880db02fc0368ced17e502fe6778d0701770fb47e3406d873201b416f8cd4810b00ac0428c29184e30ac60c8c2307323072042c085190e02ec1378c4a810b0214651806d189e32841cc8c96810b0214621813b1892311432e8b98810b2fb405f80850eb61d24389873f04321ea406f40bf8e321c543a287090f52208463f4085810a327c3608c54810b0214206840b09ce125c1128c56809311a439e8013002a1e52023cf3d1636093200cc10f00f210dc00c802397c60a8200cc10f00f210dc2b0804702e201e4087805f086e1074023801910120d240118bab04e9008e0878079086e027c02f841d008e00641a480ff046e0a4c1398bed0ffe107c32b832917ea008c0cc8e7d064e03c402487df056e074c2cf869d0926117405f80d5190a052452f8fb501ca12e420b8497190503963c087850ece1d0c21f9067082d0356133868113de27c42be857f0e9a27b445a88071016216c4f58fd702ba1e6420b84f30e7e0e7205fc0bf134633844ac40bf84ce02fc06a89af135603944d640d586ee277c4ee80e513c102fe133896312ca01fe07289608093011c0878079086e08dc02f841d00320d2420f8023052615dc4048227028e22ec1ec811680470d2410180be803315d440480230066192400c404780f2043c21b809f046e0a4c20f85750aee017c17381c10092080c06a86ab00fe011a06ac349017f0bc4249404980760d1c19f832903c201240af8c090d6204144d189af017e1f6c309409f80f2017c40481b1013d01e606a824102561764012812b07de0a64337836d024a10cc087806f0bce01e43fb85750cd2007429289b906920a445c9857b185a29bc340412b803a14940928433004a043c27f8fc50c1a027c2bc82bb068a0ce417982e91d3e1abc084829f1fbe) (q (ReplayFast.packedGroup 6 0x75c096801f0916057423c848d000a0a040a781130012150c04d414f850e08ac1148253073d04b600f848509160574246821d000a15d415885770cda02fc0c4817f02be3bb42a08281020a095401880ff111a2594096894e803f122c00f814f16d1075e1ff83fd0149061611d818483ab26bc732812f155e029c44e41d3800a072c52e8246839f00140bf8246839b030405f40e79332265c49980e70f3a23a20e5c239030b001408d805307c5008e2e68665030a008a066c10f1ee60332008c59101820042056c3d517c5004600880ac81af035c38b406981ae01a207ec0d701f9072606b830a801f004400740b781ae02da003c011000d00ce06b8032838f00441b441bf8022161a06cc0d701b106ee00882348187004406141b981ae09ea0dac0d70371068606b81a0836300447af41af80220fd20d4c01107bd067e06b83a0833700440ed4197802206a20cac0111949034e00880d283230044197418d80220d520c5c01106b906260088372830b035c1d4418181ae0e2a035c01100d5045606b811482ff00447e7417580220cb20b9c0110321044606b811082e3035c55e416b802206120b4c0d70611058e06b81cc82bf0044133411781ae045a0aec0110fd5056606b8776829b035c5e8414980221a120a3c0d70d29050e06b865e827f035c136413b81ae246a09bc0d70c9504d606b81e6825f0044752412b8022215a092c01111a5047e06b8134823b035c72e411b802210da087c01104050436008884e8043035c010410b80222112083c0111081041606b851081e7004442e40ef8022210a073c01110950396008886a81c3004443940df8022219206ec01110c5036e008886681af004440440d5823a25ea068cf211bd20f4c15740178746005a067c2990949025646089fd012a281a02dc01100b5031613980bf80220a4a059c12f1c2638341f58c66816336346b48e34815f07dc0f989ed091222d2056c4271949029600282468147122c54640a188ee0d7a04ec05919b10266093830105fa0e34134407186ea04241b380f30b4a1cbc601406f925a3bb202cc0110526003602c8019045209cc037832913da003404e809900e21a44231400d803208a4194800d04e601bc4f6824f05461fb40a1865f00e10266139806f0652006402c8297001a27b41148265013a3eec03881df1451003600c832900b20a446c782730026003413c8f5e80b300641148329048e0ca400c8099014208a4139806f014627b403887ed04ca0162051c29104e621fc00680a2814308a410f8291048e034c01c8a35029a1a7c3488fbb04ca30240b4887e813300641948229043e0a442c5825d0132091c0698039029a03a4349409984e601bc4f680710132191408f405986520064139824f00b2028403880990bce2e72050c229043e0a441238fa90072381436a409d86520064139800d04520a5c00e826505f614840c94099803208a4194807104e600346c789ef016a27cc19480190fda02644f380e91ea502662c089f113d2275c7ee85ed058101c6139800d049e0ca400c8c0700e20a8c0748099146a15c40eb81bd0c2215dc1cd40998d223eec0ec861117560e6a038c22906420c7c247869103ae077c2f485e70c223eec12d8bd0801b0ca400c824f00de01c402c8291045221fc0068a21048d003600c82290652003410f84ad0652014a02cc229043e04fc51182010d2201640068313095901665118691045204fc0a6821f00b202b43654071814a3362037c0190652133c311898d045201c466c806f1e2a0a544ac8099013a02847a9824913de241c55883511e82275c2ce89ea8143216c4f78ab11f5a279a04cc0710032133c66c8959144617f411483291e2a04fc0fc80b3014201bc04c885a80e300641948d8f052201c43e880af13de1f9c4f340af899e1f443118be3078a136c4f8878f116a2e344f44071803208a419484cf027e288c0a6869101461b2c03880ad84ca0a5c12340718032288c3488329099e028c5c182911b1e004c0388ca481470ca400c8229043e288c34882911b1e01d45d8869f1949026631189ed03ee136c3c886e101a2033c0308e6d156101c67a483e10a7e3d3200cc9ef186e01bc42d801913e602bc04c890700e227b44ac8ab1119a109c4f34071821a256200ccc371eda0ca400c811b072601c200ccc3700de216c04c80ad13e2270c2f7904f016227bc05f89e7084e27b405185d7060e119c00c40bf93de30dc037885b1f5a029624489ec8147241c04c85ef100e202c5af83430f1e1e343c8872d0df21b8406781c70392028c0528e95061e1ad414d80e113ae06bc2ce8f5a81632ac44ac40af986e0ca412540ad84e6140461b40698a4a19bc4658fc500d1027e08d827e813307bc4834093887602263e583ed17c9010616b81a708560102017cad704261c7c0178cfc810b0014165407f983e31641358c40807f0c8c04c803705ba0b1c6b94035800a014a012c6350069006623e89e8802f05fc0e540118866005c1488025000a004421a80db00de0064214857500fe09445a58fa301ba08ec16181ff059a00c401f407f8a42154c30d82d4803310cc195801781ba035c0128433000a004406d806f0522091c03f8017203e006404280b1059a02fa042c60d06fe0d9c698836a803329bc77885a6802f01fc06d8005048e2ff42198231002e) (ReplayFast.packedGroup 6 0x14e11184a680a3003c23c800f08f6003c23e805712b2258c011803d11b2014c11987910f62165c028854b01a9015e4b1800f000a25ac448897b0216056c05389511b1e24da029c1f103de042a028c9630d462e4477384d30f1a19e42a587bd130207b4331404982f2050a01fccff1b4e09ac6f7403d817e00cc01a801b001e072c01e8289050e046c0ca8d7107ae045438281c102fe048c24f803f05da112407e403f8036001404c403d8396008c002803d070a091a01ec01b051e07640e880bd017206e2011c03d001e001432485750aee006c34d8147017e008c3338c1a807b006c2ba800f0aee051c05f8023007e19b404d805108aa014400d81270242043c05f811902521a7c01f866d0d5615d40078577028e008c34d8005007a140c02483bb05f605140d24049817e08b4024800e807b1a0c00d8575001e15dc0a380bf004604140b481030556072c002815f0cda1aac00d8575001e15dc34d82bb00a6022c01e4053813a062c6f68ed102020df452f4051807e0014336801b0aea003c2bb8147017e008c18040499192046a01fc575001e15dc0a380bf027e13340c4803308f6074a019c479001d008e3348665099a02da00dc00f003e15d42bb8147000e0a84056811d020a2f8c2348591034216f40029021023e11c46c780c108f211f400d815f1dda0334018801780da258a007c017003e02fc007811b006a0a32007c48b002e00143578023001e18347e2801d0a4a0a640de860b053e1814114821f1f760f24039817c804700fc00b8fc503a5003e0eb8017006a3f1430686af009200140bf816b03120a1c302815d03c6038c0bc865506c20d6c17e800f022203b200bc017084a008c333801700a2014c24984210065014e002801700a2072c06b4051802e0b3c0e580230cce19b42bb80050346014a011c01700a207342bb8575000a008c0b8818f182a14dc2a8819480a3005c02881cb017e004402b8b4b000a016a028c425002f005c246811a802f00142ba8577000e005c02880790292046a03cc5e7000d01462ed82c502e1005e003804906ea0e3c1c981bb002e258c50680df1422277c48884af0365005e1ba80070726001400b818100a2012403c87e701e624244fb84af09b101e6509890f13f20374352858101523a02028c19100a2258200bc007072600142ba866f0aee021404080bf00f204146038049002e283450b80df13f6284450289c916ce244200bc007072606ec2ba8577000e02fc03c8105180e151c1c9838f0b2e1ed43c98b91121e27e44ee8a03138e03740548139002d021600380bf0aee15d403c8105180e151c1c981690af606ec3408085012e037c4fd8a050cea272204bc9d5147203843af8a3e810b2d3406e89f914063e744e340498092021404b809b891a122c0a440978092021404b8fc50a4a114c09b4097812e109400340978bce191c6b3815c810b02142ba85771e761ffc0ec80bf051604c40824085809210940038005006a02147cb8f4b0c4e02fc344868b0ae20262042c59d073502062ad8170809306140244053848e3d240ca4049817e072c0028247007f3d240d8401f800e109400cc01f000a001c05f801900a63d4a00cc007003202fc0518010803301240038427006a00fc002804b018216447dd8fc7073e00642d3404b93de02d47e280e703a6160c10e85990e4e1f0c3da81c501ca1e4c1194049800e109c01a803f03960cac0028049012619fc36f83708093001c2138fc500923d240e94049800e0a84003841f083a109c01a803f051e11f402481cb065600141cf8367127a02146ca4049800a0e7c585817f11a100fe00384270396001404f849300360044150401b800e001423483d708b6045c0c380530035007e292808116d1003e0b681b7021d002633780ba800f007c00380090cde026a004c007001e03c400f8009000a046c09280bf03ba04b458582890265003e004811b000e116c23c877c8013121400f8009037e0942004c01f000e00242da85bb0c1a0ac4007400989ba007c0038a790012199c2bb85751e760414075823f001f009c052839108b5002600f800714f2137426f80051f8a0e7c447815109120024078800f0572012c33f803e803f001c002801f0c1a02ec02484df0862341419580f7012e0b841c881ce81ef007c30680070176070c52b845a8093001c00f80bb0c1a001408d805302ba0ff41ff8a87014a05fc07b401f800a012408d85770aea0ff40ee801f02e20572024c007000a1ab404b804905c2305416886708093025c013800508b2049424480491c5a0dba024c04500920e0c1924097800a10c409284770912025a05dc2990a4a32740f2892881370494494400989be009c30683ca800f002404d80070912049423b8005012f02ec0228096817726bc04e8aaf025e26942c080a90b361bf4451403f824a26bc2448005007e27bc08689b3113e1a940548f630f5e1eb4123872d1d960874186827d133a08a44c2403f8912049423b8005007e3f141ed80530dbe025a042c0051dda091c11481d4807f023c04b80850dbd001e04d8009000a137401f8e71022602ec3338027000e11dc0928489033a0944047867f009502ee0028009013600fc0898e7108ee0494244800f06563f141ed867f00a6012e0028cd9017500fe0028459007e19bc092804a8137046c004c0bf090a))) (q (q (ReplayFast.packedGroup 6 0x8c1238229001228dc0118247000e00340b9801e801b01940194001817e008c123800704521774139800900620004008848d12c603bc05785e10912003403640118046091c003888d05763ca416987090e3a008c00884c70f0638c2000c023048e001c15d82d30e221bac114822b004e052c000802307ca11f41af402787ca008c12380070062223400888d50142003a008c5e1180500065378b350002024a004c00905d6004a004c00900220b94009401180a6004415d80268023004401cc00f006f000c1954011804600444ac802300221afc01180371cd233f464a8e351a9605540208e66806f003c0118011005e1c443758bed084e00dc1f582471bd22e1c59a8093010e38ba01bc023184630d464780ab1925005e0af80168047004c12083ff004500ce0058ed0805b002c4ac895b12c6041c0e385810152054c3724023801e122400780650576018411c800b12c6109c011895b00b23b44083858101522c340a986e5038d008e0308bf3006d00862828022803305fc76840159da20082008c007048d002e005800f0006014c05f80150c0e0064002800d0089002e0078003017e001c01a800b00a6006400882990a4a408c2bc802d0ca21dba005c035017e003c00180150c0e002c01c80070a4a15e43b781b5021207640298fc514ba137c22c87cf09a20de402181a70a962442005c0bf001e000c0298fc5002a181c52e8019057618340028007048e002c292860b0af2327414e84270ede014424481d903a2298409a87cf16de0424019400b80a6003c001800b017e014c141856f181205d4132403397e620b200ac06500a6003c213848908ee00544f8402d801e000c0298019000e01a40ec8422800f003c242800f000600d400385bf0021001e11b8033001e109c01d801d00a637a40038239170d001e11b80330076003c21380531bd2001c01e8cbb001e000c65c801d197e145c02989ef13e61a8422c823904e200b45618c18807b007400780030a4a15e42af8263057600f41028d6919fa33dc66585190a5a33ac00482f719ae00b43c487090f32114c2d48cf88077003c0018427000e0aec11b8033007a330401f80571a0600ec1958f9108c900ee1f28d68806700f40198053001e000c00c823b047200e417b82ef0a4a0a6406c8c9d017e109c6f48167187236540f2800c8073014c0078003002100ce0298039006616c40078003090e11dc2928fc509ba327414f886d0c0900e6007800304ae00f440e803f06560064152846505760f3c3a386ed0e261da4007800300320aec11c8401010e313a019c0330072004c11c803b001e000c0b5813b0c2201a201ec281017d00e617c801280670bf400940318602004e009800e804f003c001801880470bd471740038006179c009c427000d000e24486ad004e109c00181a90336001400385750aee00f408c845b01ea113c07c80fb018604140de804905fe09d42a080228007109c21884890d5a004c00180070aea15dc333838f0062008c04680e9007a2c6c0ba4031847e04140c482548047001c00280bf004609a417e40038026109c0028033000e15dc33382eb0252000c05f80350d261a4402a81bc8007121c0018431091202fc11c828102fe00e401886df00b100e602589588067004c218848704a1004e001842708621ab478e867100b6001400385770c92190c48e8129002616ac5db85770aea001403e803302b1004e3388649000a058c1188c1a800710c4213800300261b72001c427086212243568027035211dc0ce800307ba19243d2402182be40544b240118016004200ac09501b5004600784870032001402c80308017003c244832b1f8a00640398047017e003c26f86df04720014018860d14c20054005804f009a055c349869100ee1b54008806f01920af45db401580e604941958fc500e6011c36f8a61000a101c018860d001e0584008c32b1f8a003c00280470dbe00440308239080e137c05f80ff0072034c0b7801502ae1a4c0bd86910d1628d4038812b035a37b2008c00500320c041cd82fd06b2004419586df017e008403a8164808f001416d4021800a006415f8bd30c1a24b4008804704720a1c0b5803b01220082023c00500320afc5e98f53006201ac0c6812b0ff2011c03d4073884e003a028cde90f3e0a3a01bc037048a007a01bc01f008a360c71a80351ba6337c041805111b201cc15d8391006e069c719407399be2374384871d1c62031419d40518332014402980190576060a00fcc71003e0aec620804509d9007e00f807318fa31e400784cf0cae307c83387430f561e1425a849518823c4c63280eb18ee125c63a407398f2149400e8c7b0a2e307c3d487470db21d0c3c2807308b200da039cc1f001e133c26181a70cae182c62c807f0fc90196243800e80bb00142ec86ab039219c202dc13d001d015e02e80d080130bb400440538862003a028c027001d012e19a81068093220c201403d811e003a019c065001d008e0c9814c80371224007401185520c02007c033030a00f4011801b0576003c01981cb0236004423d847d009222041b18759035e019c64a8bf31899012622380530282033c1eb814308b50046019811b004600d4028800f09a20044237846907ae107c024845b17b209da024c0230092006a008c00f08f600cc08d81cb007a008c00880930095) (ReplayFast.packedGroup 4 0x12040064007800a008c123800700260aec01787090e3a005401a80bf04e6007456487831931005600280150476077401c4015800a008c123800f002e008c00a802900260aec00582130e221b5c00c801d80a6002c4ac4019801e000c292860b00162e1c5648b470112069c0d58b3505ee29ba00ac0050046091c0078015002f109c02b40158016005c00a805312b1005600280230002002c4b18bed048e087401480130576084c38787330e121c745c380b3006a098c564880300ce018c0638333002a082414d8ef4802f003c001800500460004005896317da00a400982bb04261c24359820511aa245c6b480b11c5e2e9c6ff8021076214b47f98b5b0b46052c3cc85810d4a18240298025032d005600982bb1fd20cda008c14b0095003624180328013001c00c40018026002c00082430012000400e8a37001a0004008801507fa256200aced100020f9401b801680230024000805d0ab60caa006c0010012007451b8001054e02fc00482c3047600741808023001a00446d2855907f20a740a180bd16e90046249829700061c6a006c02b0bf2067c2b84001800a004c15d80bf0012000407f82ef001a28dc0118247000e3ca45f682150e1e1eac114821d0022007c71b8e3500be181c4ac8485002900464ac848b1da1003600082ef017e)) (q (ReplayFast.packedGroup 2 0x8e40308013000201940198007001a00b2009c00b12c6152c0328964801b00d41f140079b1e02fa000cd8d0046001c39d80130576002c10987110e8a1c2438a800f000608ec19583f907ca0d3c0028023002a007c0008c5318ce05dc6464007801e121400780050046091c00a801f0002001c10b8f490452) (ReplayFast.packedGroup 1 0x360014029800f00060194003800920da002c123800102fe256400880ca8013003c0018065000e00248368246800f0ffc0058959048a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25697 : (runProg 6 (evenMask 217) (s25697,get4 s25697 0) p25697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h32 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25697 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4378 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z791 79),(R (R Z5738 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 Z1864 108),(R (R Z6616 u101 101) u110 110),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z3062 127),Z7577,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4916,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),Z5978,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2274 108),Z6830,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z462,(R Z5124 u120 120),Z462,Z462⟩,⟨(R Z1340 u82 82),(R Z6132 u98 98),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u113 Z2530 113),(R Z7006 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R u15 Z622 15),(R Z5417 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z6346,Z1510,Z1510⟩,⟨(R u63 Z2814 63),(R Z7227 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z5774,Z935,Z935⟩,⟨(R u104 Z2013 104),(R Z6720 u70 70),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u108 Z3109 108),(R Z7633 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z300,Z4971,Z300,Z300⟩,⟨Z1260,Z6028,Z1260,Z1260⟩,⟨Z2318,(R Z6862 u101 101),Z2318,Z2318⟩,(R u63 Z3266 63)⟩,⟨⟨(R u106 Z501 106),Z5182,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1389,(R Z6190 u82 82),Z1389,Z1389⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7057,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3525⟩,⟨⟨Z684,(R (R Z5521 u32 32) u96 96),Z684,Z684⟩,⟨Z1553,Z6448,Z1553,Z1553⟩,⟨(R u49 Z2920 49),(R (R Z7251 u82 82) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5863 u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2105 u42 42),(R Z6752 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3140 63),(R Z7684 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5010 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z6059 u70 70),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6916 u70 70) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327⟩,⟨⟨(R u79 Z550 79),(R Z5332 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),(R Z6230 u82 82),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2635 113),(R Z7118 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5587 u32 32) u96 96),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1736 u42 42),Z6500,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2978,(R Z7343 u98 98),Z2978,Z2978⟩,Z3849⟩⟩,⟨⟨⟨Z141,(R (R Z4854 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1071 u86 86),(R Z5915 u98 98),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2204,(R Z6785 u101 101),Z2204,Z2204⟩,⟨Z3200,(R (R Z7733 u98 98) u101 101),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),(R Z5086 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z6098 u70 70),Z1307,Z1307⟩,⟨(R u49 Z2509 49),(R Z6973 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨Z594,(R (R (R Z5369 u32 32) u86 86) u96 96),Z594,Z594⟩,⟨Z1483,Z6282,Z1483,Z1483⟩,⟨(R u49 Z2712 49),(R Z7179 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3684⟩,⟨⟨(R u79 Z752 79),(R (R Z5661 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,(R (R Z6556 u98 98) u110 110),Z1815,Z1815⟩,⟨(R u106 Z3007 106),(R Z7434 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4514 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5742 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z6660 u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3073,Z7585,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z207 1),Z4920,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),Z5986,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6836,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z5140 u32 32) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1356,Z6148,Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R (R Z7031 u70 70) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u79 Z647 79),(R (R Z5432 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,Z6406,Z1520,Z1520⟩,⟨(R u127 Z2846 127),(R Z7232 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4548 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),Z5782,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6725 u70 70),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u108 Z3113 108),(R Z7639 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4976 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1267,(R (R Z6034 u70 70) u82 82),Z1267,Z1267⟩,⟨(R Z2344 u110 110),(R (R Z6884 u70 70) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u106 Z505 106),(R Z5191 u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,(R Z6198 u82 82),Z1394,Z1394⟩,⟨(R u49 Z2595 49),(R Z7072 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3553⟩,⟨⟨Z690,(R (R Z5537 u32 32) u96 96),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6454 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2932 49),(R (R Z7261 u82 82) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4798 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,(R Z5870 u120 120),Z1023,Z1023⟩,⟨(R u106 Z2113 106),(R Z6758 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3154 127),(R (R Z7693 u98 98) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,Z5034,Z364,Z364⟩,⟨Z1295,(R (R Z6064 u70 70) u98 98),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6934 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3353⟩,⟨⟨Z562,(R (R Z5337 u86 86) u120 120),Z562,Z562⟩,⟨(R Z1443 u96 96),Z6244,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2655,(R Z7128 u98 98),Z2655,Z2655⟩,Z3642⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1774,Z6522,Z1774,Z1774⟩,⟨(R Z2990 u42 42),Z7411,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4858 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1081,Z5942,Z1081,Z1081⟩,⟨(R u108 Z2217 108),Z6809,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u118 Z3214 118),(R Z7767 u98 98),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u1 Z424 1),Z5092,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1318,(R Z6103 u82 82),Z1318,Z1318⟩,⟨(R u49 Z2515 49),(R Z6981 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨Z602,(R Z5377 u86 86),Z602,Z602⟩,⟨Z1493,Z6298,Z1493,Z1493⟩,⟨(R Z2724 u54 54),(R (R Z7192 u82 82) u98 98),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3699⟩,⟨⟨(R u79 Z757 79),(R (R Z5711 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1822,(R Z6567 u98 98),Z1822,Z1822⟩,⟨(R u106 Z3011 106),(R Z7444 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4522 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z6700 u110 110),Z1897,Z1897⟩,⟨(R Z3094 u44 44),(R Z7591 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),(R Z4948 u86 86),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5994,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2287 108),(R Z6842 u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z488,(R (R (R Z5145 u32 32) u96 96) u120 120),Z488,Z488⟩,⟨Z1369,Z6168,Z1369,Z1369⟩,⟨(R u113 Z2540 113),(R Z7040 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨(R u79 Z658 79),(R (R Z5460 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z6414,Z1536,Z1536⟩,⟨(R u127 Z2852 127),(R (R Z7238 u82 82) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4740 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5788,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6735,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3119,(R (R Z7644 u98 98) u101 101),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z328 79),Z4981,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,(R Z6042 u70 70),Z1282,Z1282⟩,⟨Z2358,(R Z6900 u70 70),Z2358,Z2358⟩,Z3317⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,(R (R Z6204 u82 82) u101 101),Z1410,Z1410⟩,⟨(R u49 Z2610 49),(R Z7097 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3582⟩,⟨⟨Z694,(R (R Z5541 u32 32) u96 96),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6480 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2947 113),(R (R Z7287 u82 82) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,Z5875,Z1044,Z1044⟩,⟨Z2135,Z6768,Z2135,Z2135⟩,⟨(R u127 Z3165 127),Z7702,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5052,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1299,(R Z6078 u70 70),Z1299,Z1299⟩,⟨Z2470,(R Z6943 u70 70),Z2470,Z2470⟩,Z3372⟩,⟨⟨Z576,(R Z5348 u86 86),Z576,Z576⟩,⟨Z1468,Z6252,Z1468,Z1468⟩,⟨Z2681,Z7144,Z2681,Z2681⟩,Z3654⟩,⟨⟨(R u79 Z744 79),Z5639,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R Z6536 u98 98),Z1789,Z1789⟩,⟨Z2995,Z7423,Z2995,Z2995⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4897,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5958,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u108 Z2224 108),(R Z6819 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3226 u110 110)⟩,⟨⟨(R u65 Z440 65),Z5105,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,Z6110,Z1326,Z1326⟩,⟨(R u49 Z2520 49),(R (R Z6988 u70 70) u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3434⟩,⟨⟨(R u108 Z607 108),(R Z5395 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1497,Z6306,Z1497,Z1497⟩,⟨(R u113 Z2739 113),(R Z7201 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),(R (R Z5715 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6588 u110 110),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z3037 63),(R Z7453 u101 101),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4257 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4532 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5751 u32 32) u96 96) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z6714 u70 70) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3101,Z7604,Z3101,Z3101⟩⟩,⟨⟨Z268,(R (R Z4955 u32 32) u96 96),Z268,Z268⟩,⟨Z1241,(R Z6016 u110 110),Z1241,Z1241⟩,⟨Z2302,(R Z6848 u101 101),Z2302,Z2302⟩,(R u127 Z3261 127)⟩,⟨⟨(R u106 Z495 106),Z5153,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,(R Z6182 u82 82),Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R Z7044 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3505⟩,⟨⟨Z671,Z5472,Z671,Z671⟩,⟨(R Z1549 u96 96),(R Z6436 u110 110),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7245 u82 82),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4757 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5832 u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨(R u63 Z3128 63),(R Z7656 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5006 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z6052 u70 70),Z1287,Z1287⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z6907 u70 70) u82 82) u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3323⟩,⟨⟨(R u15 Z531 15),(R Z5327 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1422 84),(R (R Z6219 u82 82) u110 110),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2624 113),Z7107,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3602⟩,⟨⟨(R Z718 u70 70),Z5550,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6492,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2956 113),(R Z7297 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4838 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R Z5887 u82 82),Z1063,Z1063⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6781,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3183,Z7720,Z3183,Z3183⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1303,(R (R Z6087 u70 70) u110 110),Z1303,Z1303⟩,⟨(R Z2478 u40 40),(R (R Z6967 u70 70) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3380⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5363 u32 32) u86 86) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1479,Z6260,Z1479,Z1479⟩,⟨(R u84 Z2689 84),Z7171,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3668⟩,⟨⟨(R u79 Z748 79),(R (R Z5655 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z6546 u98 98),Z1810,Z1810⟩,⟨(R u106 Z3003 106),Z7428,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4907,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1150 u24 24),Z5966,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6825 u110 110),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z450 65),(R Z5112 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1335 u82 82),Z6124,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u113 Z2526 113),(R (R Z6995 u70 70) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨Z612,(R Z5411 u86 86),Z612,Z612⟩,⟨Z1506,(R Z6318 u101 101),Z1506,Z1506⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z7218 u82 82),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩,Z3733⟩,⟨⟨(R u79 Z785 79),(R (R Z5728 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1852 108),Z6600,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z3051 127),(R Z7485 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4271 u32 32) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4470 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u96 96),(R (R Z5739 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1885,(R Z6620 u101 101),Z1885,Z1885⟩,⟨(R u127 Z3063 127),(R Z7578 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4917,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z5980,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2275 108),(R Z6831 u101 101),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3250 127)⟩,⟨⟨Z471,Z5125,Z471,Z471⟩,⟨Z1341,Z6136,Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R Z7008 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩,⟨⟨(R u15 Z634 15),(R (R Z5420 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,Z6348,Z1517,Z1517⟩,⟨(R u63 Z2815 63),(R (R Z7228 u82 82) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3745⟩⟩,⟨⟨⟨Z35,(R (R (R Z4543 u32 32) u96 96) u120 120),Z35,Z35⟩,⟨(R Z939 u20 20),Z5775,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2029 u101 101),(R (R Z6721 u70 70) u98 98),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3110,Z7634,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z302 15),Z4973,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1262,(R Z6030 u70 70),Z1262,Z1262⟩,⟨Z2319,Z6873,Z2319,Z2319⟩,(R u63 Z3267 63)⟩,⟨⟨Z502,(R Z5184 u120 120),Z502,Z502⟩,⟨Z1390,(R Z6192 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2569 113),Z7067,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3528⟩,⟨⟨Z686,(R (R Z5532 u32 32) u96 96),Z686,Z686⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6450,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2921 49),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4789 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5864,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2107 u42 42),(R Z6753 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3151 127),(R Z7688 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,(R (R Z5011 u32 32) u96 96),Z349,Z349⟩,⟨Z1292,(R Z6060 u70 70),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6917 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3328⟩,⟨⟨(R u79 Z555 79),(R Z5334 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1434 84),(R Z6231 u82 82),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2636 113),Z7119,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5598 u32 32) u96 96),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6504 u101 101),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2986 u42 42),Z7344,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3854⟩⟩,⟨⟨⟨Z148,(R (R Z4855 u32 32) u96 96),Z148,Z148⟩,⟨(R Z1072 u86 86),Z5918,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2210 u44 44),Z6790,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3201 u54 54),(R (R Z7737 u98 98) u110 110),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5087 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R Z6099 u70 70),Z1308,Z1308⟩,⟨(R u49 Z2510 49),(R (R Z6974 u70 70) u101 101),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1490,Z6284,Z1490,Z1490⟩,⟨(R u49 Z2717 49),(R (R Z7184 u82 82) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3686⟩,⟨⟨(R u79 Z753 79),(R (R Z5662 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z6558 u98 98),Z1817,Z1817⟩,⟨(R u106 Z3008 106),(R Z7440 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4515 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5743 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z6664,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3075,Z7587,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z213 1),(R Z4938 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),Z5988,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6838,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5142 u32 32) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1364,(R Z6156 u110 110),Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R (R Z7033 u70 70) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R u79 Z648 79),(R (R Z5443 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1522 u32 32),Z6408,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u127 Z2847 127),(R (R Z7234 u82 82) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4552 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z949 84),(R Z5783 u120 120),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2061 104),(R (R Z6727 u70 70) u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u108 Z3114 108),Z7640,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4977,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1268,(R (R Z6035 u70 70) u82 82),Z1268,Z1268⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6889 u70 70),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,(R u127 Z3291 127)⟩,⟨⟨Z506,Z5192,Z506,Z506⟩,⟨Z1397,(R Z6200 u82 82),Z1397,Z1397⟩,⟨(R u49 Z2596 49),Z7081,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3555⟩,⟨⟨Z691,(R (R Z5538 u32 32) u96 96),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6456 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2940 113),(R Z7262 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4803,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,Z5871,Z1025,Z1025⟩,⟨(R u106 Z2115 106),(R (R Z6760 u82 82) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3162 127),(R Z7694 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z375 u40 40),Z5047,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1296,(R Z6068 u70 70),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6936 u70 70) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3355⟩,⟨⟨Z565,(R Z5339 u86 86),Z565,Z565⟩,⟨Z1447,Z6246,Z1447,Z1447⟩,⟨Z2664,(R Z7134 u98 98),Z2664,Z2664⟩,Z3647⟩,⟨⟨(R u15 Z741 15),(R (R Z5606 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,Z6524,Z1782,Z1782⟩,⟨(R Z2991 u42 42),Z7412,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3863⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z5943,Z1082,Z1082⟩,⟨(R u108 Z2218 108),Z6815,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3216,(R Z7791 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),Z5094,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1320,(R Z6104 u82 82),Z1320,Z1320⟩,⟨(R u49 Z2516 49),(R (R Z6982 u70 70) u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3418⟩,⟨⟨Z603,(R Z5378 u86 86),Z603,Z603⟩,⟨Z1494,Z6301,Z1494,Z1494⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7194 u82 82) u101 101),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3701⟩,⟨⟨Z758,(R (R Z5712 u32 32) u96 96),Z758,Z758⟩,⟨Z1828,(R Z6568 u98 98),Z1828,Z1828⟩,⟨Z3013,(R (R Z7445 u98 98) u101 101),Z3013,Z3013⟩,(R (R Z4080 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4523 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),(R (R Z5748 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1977,Z6706,Z1977,Z1977⟩,⟨(R Z3096 u44 44),(R Z7594 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z250,(R (R Z4949 u86 86) u120 120),Z250,Z250⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),Z5996,(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R u108 Z2293 108),(R (R Z6844 u98 98) u110 110),(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u106 Z489 106),(R (R Z5146 u32 32) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1370,(R Z6170 u82 82),Z1370,Z1370⟩,⟨Z2541,(R Z7041 u82 82),Z2541,Z2541⟩,Z3496⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5461 u32 32) u96 96) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1545,Z6416,Z1545,Z1545⟩,⟨(R Z2855 u120 120),(R (R Z7240 u82 82) u101 101),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4746,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z5824,Z962,Z962⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6737,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3124,(R (R Z7648 u98 98) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4991 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,(R Z6043 u70 70),Z1283,Z1283⟩,⟨Z2364,(R (R Z6901 u70 70) u82 82),Z2364,Z2364⟩,Z3318⟩,⟨⟨(R u15 Z519 15),(R Z5317 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z6210 u82 82),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u113 Z2621 113),Z7098,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3585⟩,⟨⟨Z695,Z5543,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6482,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2952 113),(R (R Z7289 u82 82) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4822,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1046,(R Z5879 u70 70),Z1046,Z1046⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6769 u98 98),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3166 127),Z7704,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5053,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1300,(R Z6079 u70 70),Z1300,Z1300⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6959 u70 70),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3375⟩,⟨⟨Z577,(R Z5351 u86 86),Z577,Z577⟩,⟨Z1471,(R Z6254 u98 98),Z1471,Z1471⟩,⟨(R u84 Z2682 84),(R Z7151 u101 101),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3661⟩,⟨⟨(R u79 Z745 79),Z5641,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R (R Z6538 u98 98) u101 101),Z1799,Z1799⟩,⟨(R u106 Z2997 106),(R Z7424 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4898 u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1129,Z5960,Z1129,Z1129⟩,⟨(R u108 Z2225 108),Z6820,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z446 65),Z5107,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z6112,Z1327,Z1327⟩,⟨(R u49 Z2522 49),(R Z6989 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3436⟩,⟨⟨(R u108 Z609 108),(R Z5406 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1499,(R Z6310 u98 98),Z1499,Z1499⟩,⟨(R u113 Z2744 113),(R Z7215 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3721⟩,⟨⟨(R u15 Z763 15),(R (R Z5716 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6590,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u127 Z3045 127),Z7458,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4259 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4538 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z889,(R (R Z5752 u32 32) u96 96),Z889,Z889⟩,⟨(R Z2002 u40 40),(R Z6716 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u108 Z3105 108),(R Z7611 u101 101),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z269 u38 38),Z4967,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1247,Z6018,Z1247,Z1247⟩,⟨Z2303,(R Z6852 u110 110),Z2303,Z2303⟩,(R u127 Z3263 127)⟩,⟨⟨(R u106 Z498 106),Z5156,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1382,(R Z6184 u82 82),Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R (R Z7045 u82 82) u101 101),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506⟩,⟨⟨Z678,(R (R Z5510 u32 32) u96 96),Z678,Z678⟩,⟨(R (R Z1550 u86 86) u96 96),Z6438,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7247 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3771⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4763,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5853,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2096,Z6747,Z2096,Z2096⟩,⟨(R u63 Z3137 63),Z7657,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5007 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R Z6054 u70 70),Z1288,Z1288⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6908 u70 70) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3324⟩,⟨⟨(R u79 Z539 79),(R Z5328 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,(R (R Z6220 u82 82) u110 110),Z1423,Z1423⟩,⟨(R u113 Z2632 113),(R Z7108 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5577,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6494 u98 98),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2958 113),(R Z7299 u101 101),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4849 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,Z5890,Z1064,Z1064⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z6782,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3189,(R Z7727 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5078 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1304,(R (R Z6088 u70 70) u110 110),Z1304,Z1304⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6970 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3392⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5365 u32 32) u86 86) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1480,(R Z6264 u101 101),Z1480,Z1480⟩,⟨(R u84 Z2693 84),(R Z7173 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3670⟩,⟨⟨(R u79 Z749 79),(R (R Z5657 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,(R Z6547 u98 98),Z1812,Z1812⟩,⟨Z3004,(R Z7430 u110 110),Z3004,Z3004⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4909,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),Z5968,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6826,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z452 65),Z5115,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1336 u82 82),Z6128,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u113 Z2527 113),(R (R (R Z6997 u70 70) u98 98) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3455⟩,⟨⟨Z618,(R Z5413 u86 86),Z618,Z618⟩,⟨Z1507,(R Z6336 u110 110),Z1507,Z1507⟩,⟨Z2806,(R (R Z7223 u82 82) u110 110),Z2806,Z2806⟩,Z3737⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1853 108),(R Z6607 u101 101),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z3056 127),Z7487,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4272 u32 32) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4472 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,(R Z6627 u101 101),Z1886,Z1886⟩,⟨Z3068,(R Z7580 u101 101),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z201 1),(R Z4918 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z5982,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6833,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3251 127)⟩,⟨⟨Z480,(R (R Z5127 u32 32) u96 96),Z480,Z480⟩,⟨Z1343,(R Z6139 u101 101),Z1343,Z1343⟩,⟨(R u113 Z2532 113),(R (R Z7015 u70 70) u101 101),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R u79 Z645 79),Z5421,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,Z6402,Z1518,Z1518⟩,⟨(R u63 Z2820 63),(R Z7229 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5779,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6722 u70 70),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u108 Z3111 108),(R Z7635 u101 101),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z305 15),Z4974,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1264,(R Z6031 u70 70),Z1264,Z1264⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6878 u110 110),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u106 Z503 106),(R Z5187 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1392,(R (R Z6194 u82 82) u98 98),Z1392,Z1392⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7070,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3536⟩,⟨⟨Z688,(R (R Z5534 u32 32) u96 96),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6452,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2929 49),(R (R Z7254 u82 82) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4795 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5867 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2108 u42 42),(R (R Z6754 u82 82) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7689 u98 98) u101 101),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,Z5015,Z353,Z353⟩,⟨Z1293,(R (R Z6062 u70 70) u98 98),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6921 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R u79 Z556 79),(R Z5335 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1435 84),(R Z6232 u82 82),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2645,Z7125,Z2645,Z2645⟩,Z3639⟩,⟨⟨(R u15 Z728 15),(R (R Z5600 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R Z2988 u42 42),(R Z7349 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3858⟩⟩,⟨⟨⟨Z156,(R (R (R Z4856 u32 32) u96 96) u120 120),Z156,Z156⟩,⟨(R Z1074 u86 86),(R Z5922 u101 101),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u44 44),Z6806,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u118 Z3208 118),(R Z7740 u98 98),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u1 Z421 1),Z5088,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1315,(R Z6100 u70 70),Z1315,Z1315⟩,⟨(R u49 Z2511 49),(R Z6976 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3399⟩,⟨⟨(R u108 Z600 108),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1491,Z6290,Z1491,Z1491⟩,⟨(R u49 Z2718 49),(R Z7190 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3688⟩,⟨⟨(R u79 Z754 79),Z5667,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,(R Z6560 u98 98),Z1818,Z1818⟩,⟨Z3009,Z7441,Z3009,Z3009⟩,(R (R Z4006 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4516 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z6672,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3082,(R Z7588 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R Z5990 u98 98),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6839 u98 98),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z5143 u32 32) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1366,Z6160,Z1366,Z1366⟩,⟨(R u113 Z2536 113),(R Z7035 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),(R (R Z5454 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1532,(R Z6410 u98 98),Z1532,Z1532⟩,⟨(R u127 Z2849 127),(R Z7235 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z5784,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2063 104),(R Z6728 u70 70),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u108 Z3116 108),Z7642,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4978,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,(R (R Z6036 u70 70) u82 82),Z1273,Z1273⟩,⟨Z2351,(R Z6890 u70 70),Z2351,Z2351⟩,(R u127 Z3293 127)⟩,⟨⟨Z512,(R Z5313 u86 86),Z512,Z512⟩,⟨Z1398,(R (R Z6202 u82 82) u101 101),Z1398,Z1398⟩,⟨(R u49 Z2597 49),Z7095,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨Z692,(R (R (R Z5539 u32 32) u96 96) u120 120),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6460,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2943 113),(R Z7264 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4815 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R Z5872 u120 120),Z1026,Z1026⟩,⟨(R u106 Z2116 106),(R Z6761 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3163 127),(R Z7696 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5049,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1297,(R (R Z6071 u70 70) u101 101),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6938 u70 70) u101 101),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨Z567,(R Z5340 u86 86),Z567,Z567⟩,⟨Z1452,Z6248,Z1452,Z1452⟩,⟨(R Z2670 u20 20),(R Z7136 u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3649⟩,⟨⟨(R u79 Z742 79),(R (R Z5607 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z6532,Z1783,Z1783⟩,⟨Z2992,(R Z7419 u110 110),Z2992,Z2992⟩,Z3864⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4882,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1084,(R Z5954 u70 70),Z1084,Z1084⟩,⟨(R u108 Z2219 108),Z6817,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u118 Z3218 118),Z7795,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u65 Z434 65),Z5102,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z6106,Z1321,Z1321⟩,⟨(R u49 Z2517 49),(R (R Z6984 u70 70) u101 101),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3420⟩,⟨⟨(R u108 Z604 108),(R Z5380 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1495,Z6302,Z1495,Z1495⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7198 u82 82) u110 110),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3703⟩,⟨⟨(R u15 Z759 15),(R (R Z5713 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1834,(R Z6572 u101 101),Z1834,Z1834⟩,⟨(R u63 Z3024 63),(R Z7450 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4524 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z886 u20 20),(R (R Z5749 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1989,Z6708,Z1989,Z1989⟩,⟨Z3099,(R Z7596 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z259,(R Z4950 u86 86),Z259,Z259⟩,⟨Z1235,(R Z6000 u101 101),Z1235,Z1235⟩,⟨Z2295,(R Z6845 u98 98),Z2295,Z2295⟩,(R u127 Z3259 127)⟩,⟨⟨Z491,(R (R Z5147 u32 32) u96 96),Z491,Z491⟩,⟨Z1371,(R Z6172 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2543 49),(R Z7042 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),(R (R Z5462 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6418 u101 101),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7242 u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5828,Z969,Z969⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6738 u98 98),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3126 63),(R Z7649 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5002 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,(R Z6050 u70 70),Z1285,Z1285⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6905 u70 70) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3319⟩,⟨⟨(R u15 Z524 15),(R Z5319 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1418 u20 20),(R Z6212 u82 82),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2622 113),Z7104,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3589⟩,⟨⟨Z703,Z5546,Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6484,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2953 113),(R Z7291 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1048,Z5882,Z1048,Z1048⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6771 u101 101),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3175,(R Z7709 u101 101),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z385 88),Z5056,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1301,(R Z6080 u70 70),Z1301,Z1301⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6960 u70 70),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3376⟩,⟨⟨Z579,(R (R (R Z5352 u32 32) u86 86) u96 96),Z579,Z579⟩,⟨Z1473,(R Z6256 u98 98),Z1473,Z1473⟩,⟨(R u84 Z2683 84),Z7162,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3665⟩,⟨⟨(R u79 Z746 79),(R Z5647 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R (R Z6539 u98 98) u101 101),Z1808,Z1808⟩,⟨Z2998,Z7425,Z2998,Z2998⟩,Z3875⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4900,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1141,(R Z5962 u82 82),Z1141,Z1141⟩,⟨Z2241,(R Z6821 u101 101),Z2241,Z2241⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z447 65),Z5110,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z6118,Z1330,Z1330⟩,⟨(R u49 Z2524 49),(R Z6991 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R u108 Z610 108),(R Z5407 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1500,(R Z6312 u98 98),Z1500,Z1500⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z7216 u82 82),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3722⟩,⟨⟨(R u15 Z765 15),(R (R Z5726 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1850 104),Z6592,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z3049 127),(R Z7465 u101 101),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4263 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4540 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5762,Z917,Z917⟩,⟨(R u104 Z2009 104),(R Z6718 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u108 Z3107 108),(R Z7629 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4968 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1257,Z6020,Z1257,Z1257⟩,⟨Z2304,Z6855,Z2304,Z2304⟩,Z3264⟩,⟨⟨Z499,Z5166,Z499,Z499⟩,⟨Z1387,(R Z6186 u82 82),Z1387,Z1387⟩,⟨(R u49 Z2550 49),(R Z7050 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨Z679,Z5511,Z679,Z679⟩,⟨(R Z1551 u86 86),Z6440,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z7248 u82 82) u98 98),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4764,Z88,Z88⟩,⟨(R u84 Z1004 84),Z5855,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,(R Z6749 u82 82),Z2099,Z2099⟩,⟨(R u63 Z3138 63),(R Z7674 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5008 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R Z6056 u70 70),Z1289,Z1289⟩,⟨Z2401,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2401,Z2401⟩,Z3325⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5329 u32 32) u86 86) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1424,(R Z6222 u82 82),Z1424,Z1424⟩,⟨(R u113 Z2633 113),(R Z7114 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R Z720 u110 110),Z5583,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6496 u98 98),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2961,Z7321,Z2961,Z2961⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4851 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,Z5891,Z1065,Z1065⟩,⟨Z2189,(R Z6783 u98 98),Z2189,Z2189⟩,⟨Z3196,(R Z7729 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5083 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1305,(R Z6090 u70 70),Z1305,Z1305⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6971 u70 70),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3393⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5367 u32 32) u86 86) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1481,Z6272,Z1481,Z1481⟩,⟨(R Z2694 u120 120),(R Z7177 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),(R (R Z5659 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z6548 u98 98),Z1813,Z1813⟩,⟨(R u106 Z3005 106),Z7431,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3883⟩⟩,⟨⟨⟨Z189,(R (R Z4910 u32 32) u96 96),Z189,Z189⟩,⟨(R Z1154 u24 24),Z5970,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6828,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3247 63)⟩,⟨⟨Z455,(R (R Z5116 u32 32) u96 96),Z455,Z455⟩,⟨(R Z1338 u82 82),(R Z6130 u98 98),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2528 113),(R (R Z6998 u70 70) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩,⟨⟨(R u15 Z620 15),(R Z5414 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1508,Z6338,Z1508,Z1508⟩,⟨(R u63 Z2808 63),(R Z7224 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3739⟩,⟨⟨(R u79 Z788 79),(R (R Z5730 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z6608 u101 101),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z3057 127),Z7567,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4326 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4513 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5741 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,(R Z6628 u101 101),Z1891,Z1891⟩,⟨Z3071,(R Z7584 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z206 1),Z4919,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),Z5984,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6835 u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z5138 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1349,(R Z6140 u101 101),Z1349,Z1349⟩,⟨(R u113 Z2533 113),(R Z7024 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨(R u79 Z646 79),Z5430,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,Z6404,Z1519,Z1519⟩,⟨(R u63 Z2826 63),(R (R Z7230 u82 82) u101 101),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4546 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z5781,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6723 u70 70) u101 101),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3112,Z7637,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z308 15),Z4975,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1265,(R Z6032 u70 70),Z1265,Z1265⟩,⟨(R (R Z2343 u101 101) u110 110),Z6882,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u106 Z504 106),Z5189,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1393,(R (R Z6196 u82 82) u98 98),Z1393,Z1393⟩,⟨Z2594,Z7071,Z2594,Z2594⟩,Z3542⟩,⟨⟨Z689,(R (R Z5536 u32 32) u96 96),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6453 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2930 49),(R (R Z7256 u82 82) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4797 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5868,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2110 106),(R Z6755 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3153 127),(R Z7691 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z354,Z5031,Z354,Z354⟩,⟨Z1294,(R (R Z6063 u70 70) u98 98),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6922 u70 70) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R Z5336 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1440 84),Z6242,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2647,Z7127,Z2647,Z2647⟩,Z3641⟩,⟨⟨(R u15 Z732 15),(R (R Z5604 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R Z6520 u110 110),Z1770,Z1770⟩,⟨(R Z2989 u42 42),Z7352,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3860⟩⟩,⟨⟨⟨Z159,(R (R Z4857 u32 32) u96 96),Z159,Z159⟩,⟨Z1075,Z5930,Z1075,Z1075⟩,⟨(R Z2214 u44 44),(R Z6808 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u118 Z3212 118),(R (R Z7763 u98 98) u110 110),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u1 Z423 1),Z5089,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1317,(R Z6102 u82 82),Z1317,Z1317⟩,⟨(R u49 Z2514 49),(R (R Z6978 u70 70) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨(R u108 Z601 108),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1492,Z6292,Z1492,Z1492⟩,⟨(R u49 Z2719 49),(R Z7191 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩,⟨⟨(R u79 Z755 79),(R (R Z5709 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1821,(R Z6566 u98 98),Z1821,Z1821⟩,⟨(R u106 Z3010 106),Z7443,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R (R Z4008 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4521 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5746 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R Z6692 u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3086,(R (R Z7589 u98 98) u101 101),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z237 65),(R Z4947 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z5992 u98 98),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6840 u98 98) u101 101),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z5144 u32 32) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1367,Z6166,Z1367,Z1367⟩,⟨(R u113 Z2538 113),(R Z7038 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩,⟨⟨(R u79 Z657 79),(R (R Z5456 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1533,(R Z6412 u98 98),Z1533,Z1533⟩,⟨(R u127 Z2850 127),(R Z7237 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z951 84),Z5785,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2065 104),(R Z6731 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u108 Z3117 108),(R Z7643 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4980 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z6040 u70 70),Z1274,Z1274⟩,⟨Z2352,(R (R Z6891 u70 70) u98 98),Z2352,Z2352⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u15 Z513 15),(R Z5314 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,(R (R Z6203 u82 82) u101 101),Z1404,Z1404⟩,⟨(R u49 Z2598 49),Z7096,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3578⟩,⟨⟨Z693,(R (R Z5540 u32 32) u96 96),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6472,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7280 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5874,Z1038,Z1038⟩,⟨(R u106 Z2119 106),(R Z6763 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3164 127),(R Z7701 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5050,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,(R (R Z6072 u70 70) u101 101),Z1298,Z1298⟩,⟨Z2454,(R (R Z6942 u70 70) u110 110),Z2454,Z2454⟩,Z3359⟩,⟨⟨Z568,(R (R (R Z5341 u32 32) u86 86) u96 96),Z568,Z568⟩,⟨Z1464,Z6250,Z1464,Z1464⟩,⟨(R Z2671 u20 20),Z7142,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3651⟩,⟨⟨(R u79 Z743 79),Z5611,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z6534 u98 98),Z1788,Z1788⟩,⟨(R u106 Z2994 106),Z7422,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3866⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4894,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1093,(R Z5956 u70 70),Z1093,Z1093⟩,⟨(R u108 Z2223 108),Z6818,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u118 Z3221 118)⟩,⟨⟨(R u65 Z437 65),(R (R Z5104 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,Z6108,Z1324,Z1324⟩,⟨(R u49 Z2518 49),(R Z6986 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u108 Z606 108),(R Z5381 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1496,Z6304,Z1496,Z1496⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7199 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3716⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5714 u32 32) u96 96) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6580,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z3025 63),(R Z7452 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4530 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5750 u32 32) u96 96) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1990,(R Z6713 u70 70),Z1990,Z1990⟩,⟨(R u108 Z3100 108),Z7602,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z261,(R Z4951 u86 86),Z261,Z261⟩,⟨Z1236,Z6008,Z1236,Z1236⟩,⟨Z2300,(R Z6847 u98 98),Z2300,Z2300⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z492 106),Z5152,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1376,(R Z6174 u82 82),Z1376,Z1376⟩,⟨(R u49 Z2544 49),(R (R Z7043 u82 82) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨Z669,Z5469,Z669,Z669⟩,⟨(R (R Z1548 u86 86) u96 96),Z6428,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R Z7244 u82 82) u110 110),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4755,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5830,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6739,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u63 Z3127 63),(R Z7651 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5004 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,(R Z6051 u70 70),Z1286,Z1286⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6906 u70 70) u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3320⟩,⟨⟨(R u15 Z525 15),(R Z5323 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z6218 u82 82) u110 110),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2623 113),Z7106,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3596⟩,⟨⟨Z709,Z5547,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6490,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2955 113),Z7296,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4827 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1049,(R Z5886 u82 82),Z1049,Z1049⟩,⟨(R u106 Z2172 106),Z6773,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3177,(R Z7711 u101 101),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5074 u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,(R (R Z6086 u70 70) u110 110),Z1302,Z1302⟩,⟨(R Z2477 u44 44),(R (R Z6961 u70 70) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3378⟩,⟨⟨(R Z587 u44 44),(R (R Z5360 u86 86) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1478,Z6258,Z1478,Z1478⟩,⟨(R u84 Z2688 84),(R Z7169 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3666⟩,⟨⟨(R u79 Z747 79),(R (R Z5653 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z6540 u98 98) u101 101),Z1809,Z1809⟩,⟨Z3002,(R Z7426 u101 101),Z3002,Z3002⟩,Z3879⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4905 u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1142,(R Z5964 u82 82),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6823,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z449 65),Z5111,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,Z6120,Z1333,Z1333⟩,⟨(R u113 Z2525 113),(R (R Z6992 u70 70) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3439⟩,⟨⟨(R u108 Z611 108),(R Z5408 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1505,Z6314,Z1505,Z1505⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R Z7217 u82 82) u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3724⟩,⟨⟨(R u15 Z767 15),(R (R Z5727 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1851 104),Z6598,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z3050 127),(R Z7467 u101 101),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4270 u32 32) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z5763,Z934,Z934⟩,⟨(R u104 Z2010 104),(R Z6719 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3108,Z7631,Z3108,Z3108⟩⟩,⟨⟨(R Z272 u38 38),Z4969,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1259,Z6026,Z1259,Z1259⟩,⟨Z2314,(R Z6860 u101 101),Z2314,Z2314⟩,(R u63 Z3265 63)⟩,⟨⟨(R u106 Z500 106),Z5167,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1388,(R Z6188 u82 82),Z1388,Z1388⟩,⟨(R u49 Z2551 49),(R Z7052 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3519⟩,⟨⟨Z680,Z5515,Z680,Z680⟩,⟨(R (R Z1552 u86 86) u96 96),Z6446,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2912,(R (R (R Z7249 u82 82) u98 98) u101 101),Z2912,Z2912⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1006 84),(R Z5857 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2104 u42 42),(R Z6751 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3139 63),(R Z7682 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,(R Z6058 u70 70),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6914 u70 70) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3326⟩,⟨⟨(R u79 Z544 79),(R Z5330 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1428 84),(R Z6224 u82 82),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2634 113),Z7117,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5585 u120 120),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1735 u38 38),Z6498,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2965,Z7331,Z2965,Z2965⟩,Z3848⟩⟩,⟨⟨⟨Z139,(R (R Z4853 u32 32) u96 96),Z139,Z139⟩,⟨(R Z1070 u86 86),(R Z5914 u98 98),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2203,Z6784,Z2203,Z2203⟩,⟨(R Z3199 u54 54),Z7731,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z406,(R Z5084 u86 86),Z406,Z406⟩,⟨Z1306,(R Z6092 u70 70),Z1306,Z1306⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6972 u70 70) u98 98),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3394⟩,⟨⟨Z593,(R (R (R Z5368 u32 32) u86 86) u96 96),Z593,Z593⟩,⟨Z1482,(R Z6280 u110 110),Z1482,Z1482⟩,⟨Z2700,(R (R Z7178 u82 82) u98 98),Z2700,Z2700⟩,Z3683⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R (R Z6555 u98 98) u110 110),Z1814,Z1814⟩,⟨Z3006,Z7433,Z3006,Z3006⟩,Z3884⟩⟩,⟨⟨⟨Z194,Z4913,Z194,Z194⟩,⟨Z1155,Z5972,Z1155,Z1155⟩,⟨(R u108 Z2273 108),(R Z6829 u98 98),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z459,Z5117,Z459,Z459⟩,⟨(R Z1339 u82 82),(R Z6131 u98 98),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2529 113),(R (R Z7000 u70 70) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩,⟨⟨(R u15 Z621 15),(R (R Z5415 u86 86) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z6340,Z1509,Z1509⟩,⟨(R u63 Z2811 63),(R Z7226 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3741⟩,⟨⟨(R u79 Z789 79),(R (R Z5731 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z6615 u101 101) u110 110),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z3061 127),(R Z7568 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4328 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25697 ok25697)
