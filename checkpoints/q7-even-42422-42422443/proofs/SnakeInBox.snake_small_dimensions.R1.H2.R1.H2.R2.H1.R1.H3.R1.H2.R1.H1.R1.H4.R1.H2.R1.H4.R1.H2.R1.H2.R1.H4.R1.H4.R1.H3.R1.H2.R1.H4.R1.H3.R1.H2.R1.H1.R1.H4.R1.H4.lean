import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s14470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098953083654176776) (lf 57349) (lf 57349)) (lf 8486466157489704943750) (lf 113643749955257345633878072) (lf 1117002666804314128)) (node (node (lf 15944059559947) (lf 891794094777729044) (lf 15944059559947) (lf 15944059559947)) (lf 14832787653) (lf 3359007) (lf 113258019799080)) (node (node (lf 6107144219) (lf 1098986069003108388) (lf 6107144219) (lf 6107144219)) (lf 942181) (lf 3473761) (lf 990866691188293640)) (node (node (lf 32439284441139) (lf 1044943972181000248) (lf 32439284441139) (lf 32439284441139)) (lf 16040943819) (lf 10939121704) (lf 1098989367538212938))) (node (node (node (lf 1597587) (lf 990866692060708872) (lf 1597587) (lf 1597587)) (lf 13490512009) (lf 14020102025499227553884) (lf 7516520476)) (node (node (lf 1224996691971784716) (lf 8560090972305744085012) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 47834326425623) (lf 3359023) (lf 109959484866606)) (node (node (lf 86441664369572614215221262) (lf 1044926380263669798) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8929278100447367282850) (lf 3408241) (lf 7248535564)) (node (node (lf 64325255864341) (lf 891820485607211076) (lf 64325255864341) (lf 64325255864341)) (lf 1657395039200723048) (lf 123156241842222) (lf 74770548883464))) (node (node (node (lf 1105927) (lf 134148203511820) (lf 1105927) (lf 1105927)) (lf 7315628107) (lf 8658067553) (lf 981894675969933340)) (node (node (lf 7748434236364146507923) (lf 909808495837659156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120901705) (lf 3260743) (lf 113257214492724)) (node (node (lf 1466531) (lf 8560172053591711318066) (lf 1466531) (lf 1466531)) (lf 7047274567) (lf 3506553) (lf 111057050353700)) (node (node (lf 11585104751532957909018) (lf 1099005860212736104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2007157) (lf 3489890320) (lf 74772696563720))) (node (node (node (lf 2751602697) (lf 945863679390810124) (lf 2751602697) (lf 2751602697)) (lf 8781650092016033906830) (lf 3293449) (lf 7516569640)) (node (node (lf 14429642887) (lf 909824986230177828) (lf 14429642887) (lf 14429642887)) (lf 68725987057693) (lf 3342675) (lf 109959485194312)) (node (node (lf 22542605918217) (lf 990889780731117618) (lf 22542605918217) (lf 22542605918217)) (lf 62129453998121) (lf 100066497314832) (lf 945863680263340100)) (node (lf 13490495621) (lf 16712130775) (lf 123151745138704) (lf 7231925392399170682888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8117450172732132589576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 40136939708425) (lf 16712122600) (lf 113258019799056)) (node (node (lf 1946296333) (lf 1098959680723779604) (lf 1946296333) (lf 1946296333)) (lf 14161584277) (lf 3178789) (lf 123152819290152)) (node (node (lf 18143888187405) (lf 127550328864804) (lf 18143888187405) (lf 18143888187405)) (lf 106994141370981130044981282) (lf 3162467) (lf 1098953083654496264)) (node (node (lf 100067571941522) (lf 990907372917112888) (lf 100067571941522) (lf 100067571941522)) (lf 8389501035) (lf 117660831105064) (lf 115455969452114))) (node (node (node (lf 1409359877) (lf 882786895388639244) (lf 1409359877) (lf 1409359877)) (lf 15638012041) (lf 1007735) (lf 123151745138716)) (node (node (lf 3422724115) (lf 891794094777892884) (lf 3422724115) (lf 3422724115)) (lf 118211661586583) (lf 3424567) (lf 1117015860944044078)) (node (node (lf 122056126677134) (lf 7248216106) (lf 122056126677134) (lf 122056126677134)) (lf 7047258181) (lf 3506545) (lf 801722103908155412)) (node (node (lf 93696104730989123407757334) (lf 1044942872669519940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7852679251) (lf 107214598438966) (lf 74774038544392))) (node (node (node (lf 4765048839) (lf 97860293378060) (lf 4765048839) (lf 4765048839)) (lf 6241689613) (lf 3162371) (lf 113257214492700)) (node (node (lf 10182836931262867980292) (lf 9003001981259928535060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 104576584825608357357895706) (lf 3375437) (lf 1117012562409111604)) (node (node (lf 10773348927598900822020) (lf 8117459203021131530290) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16040927463) (lf 3416479) (lf 127550328922148)) (node (lf 1597507) (lf 13724936101522781798452) (lf 3489988624) (lf 1098953083654012936))) (node (node (node (lf 79791760605864921497911300) (lf 108858899480588) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1835214) (lf 3457297) (lf 109955995041832)) (node (node (lf 5972877333) (lf 1044932977064558628) (lf 5972877333) (lf 5972877333)) (lf 794719) (lf 3211609) (lf 1008923971792142422)) (node (node (lf 57727112241161) (lf 9003001997752602951730) (lf 57727112241161) (lf 57727112241161)) (lf 108807751456828358694338600) (lf 119859854393360) (lf 107759388057668)) (node (lf 56630687883271) (lf 16577781943) (lf 100059182432272) (lf 801715506368626696)))) (node (node (node (node (lf 1335429) (lf 8560181037701221892104) (lf 1335429) (lf 1335429)) (lf 57730333745221) (lf 8255332443) (lf 123152819290128)) (node (node (lf 5301723147) (lf 9002758786880050085908) (lf 5301723147) (lf 5301723147)) (lf 16443482261) (lf 3326245) (lf 136347764326440)) (node (node (lf 10478164982626875817996) (lf 7231925408891845099558) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1876163) (lf 3309923) (lf 97862910623756)) (node (node (lf 31339638579237) (lf 134148203937848) (lf 31339638579237) (lf 31339638579237)) (lf 7449927727) (lf 13087244328) (lf 7248535640))) (node (node (node (lf 2483134469) (lf 91262015537164) (lf 2483134469) (lf 2483134469)) (lf 129207314800843) (lf 974943) (lf 109955995041820)) (node (node (lf 5570453523) (lf 990873288056438804) (lf 5570453523) (lf 5570453523)) (lf 999917328870719638) (lf 3350935) (lf 136347764326446)) (node (node (lf 270353) (lf 97862440910898) (lf 270353) (lf 270353)) (lf 7315693605) (lf 3309941) (lf 909808494965243924)) (node (node (lf 3825655861) (lf 1044942872938086468) (lf 3825655861) (lf 3825655861)) (lf 16577896691) (lf 1117002669690388552) (lf 666607517547266056))) (node (node (node (lf 11208302727) (lf 111055640920076) (lf 11208302727) (lf 11208302727)) (lf 1495254456089526284) (lf 3285391) (lf 119854284357660)) (node (node (lf 188423) (lf 882796790993436708) (lf 188423) (lf 188423)) (lf 9224371956933029675162) (lf 3440975) (lf 136347495825460)) (node (node (lf 88859811084653856798556166) (lf 909824987169898546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040911047) (lf 3359103) (lf 1098969576328912934)) (node (lf 680003) (lf 136355885498596) (lf 123151745089552) (lf 747672312182259720))) (node (node (node (lf 13422895238) (lf 127550328864780) (lf 13422895238) (lf 13422895238)) (lf 63227757748243) (lf 3293461) (lf 8321925160)) (node (node (lf 5972959241) (lf 5906038820) (lf 5972959241) (lf 5972959241)) (lf 1843423) (lf 3391835) (lf 666607518017028104)) (node (node (lf 57728185999369) (lf 909834881834975288) (lf 57728185999369) (lf 57728185999369)) (lf 136355080093924) (lf 100066497314844) (lf 990900776048754758)) (node (lf 98531217821732469624815622) (lf 66528306077785) (lf 123151745187856) (lf 882780298319167496)))) (node (node (node (node (lf 1335431) (lf 9002920909869565952008) (lf 1335431) (lf 1335431)) (lf 13490512069) (lf 68727329366109) (lf 109955994943516)) (node (node (lf 113259295359110) (lf 7453286327881157722132) (lf 113259295359110) (lf 113259295359110)) (lf 134154513055892) (lf 3162411) (lf 8321925166)) (node (node (lf 221199) (lf 1044926379994841126) (lf 221199) (lf 221199)) (lf 1892515) (lf 3260777) (lf 115455096930316)) (node (node (lf 64324987412517) (lf 134148204101688) (lf 64324987412517) (lf 64324987412517)) (lf 62129856946281) (lf 10939220014) (lf 127550597431391))) (node (node (node (lf 4630814725) (lf 111055640756236) (lf 4630814725) (lf 4630814725)) (lf 1053955576127045770) (lf 2023663) (lf 7516618780)) (node (node (lf 14161207443) (lf 7453367392674450538516) (lf 14161207443) (lf 14161207443)) (lf 6510288983) (lf 3293509) (lf 136347495383092)) (node (node (lf 319523) (lf 7453367409167124955186) (lf 319523) (lf 319523)) (lf 16443580645) (lf 3408249) (lf 1044916484390510612)) (node (node (lf 3825639465) (lf 111057922883658) (lf 3825639465) (lf 3825639465)) (lf 16577880243) (lf 117660831416406) (lf 801715503818375176))) (node (node (node (lf 11208417415) (lf 7248216076) (lf 11208417415) (lf 11208417415)) (lf 16040714443) (lf 3350935) (lf 3892690984)) (node (node (lf 5838921751) (lf 97859890659364) (lf 5838921751) (lf 5838921751)) (lf 6241869853) (lf 3162451) (lf 8043708267617806041160)) (node (node (lf 126455045701766) (lf 945853784188928050) (lf 126455045701766) (lf 126455045701766)) (lf 15503777959) (lf 3506559) (lf 107758515421240)) (node (lf 1728707) (lf 7986798679) (lf 3490037776) (lf 74772696612872))) (node (node (node (lf 5033271307) (lf 127550597431308) (lf 5033271307) (lf 5033271307)) (lf 12470512453668770955282) (lf 3391773) (lf 1008916274136809512)) (node (node (lf 10330573028833030733832) (lf 909834881834975268) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 12987084341976450695200) (lf 3318163) (lf 909801897895477256)) (node (node (lf 61026049810471) (lf 1044942872669356088) (lf 61026049810471) (lf 61026049810471)) (lf 1925227) (lf 119859854393372) (lf 945866978798223434)) (node (lf 8486466157489772093634) (lf 113643749955258445950943288) (lf 109955995090960) (lf 74772696727560))))) (node (node (node (node (node (lf 155653) (lf 7305793433487435923464) (lf 155653) (lf 155653)) (lf 1646665) (lf 136905775554793) (lf 109959484866576)) (node (node (lf 1140957195) (lf 81369766330388) (lf 1140957195) (lf 1140957195)) (lf 16443482323) (lf 3440927) (lf 1008923970718318632)) (node (node (lf 3959644179) (lf 1098987168514752548) (lf 3959644179) (lf 3959644179)) (lf 876647) (lf 3490145) (lf 1044909887320743944)) (node (node (lf 63225878454323) (lf 111056580591672) (lf 63225878454323) (lf 63225878454323)) (lf 16846250187) (lf 3489988643) (lf 115455096979538))) (node (node (node (lf 7158066364012550996100) (lf 1044909887589253128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 128106595147913) (lf 14020102025498824900700) (lf 136347495235612)) (node (node (lf 1224996691971784712) (lf 801722104780570644) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 103367511432038939215151126) (lf 3506479) (lf 1117005965339246638)) (node (node (lf 1269911) (lf 882803388063301674) (lf 1269911) (lf 1269911)) (lf 1876069) (lf 3441009) (lf 134148203995148)) (node (node (lf 64324987297813) (lf 7748542345840383574084) (lf 64324987297813) (lf 64324987297813)) (lf 1657395039200706664) (lf 136350381572142) (lf 882780298318807048))) (node (node (node (lf 2617319431) (lf 91263223513100) (lf 2617319431) (lf 2617319431)) (lf 6241738765) (lf 8658034801) (lf 1008916274136809500)) (node (node (lf 1220629) (lf 9002920916466635718676) (lf 1220629) (lf 1220629)) (lf 12691900407449987498056) (lf 3293511) (lf 1117005965339246644)) (node (node (lf 10773348927599102173218) (lf 9002893911361545863218) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 7047274535) (lf 3187075) (lf 115455096930340)) (node (lf 516155) (lf 68727597867061) (lf 109955994845200) (lf 990866690986508296))) (node (node (node (lf 4899086345) (lf 107758045659148) (lf 4899086345) (lf 4899086345)) (lf 15101190345) (lf 3326217) (lf 136347495284776)) (node (node (lf 14429905047) (lf 945853783786012708) (lf 14429905047) (lf 14429905047)) (lf 8389369885) (lf 3424599) (lf 1117002667073142856)) (node (node (lf 57727112241189) (lf 1044932977064869938) (lf 57727112241189) (lf 57727112241189)) (lf 66527500509225) (lf 107214597963792) (lf 107758515585092)) (node (lf 15369543813) (lf 16712130743) (lf 7516569616) (lf 7305712368694143107080)))) (node (node (node (node (lf 1106053) (lf 8560172030501967134728) (lf 1106053) (lf 1106053)) (lf 57730333745223) (lf 16712106216) (lf 1008923970718318608)) (node (node (lf 9887580933094851559428) (lf 6567788569145960087572) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 16443400341) (lf 3195173) (lf 123153624596520)) (node (node (lf 51129237020685) (lf 134148203937828) (lf 51129237020685) (lf 51129237020685)) (lf 1892581) (lf 3195235) (lf 81370235961356)) (node (node (lf 133053122240674) (lf 120952453791800) (lf 133053122240674) (lf 133053122240674)) (lf 8389533805) (lf 10939662376) (lf 120952655151192))) (node (node (node (lf 2483101701) (lf 909808493555515404) (lf 2483101701) (lf 2483101701)) (lf 1044945627757707400) (lf 1007727) (lf 7516569628)) (node (node (lf 5570207763) (lf 909808493555810324) (lf 5570207763) (lf 5570207763)) (lf 135804116164759) (lf 3506487) (lf 123153624596526)) (node (node (lf 270365) (lf 882803388063350834) (lf 270365) (lf 270365)) (lf 7047258149) (lf 3539313) (lf 81370236256276)) (node (node (lf 135252212596902) (lf 107759388000324) (lf 135252212596902) (lf 135252212596902)) (lf 7852679219) (lf 100066497888310) (lf 666607514057605128))) (node (node (node (lf 79187223900077411688054791) (lf 1098976173398310924) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315431437) (lf 3187075) (lf 113258019799068)) (node (node (lf 10000416900) (lf 9003056024455457079316) (lf 10000416900) (lf 10000416900)) (lf 121510733439179) (lf 3391821) (lf 123152819290164)) (node (node (lf 1368103) (lf 8560181060790966075442) (lf 1368103) (lf 1368103)) (lf 16577798375) (lf 3441021) (lf 7248535588)) (node (lf 565315) (lf 13724936103172250566708) (lf 109955994943504) (lf 747672308692598792))) (node (node (node (lf 9195012228) (lf 945866977925742604) (lf 9195012228) (lf 9195012228)) (lf 1835208) (lf 3490065) (lf 123151745187880)) (node (node (lf 3825377289) (lf 97863783039012) (lf 3825377289) (lf 3825377289)) (lf 778331) (lf 3277145) (lf 1008923972597448790)) (node (node (lf 31338833158153) (lf 9003056040948131495986) (lf 31338833158153) (lf 31338833158153)) (lf 136904835915977) (lf 13087146000) (lf 1098986069003329604)) (node (lf 98531217821735768226848834) (lf 16577650871) (lf 3892740112) (lf 8117369107938839773192)))) (node (node (node (node (lf 1597573) (lf 891787500258377736) (lf 1597573) (lf 1597573)) (lf 48933166948361) (lf 8255135803) (lf 123153624596496)) (node (node (lf 3154239495) (lf 801722101290909716) (lf 3154239495) (lf 3154239495)) (lf 16443285653) (lf 3162407) (lf 109955995041838)) (node (node (lf 270351) (lf 801731999043043366) (lf 270351) (lf 270351)) (lf 1876131) (lf 3342691) (lf 107758515421196)) (node (node (lf 31339638579221) (lf 120953527566392) (lf 31339638579221) (lf 31339638579221)) (lf 7449731119) (lf 10939170862) (lf 134148203995224))) (node (node (node (lf 4630618117) (lf 97859890610188) (lf 4630618117) (lf 4630618117)) (lf 120410416439435) (lf 909375) (lf 113254932578332)) (node (node (lf 12013707411) (lf 1044916484390191124) (lf 12013707411) (lf 12013707411)) (lf 1108007568553951382) (lf 3547567) (lf 1008906378532012084)) (node (node (lf 794657) (lf 1044932977064607794) (lf 794657) (lf 794657)) (lf 7852564549) (lf 3342709) (lf 945837291984273428)) (node (node (lf 3825655849) (lf 909835983628353606) (lf 3825655849) (lf 3825655849)) (lf 16846332147) (lf 113262784806990) (lf 9002677715489687502856))) (node (node (node (lf 13355786375) (lf 5906038796) (lf 13355786375) (lf 13355786375)) (lf 1695823) (lf 3293443) (lf 123152819290140)) (node (node (lf 450583) (lf 1044926379994693668) (lf 450583) (lf 450583)) (lf 9224371956382669815962) (lf 3457359) (lf 8322416692)) (node (node (lf 88859811120682653817520134) (lf 8117477217419641045042) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16040911015) (lf 3383707) (lf 882803388063408178)) (node (lf 1614019) (lf 2023543) (lf 7516520464) (lf 9002758780282980319240))) (node (node (node (lf 13422895236) (lf 7248478220) (lf 13422895236) (lf 13422895236)) (lf 12470512453668972421186) (lf 3424537) (lf 100063074762792)) (node (node (lf 5973155849) (lf 127550328602660) (lf 5973155849) (lf 5973155849)) (lf 1827035) (lf 3473755) (lf 74773166325768)) (node (node (lf 10994736874783047434250) (lf 945863679390810168) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 128108541542600) (lf 107214597963804) (lf 1044943972181205062)) (node (lf 98531217821735768159698950) (lf 66528306077753) (lf 7516618768) (lf 891787497708126216)))) (node (node (node (node (lf 1597575) (lf 1044909887320686600) (lf 1597575) (lf 1597575)) (lf 128106595147973) (lf 114852675792889672658419804) (lf 113254932480028)) (node (node (lf 9346855575561) (lf 7748434233061047418900) (lf 9346855575561) (lf 9346855575561)) (lf 134155184144532) (lf 3244331) (lf 1008916274136809518)) (node (node (lf 188431) (lf 91266713321510) (lf 188431) (lf 188431)) (lf 1990891) (lf 3342697) (lf 6376062988)) (node (node (lf 64324987412501) (lf 7453376426261984362564) (lf 64324987412501) (lf 64324987412501)) (lf 70926084186217) (lf 113262784528430) (lf 1099005860212703327))) (node (node (node (lf 10000343173) (lf 5905874956) (lf 10000343173) (lf 10000343173)) (lf 1053962173196812426) (lf 137455464202462) (lf 136347495333916)) (node (node (lf 12013756563) (lf 882786898073387028) (lf 12013756563) (lf 12013756563)) (lf 8120901719) (lf 3342661) (lf 1008916274136809524)) (node (node (lf 352291) (lf 7748515314347014651954) (lf 352291) (lf 352291)) (lf 15638241477) (lf 3424633) (lf 81371108990996)) (node (node (lf 66524279119913) (lf 127550597431384) (lf 66524279119913) (lf 66524279119913)) (lf 16846315731) (lf 119859854573658) (lf 74770549080072))) (node (node (node (lf 13355901063) (lf 134148203675660) (lf 13355901063) (lf 13355901063)) (lf 13893197967) (lf 3457287) (lf 109955994992680)) (node (node (lf 12282159251) (lf 97860293378084) (lf 12282159251) (lf 12282159251)) (lf 68725718605853) (lf 3195219) (lf 8265123239698251857992)) (node (node (lf 1035927981061849222) (lf 8117513246216660074546) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1908841) (lf 13086457872) (lf 5906096184)) (node (lf 1613893) (lf 7986667575) (lf 109955994992656) (lf 74774038790152))) (node (node (node (lf 2885902347) (lf 747678904554389524) (lf 2885902347) (lf 2885902347)) (lf 14698602707) (lf 3473693) (lf 109958679560232)) (node (node (lf 1269787) (lf 107758045659172) (lf 1269787) (lf 1269787)) (lf 12987084341976450662432) (lf 3375457) (lf 945830694914506760)) (node (node (lf 11142328850567594852366) (lf 107759387836472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8255283307) (lf 123151745048604) (lf 111057050468426)) (node (lf 7896134315035445444742) (lf 113643749955258445950812216) (lf 963880277192015888) (lf 990866690986672136))))) (node (node (node (node (node (lf 155655) (lf 7453367386077380771848) (lf 155655) (lf 155655)) (lf 48933166964805) (lf 136905708437736) (lf 1008919572671741968)) (node (node (lf 1946263563) (lf 1044916484390027284) (lf 1946263563) (lf 1946263563)) (lf 14832787605) (lf 3490079) (lf 119854284357672)) (node (node (lf 14698111123) (lf 111056580591652) (lf 14698111123) (lf 14698111123)) (lf 942183) (lf 3514795) (lf 74774039224328)) (node (node (lf 63225878470707) (lf 111057922768952) (lf 63225878470707) (lf 63225878470707)) (lf 137454927306954) (lf 4496719912) (lf 990907373118521426))) (node (node (node (lf 1089541) (lf 1098953083654602760) (lf 1089541) (lf 1089541)) (lf 15638012101) (lf 1056887) (lf 8321826844)) (node (node (lf 1224996691971768328) (lf 9002812830075578630164) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 103367511432038939215052822) (lf 3326259) (lf 113258019799086)) (node (node (lf 1269903) (lf 107756703383594) (lf 1269903) (lf 1269903)) (lf 7315726437) (lf 3457393) (lf 81370236092436)) (node (node (lf 1499191) (lf 909834882774548548) (lf 1499191) (lf 1499191)) (lf 1990771) (lf 10939760686) (lf 909801896485683208))) (node (node (node (lf 4764803079) (lf 1044926379994693644) (lf 4764803079) (lf 4764803079)) (lf 7315480589) (lf 8658034785) (lf 109958679560220)) (node (node (lf 1946329107) (lf 9002956945263654748180) (lf 1946329107) (lf 1946329107)) (lf 1794139) (lf 3342663) (lf 117656066375732)) (node (node (lf 10773348921001831055364) (lf 7748524321546269409330) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 7449927751) (lf 3219847) (lf 6376063012)) (node (lf 516151) (lf 13724936103172250681444) (lf 123151744991248) (lf 1044909887320260616))) (node (node (node (lf 40134926016521) (lf 1044942872669356044) (lf 40134926016521) (lf 40134926016521)) (lf 15034073288) (lf 3326221) (lf 8321876008)) (node (node (lf 963870385950048390) (lf 97862440861732) (lf 963870385950048390) (lf 963870385950048390)) (lf 15101305051) (lf 3490135) (lf 981902374027870294)) (node (node (lf 31338833174537) (lf 1098976173398622258) (lf 31338833174537) (lf 31338833174537)) (lf 108807751488355205487820872) (lf 113262784528400) (lf 990899676537126980)) (node (lf 1026930679425286276) (lf 16577880279) (lf 136347495284752) (lf 7453286321284087955464)))) (node (node (node (node (lf 1138821) (lf 882780301003620360) (lf 1138821) (lf 1138821)) (lf 48933166964745) (lf 8389615707) (lf 1008926169741606928)) (node (node (lf 3154255887) (lf 747678905762365460) (lf 3154255887) (lf 3154255887)) (lf 16443482309) (lf 3260709) (lf 136347495825448)) (node (node (lf 85837127537679366701088780) (lf 127550597431332) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1925349) (lf 3228003) (lf 6375637004)) (node (node (lf 133052920774802) (lf 127550328864824) (lf 133052920774802) (lf 133052920774802)) (lf 7584211023) (lf 13087146024) (lf 127550328922200))) (node (node (node (lf 4630585349) (lf 81371108376588) (lf 4630585349) (lf 4630585349)) (lf 6107553867) (lf 1007679) (lf 136347495284764)) (node (node (lf 5570224147) (lf 945837291111645204) (lf 5570224147) (lf 5570224147)) (lf 135804116066455) (lf 3359035) (lf 136347495825454)) (node (node (lf 2214830097) (lf 891810587452309554) (lf 2214830097) (lf 2214830097)) (lf 7852630117) (lf 3178869) (lf 882786897200971796)) (node (node (lf 135252212596886) (lf 1098986069003272260) (lf 135252212596886) (lf 135252212596886)) (lf 8255332435) (lf 107214598537270) (lf 6567707497755597504520))) (node (node (node (lf 9597689991) (lf 107756703383564) (lf 9597689991) (lf 9597689991)) (lf 7315628045) (lf 3219847) (lf 1008923970718318620)) (node (node (lf 1237015) (lf 1098959680724369428) (lf 1237015) (lf 1237015)) (lf 138003542139083) (lf 3359055) (lf 1117015860944044084)) (node (node (lf 30239724216359) (lf 9002902918560800620594) (lf 30239724216359) (lf 30239724216359)) (lf 15638257863) (lf 3506557) (lf 134148203995172)) (node (lf 581699) (lf 16712114419) (lf 113254932480016) (lf 7231871349203642138632))) (node (node (node (lf 109960357789828) (lf 111056580591628) (lf 109960357789828) (lf 109960357789828)) (lf 1728595) (lf 3522833) (lf 7516618792)) (node (node (lf 5972860937) (lf 1098976173398310948) (lf 5972860937) (lf 5972860937)) (lf 778327) (lf 3293529) (lf 9150593986731289870426)) (node (node (lf 57728185999397) (lf 1098976173398786098) (lf 57728185999397) (lf 57728185999397)) (lf 136904835899593) (lf 10939072540) (lf 945864779774967878)) (node (lf 98530627489893313900199942) (lf 2039929) (lf 109955995041808) (lf 8560090965708674318344)))) (node (node (node (node (lf 1138823) (lf 909801897425715208) (lf 1138823) (lf 1138823)) (lf 57729259970569) (lf 16846250203) (lf 3087335452)) (node (node (lf 5301723143) (lf 7231925398996240449556) (lf 5301723143) (lf 5301723143)) (lf 134155184259268) (lf 3309863) (lf 113254932578350)) (node (node (lf 778273) (lf 882796790993584166) (lf 778273) (lf 778273)) (lf 1925351) (lf 3178857) (lf 108858027065356)) (node (node (lf 64325255864371) (lf 127550597431352) (lf 64325255864371) (lf 64325255864371)) (lf 16040943823) (lf 100066497314862) (lf 1044956066809110620))) (node (node (node (lf 2483200005) (lf 3758391308) (lf 2483200005) (lf 2483200005)) (lf 1053962173398212802) (lf 115457138689183988937637950) (lf 119852807651356)) (node (node (lf 14161191059) (lf 81371108671508) (lf 14161191059) (lf 14161191059)) (lf 1108007568553853078) (lf 3178821) (lf 123151745237044)) (node (node (lf 6509830161) (lf 97863783088178) (lf 6509830161) (lf 6509830161)) (lf 7852564517) (lf 3252619) (lf 81370236518420)) (node (node (lf 66524279136297) (lf 1044943972181147718) (lf 66524279136297) (lf 66524279136297)) (lf 16443662515) (lf 113262784905294) (lf 747672307484622856))) (node (node (node (lf 11208351879) (lf 120952453529612) (lf 11208351879) (lf 11208351879)) (lf 12322920488879339945998) (lf 3318163) (lf 123153624596508)) (node (node (lf 712727) (lf 91266713174052) (lf 712727) (lf 712727)) (lf 1810525) (lf 3490127) (lf 136347764326452)) (node (node (lf 100066766635142) (lf 8560199075189475590194) (lf 100066766635142) (lf 100066766635142)) (lf 16577781959) (lf 3408255) (lf 882803389875388466)) (node (lf 1630403) (lf 8121147479) (lf 136347495235600) (lf 801715503818424328))) (node (node (node (lf 1812045835) (lf 134148203937804) (lf 1812045835) (lf 1812045835)) (lf 12470404365078690807826) (lf 3490073) (lf 109955995090984)) (node (node (lf 10330573028833030750228) (lf 7248216100) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 1827031) (lf 3490139) (lf 882780300131205128)) (node (node (lf 10994736881380117200906) (lf 107758045659192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 136355080093896) (lf 113262784528412) (lf 108858899685446)) (node (lf 118211393167559) (lf 66528305946681) (lf 8321925136) (lf 909801896486043656)))) (node (node (node (node (lf 1204363) (lf 74774039166984) (lf 1204363) (lf 1204363)) (lf 110514274869385) (lf 14020102025499227619436) (lf 119852807553052)) (node (node (lf 18143082815497) (lf 801722103438393364) (lf 18143082815497) (lf 18143082815497)) (lf 1761367) (lf 3309867) (lf 109958679560238)) (node (node (lf 778263) (lf 1098969576328593446) (lf 778263) (lf 778263)) (lf 1990851) (lf 3285391) (lf 120952655151116)) (node (node (lf 31339638464533) (lf 891820484265033796) (lf 31339638464533) (lf 31339638464533)) (lf 13577380161132323242088) (lf 117660831105070) (lf 134148204101727))) (node (node (node (lf 13221568645) (lf 127550328438796) (lf 13221568645) (lf 13221568645)) (lf 7315480645) (lf 8658067577) (lf 8321925148)) (node (node (lf 14161240211) (lf 9002893894868871446548) (lf 14161240211) (lf 14161240211)) (lf 6510288969) (lf 3162439) (lf 1117002666804314164)) (node (node (lf 417827) (lf 882803389405626418) (lf 417827) (lf 417827)) (lf 16443547845) (lf 3449251) (lf 107758515421220)) (node (node (lf 8120639541) (lf 134148204101720) (lf 8120639541) (lf 8120639541)) (lf 16846315699) (lf 119859854671962) (lf 891787497707962376))) (node (node (node (lf 13356032135) (lf 891820483057057804) (lf 13356032135) (lf 13356032135)) (lf 16040714439) (lf 3178761) (lf 113254932529192)) (node (node (lf 14429642899) (lf 882803388063301668) (lf 14429642899) (lf 14429642899)) (lf 8389402717) (lf 3277139) (lf 981894677446475848)) (node (node (lf 1035927981061849222) (lf 8560235103986494619698) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66528037642313) (lf 10939072528) (lf 891820484734795844)) (node (lf 11953940559313576148996) (lf 16712130803) (lf 113254932529168) (lf 1098953083654062088))) (node (node (node (lf 13624270987) (lf 801722100888141844) (lf 13624270987) (lf 13624270987)) (lf 14698569875) (lf 3490077) (lf 1117002666804314152)) (node (node (lf 1946378259) (lf 1044942872669356068) (lf 1946378259) (lf 1946378259)) (lf 15101313244) (lf 3408225) (lf 74772696784904)) (node (node (lf 11142328850567594819598) (lf 1098986069003108408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7315742795) (lf 13087146012) (lf 990902975072010314)) (node (lf 8486430125394151096454) (lf 113643491687329514818043960) (lf 981894675969933328) (lf 1044909887320424456))))) (node (node (node (node (node (lf 286739) (lf 882780299661443080) (lf 286739) (lf 286739)) (lf 57729259987013) (lf 16712122612) (lf 113257214492688)) (node (node (lf 15944059559941) (lf 81371108507668) (lf 15944059559941) (lf 15944059559941)) (lf 16443400389) (lf 3522847) (lf 119855089664040)) (node (node (lf 15944730714125) (lf 111057922768932) (lf 15944730714125) (lf 15944730714125)) (lf 942115) (lf 3539297) (lf 1098953083654234120)) (node (node (lf 92487031301390908245950482) (lf 115454627168312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68727060930667) (lf 109955995164712) (lf 1044950569250971730))) (node (node (node (lf 872488965) (lf 81367618715660) (lf 872488965) (lf 872488965)) (lf 13490495625) (lf 1056863) (lf 3490037788)) (node (node (lf 1204243) (lf 882786895388934164) (lf 1204243) (lf 1204243)) (lf 135804116164807) (lf 3359031) (lf 123152819290158)) (node (node (lf 1237135) (lf 5906038826) (lf 1237135) (lf 1237135)) (lf 7852597349) (lf 3482023) (lf 801722101760671764)) (node (node (lf 93696104730989123407855638) (lf 945863681135755332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8255348851) (lf 100066497790006) (lf 990866690986311688))) (node (node (node (lf 4764852231) (lf 3758440460) (lf 4764852231) (lf 4764852231)) (lf 7315628101) (lf 8657969249) (lf 1008919572671741980)) (node (node (lf 3557007381) (lf 1098959680724205588) (lf 3557007381) (lf 3557007381)) (lf 104575551798932480008470554) (lf 3162443) (lf 119854284357684)) (node (node (lf 88255274414891845003001860) (lf 891810588660383794) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6912794663) (lf 3391869) (lf 120952655151140)) (node (lf 516143) (lf 13724918087124272316468) (lf 3087335440) (lf 74774038741000))) (node (node (node (lf 4899282953) (lf 909835981346619404) (lf 4899282953) (lf 4899282953)) (lf 1687752) (lf 3375377) (lf 3892740136)) (node (node (lf 3825393685) (lf 990889780730806308) (lf 3825393685) (lf 3825393685)) (lf 15034196186) (lf 3178841) (lf 981902374833176662)) (node (node (lf 57728185999399) (lf 8560280139982768406578) (lf 57728185999399) (lf 57728185999399)) (lf 108807456308923179341512744) (lf 117660831105040) (lf 1044942872669577284)) (node (lf 1630279) (lf 16577781975) (lf 8321875984) (lf 7748434226463977652232)))) (node (node (node (node (lf 1204357) (lf 891787498916200456) (lf 1204357) (lf 1204357)) (lf 57729259986953) (lf 8389615675) (lf 119854284357648)) (node (node (lf 5301739535) (lf 8560036929110215540756) (lf 5301739535) (lf 5301739535)) (lf 14832672917) (lf 3309861) (lf 8322416680)) (node (node (lf 10478164982626875818004) (lf 134148204101668) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1990885) (lf 3260771) (lf 91265840758796)) (node (node (lf 1089971177395601554) (lf 7248478264) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7584210991) (lf 10939760680) (lf 7248478271))) (node (node (node (lf 1409392645) (lf 1098959680723648524) (lf 1409392645) (lf 1409392645)) (lf 99740291233317385788735498) (lf 974959) (lf 8321875996)) (node (node (lf 5570256915) (lf 81369766494228) (lf 5570256915) (lf 5570256915)) (lf 1108007568553951430) (lf 3506491) (lf 8322416686)) (node (node (lf 6509830173) (lf 909824986230226994) (lf 6509830173) (lf 6509830173)) (lf 7315693637) (lf 3277173) (lf 891794096455729172)) (node (node (lf 135252212498582) (lf 8560280149878373056580) (lf 135252212498582) (lf 135252212498582)) (lf 7718199347) (lf 1008916278633300040) (lf 666607515399782408))) (node (node (node (lf 10134560903) (lf 108856349229068) (lf 10134560903) (lf 10134560903)) (lf 1495245658788495372) (lf 3260675) (lf 1008926169741606940)) (node (node (lf 188435) (lf 91263223513124) (lf 188435) (lf 188435)) (lf 121510733373595) (lf 3408207) (lf 123153624596532)) (node (node (lf 56628003266567) (lf 7748542335944778924082) (lf 56628003266567) (lf 56628003266567)) (lf 15638257831) (lf 3539325) (lf 945847187588923430)) (node (lf 614467) (lf 16712114405) (lf 119852807553040) (lf 8560036922513145774088))) (node (node (node (lf 109960357789828) (lf 115455969345548) (lf 109960357789828) (lf 109960357789828)) (lf 50033618214931) (lf 3277077) (lf 136347495333928)) (node (node (lf 5973155861) (lf 107756703383588) (lf 5973155861) (lf 5973155861)) (lf 778319) (lf 3359067) (lf 74773166129160)) (node (node (lf 57727112224777) (lf 891820483057057848) (lf 57727112224777) (lf 57727112224777)) (lf 1117020816129425608) (lf 10939121692) (lf 108858027212870)) (node (lf 98531217785703672605851654) (lf 66528440393833) (lf 117653515960336) (lf 9002812823478508863496)))) (node (node (node (node (lf 1204359) (lf 909801898767892488) (lf 1204359) (lf 1204359)) (lf 57730333745161) (lf 138004951548122) (lf 3489988636)) (node (node (lf 5301985295) (lf 7305712375291212873748) (lf 5301985295) (lf 5301985295)) (lf 120960373522580) (lf 3326247) (lf 123151745187886)) (node (node (lf 221207) (lf 91265371144230) (lf 221207) (lf 221207)) (lf 1990887) (lf 3211625) (lf 111057050353676)) (node (node (lf 29140480991253) (lf 1099005860212703288) (lf 29140480991253) (lf 29140480991253)) (lf 131407344877774) (lf 107214597963822) (lf 120953527591004))) (node (node (node (lf 4630683653) (lf 107756703219724) (lf 4630683653) (lf 4630683653)) (lf 981897982089117834) (lf 2056439) (lf 123151745187868)) (node (node (lf 12013723795) (lf 1098959680723943444) (lf 12013723795) (lf 12013723795)) (lf 9076798001593970114710) (lf 3260741) (lf 7516667956)) (node (node (lf 303139) (lf 7305793456577180106802) (lf 303139) (lf 303139)) (lf 6778560549) (lf 3375481) (lf 990873288258060308)) (node (node (lf 8120639543) (lf 945866979670638666) (lf 8120639543) (lf 8120639543)) (lf 16577880275) (lf 117660831318102) (lf 74769609555976))) (node (node (node (lf 13355835527) (lf 127550328602636) (lf 13355835527) (lf 13355835527)) (lf 13893198023) (lf 3326211) (lf 3490037800)) (node (node (lf 5838659591) (lf 1098969576328445988) (lf 5838659591) (lf 5838659591)) (lf 8389369947) (lf 3539279) (lf 8265123229802647207990)) (node (node (lf 126456052375714) (lf 9002920932959310135346) (lf 126456052375714) (lf 126456052375714)) (lf 16577781927) (lf 3473791) (lf 1004410480989077554)) (node (lf 1663171) (lf 8121147447) (lf 8321826832) (lf 891787497708011528))) (node (node (node (lf 2885787659) (lf 1044956066809085964) (lf 2885787659) (lf 2885787659)) (lf 12470512451469747699730) (lf 3375389) (lf 7516667944)) (node (node (lf 10330573028833030750216) (lf 134148203675684) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 1827023) (lf 3539291) (lf 891787499385962504)) (node (node (lf 25841409253391) (lf 990899676335603768) (lf 25841409253391) (lf 25841409253391)) (lf 136355080077512) (lf 117660831105052) (lf 1098987168514957382)) (node (lf 127008023109831) (lf 66527500640313) (lf 900819985864507408) (lf 945830694041878536)))) (node (node (node (node (lf 1335443) (lf 1098953083654438920) (lf 1335443) (lf 1335443)) (lf 15638012103) (lf 14020102025499227619420) (lf 123151745089564)) (node (node (lf 1224988445433233416) (lf 8117369114535909539860) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 48934106587207) (lf 3326251) (lf 1117002666804314158)) (node (node (lf 516111) (lf 8560172046994641551398) (lf 516111) (lf 516111)) (lf 1990819) (lf 3375473) (lf 127550328922124)) (node (node (lf 64325255864357) (lf 8560181070686570725444) (lf 64325255864357) (lf 64325255864357)) (lf 1657395039200723052) (lf 119859854393390) (lf 747672307484426248))) (node (node (node (lf 13221666949) (lf 7248052236) (lf 13221666949) (lf 13221666949)) (lf 5033730061) (lf 8658067569) (lf 963880277192015900)) (node (node (lf 14161436819) (lf 9002902902068126203924) (lf 14161436819) (lf 14161436819)) (lf 8120967257) (lf 3211591) (lf 109959484866612)) (node (node (lf 1368227) (lf 8117450195821876772914) (lf 1368227) (lf 1368227)) (lf 134155989721284) (lf 3473785) (lf 108858027065380)) (node (node (lf 8120639529) (lf 1044956067077619804) (lf 8120639529) (lf 8120639529)) (lf 16309182643) (lf 1117015863829921888) (lf 909801896485879816))) (node (node (node (lf 1122313) (lf 909834881834975244) (lf 1122313) (lf 1122313)) (lf 16040714383) (lf 3211529) (lf 123151745138728)) (node (node (lf 12282159239) (lf 891810587452260388) (lf 12282159239) (lf 12282159239)) (lf 6510321693) (lf 3293523) (lf 1008916275210747976)) (node (node (lf 31338833174565) (lf 9002956961756329164850) (lf 31338833174565) (lf 31338833174565)) (lf 66528037642281) (lf 13086605328) (lf 909834883244310596)) (node (lf 15369576645) (lf 16712130791) (lf 119852807602192) (lf 801715504221143048))) (node (node (node (lf 13624369291) (lf 81367618846740) (lf 13624369291) (lf 13624369291)) (lf 8929206034056095482002) (lf 3522845) (lf 109959484866600)) (node (node (lf 3959660571) (lf 107759387836452) (lf 3959660571) (lf 3959660571)) (lf 843877) (lf 3440993) (lf 74773166751752)) (node (node (lf 1466419) (lf 108857557303352) (lf 1466419) (lf 1466419)) (lf 7315742763) (lf 13087244316) (lf 111057922941002)) (node (lf 8486466154191170060422) (lf 113643749955258445145505848) (lf 109958679560208) (lf 74774038904840))))))
set_option maxRecDepth 524288 in
private def p14470 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c62a484f08997152426544578aa6115a277c55309dd13362a984cc895b154c25644a78aa6129a286c51d0a5d13ae28e84ea89d3151427444838a86120a224c543089113662a184d8886b155c21a450b8aaa10d2284c55908690c262878308890f143418444858a160c22241c509061112062888308824312140904479890e048222dc4830241115e24081208097116c025400988ae0022229c4530011113e227800888931124004441f825e0ba417c84fd0a9211e407f810f0a8e103c20f84fb0aa612b40cd81c183860702151c2ed05450a9617682a484f3074413c415b827e056a4f7c13513dd279e1df89e688bf0cc44f84455839a115217ec1d308bd098617b826083cb074c0f2423783ae08da11ac1d70469055e09f815682bb04fc0ae41898282062213fc1d904fd055609f815483ff07540ff42b785ea0ada15ac2f505690ace17a82b2831f05040c7418b8282062a0c6c141031908060ea820083fb07540fe41f983aa07e20fdc1d503f508e60eb82388477075c11d42af85ea0aba158c2f505610bce17882fc85a70bcc16942d185e60b42503c1d5140d276e17a89da941f00ec4ff80ca88e713fc29e8472941b00dc0ee4a0b86720dc4504c31707a1139628284e4895314f42544a0780ba0d6410041dd8396077223fc4b308fd0bee17482fa8a7714f429d4a0580a200ec0354a0383b2074c14c4a0185ea26140ad83e70569180603086008a270dfc03b830902e6144c24fc4b1093d006e009801b00d527fe00b806a82b701440ad49fd86ae0d4c21d4187827a061a230c4f908c127ee09f834f02ad27d6046817c936b10f41e1841e933b04ec03b8174842b08544d4820f1339085610a820913691b2636886c913ea1b524fcc437081111c627c847089bb0cd409b84dd09b214742a1848d0a5a051c0df83c693ef091c12487a8882f0c5418b8416930b0d644c249f5887e10341c582d708420e7c4f9c5470a9214824f7c2e9088e0be24f5c33106fe04ec03b89f102e6126424449e993d205ac0b288d093d324540b088ee93cf02fc13f41a7838a069a250c5530941278e27e89e18a9211e2249c3d70925056609f8158930b04fc4c249d982320282281c101059112f61c783a0897314142814493838a05341c7817d023606a222fc03f03c911561a3804903e111460b0844b93860cfe034848b0a8a117a182c22900d9050e0a1898d06760516182898e8287050c3fc833f028a277c4c1433f805623c20a2c14506220c3419f81cd12fe095c11c433f828a050c3fc832306220c34478816f0472270c244844b097a27a412b820f12fd05160a2898e860f05bc4e14145828a0c164f58974828b050c3fc8853004e249c09d801513ce26441918311061623c44c7816f06fe270c244844b0a1209344c58281130e07441d48309068225fc10c89e08287279c4c8831306220c3c1858143002a00740a28305060e0ea41d5898712620cfc4ba88f110a600c44f184890896124c4fa8917031e058c0d28153009225fc10e81ff05520a9c0d7437d93a212d219fc1db13ce0d6c19f4145931e23c44ef8983028a27d448b41458286214c018892706fe0d6c4f3833f026e0054191831106160d0c0b189c30912112c2848309039a25fc10e89e08287279c4c8832306260c44186814511e204dc25c845512ea00f44c78023028622bc01a89f313ea245c1a189ef0912123422584510a1227640e7837d061127d60a28313061605624ecc9d9130527ce1d483ab130e02fc49849ed88320f224ecc9d90475050e4f38991028a23c425c8313062211544ba803d004602cc49883ab0646263c4f989ed026e050a4f9c8f1028a0c4c185816302b2245a4f8c137006205224f6c48d08a214bc1e48419051e262a25cc3130622068c0cc88af126200ec059802288ab27b42478455097223c401c81cb028a0c8c188830b03ba080c103897f03fa095c429823f130527b64788039026e0c8c0a44145828a23c40188852828b27b44788051122e04e4191814493df04e419188f1028b058c0a249ed91e2005c020805312fe263c244844b0a12124c028891702720d040e689e713220c8c189830f02c6054c0d2892706fe0c241d5818f1261279e4c789e711e20cf44ba803906460c4c18589c302c605bc48b87f900a205624f5c24b10a527a6129825712fe0d0402281ee93cf123c22a84b9067a25d44f3823d1305279e478833d12ea00e40e58339131a0c8c188830b03ba080c103821512fe1fe412b805303f9276626e852f13b20f2420c898a93cb114429783c893c704dc189830f13ba22bc059818c93c3095c0fe49df90a609144c740c9815603224eec335034605224edc3eb01c60aca4ecc2c50596261c4ebc1d1075202ac13c446f8192123428e846e93ab03dc1ff853788ea14142a04073838a034c1eb81a907fe129c2a9853680e301cc005807093a7074c10c825703ca0c3411c44978a2a0da222cc459092d130e27c84c28aa310d41d085510aa6147a263c543098d274622584bc8933150c24c49cf88a2137228bc34103dd11362268516897f113425f49cd8676074c11281e48a6b150c249449b8a6a126a4e5c0a513931404234c52708d1271e06e80e10045271606f80db0045261602e815a92e327144c2824b12e12716122823f12f5203e10382150422203a4e1c1370289) (q (ReplayFast.packedGroup 6 0x143413c83c7058a061c11d82451029009601280d703820cd404981a3026e0ea401e81d1006a1224247848d09b211c4286827904ee03241e483c705d603540848107021610f4206818707aa10842a5854d09c612c415282c900f2114c02386fd0241061e26f82bb04ed053e02481508127070419a83a9007a00fc01287af033e0524246850d01260f1a06bc03f007a02ac0e080d7033e1eba06bc3a9066a009401f803d01560524246850d078e1ebc049c3f50f61012e0e0831b001e063401e803f030e012c05880ab0f59012e19a800b001e009401f803d03c20ebc1d48149091a14341e383c9087a04dc1bc81d10912120c26c831504f209dc175829d081a07fc1d6804b0fae0a7c3ec404b87b204dc03b89eb0892071c1c880d70126053c0f4804b08690eb63ed881300ee07a422441878016003c012803f007a07841d7831506f20ea40e887ab0f8e1edc3dc80ab065a04ec03b841302e61f041d6827709c2273c25280090612061c0a781a502ba1ed21d6c29d053e0eb2209c31506f2074424e849b09be114c2438277053a07a41d643af875e104c0cc819b0f55104e3d681a30f710eb60ff87bc838300f401f87b30f9220940e08489147a117a0e0c03d007e1ecc05587c9075a2064007800d09b207040cb87ef075e08ec1628279074a06321d7c31b0319070626c8499007a009401f87b301561f2441283ad026e1c1c38481d108de0424083810b103e03a43ee8077133a27ac2248093024211e425784f70382104c13c43ad807a091441241c1875a0ebc0e04a4f869a07f2237c46f08bd2936514827294970fc41614a49878a291e1c58364948b272c4e1407583a202bc03a844894870d04107804503dd28061a18a0094830d041078368947f065c0c687ee947b06744004a39947207aa51dc22f147328a413a42b787d60ada51bc30d0616095c0fe8015047128d619b8039029128ce05883af04f114761c5851c8a6f003c00b806c86cf0d041b344a993a212d40ee4085810a112222dc4a908b503d606a80bd0a6e03d21c4c389090528c6129822e8a8f00b4125823d0682083c0228489091e122c4e88461089a08bc03483670262023c1cc8546945f0dfc2414a2d862a08e2515c29f01560ea413b4a29939e1302513c4df091d289619d822505f9288e1a081ea877f00f411381e4817f02fc1df818e944300f40f24a1f876a062a4cec37f1339287610981dc94370fc41d14a19841e0d0402281f0937300e44dc4a17875e02c413b4a158a1a1232299c03d13990ef61e38533092205221dcc3bd0771277604b89dc9427273c18449e181fe103c0e049c9826a0bea088c2e3022126e619b81dc93570e341cf41a9836e034c1eb81a890e721cc4ca83f5138121ce1f883f713310ade07182b6817b0f541fd40b9817a02e409446d1937221cc11f89aa8d9309ec157466f888a04cc15f86c886ef04b421f808913c10dd61ba830b06ed11f6096846b08fa19ba255c089025a1b441edc9c90141036606c83db024212ac0d34a11826a0ba4051846708d2115c28080e905f52806021815288eb04bc36840f781ee11d425544ad895a043a15ac0e3056914be220852e93eb005c065454f88f2135a256c47d095d044607f840f0a9e044220fc2e1083d070e0e184ad08ae0704066817f035927c60ba804308a612722a3c54704a927b609880610145278e04780a08d7b1af40ee49e187161b52209c413096511ce27884ce86c30d84032854481f30bec23980f887cb0f9421d49dd872609521dcc3b9087527661c9817a9397113424546d5811a0e3c28e45478a8e0282368c2e108820be2366c5010a2211a427d84a1011a0e3c25e84f502d2028a364c2fb08e603da35ec491097513f607f82e1025e13f44f08089022115661c685588a9f108423fc47f0a9d11ee088847b01411ae602881588a5f14bc17c466f93b2044231dc34f02b114861c682548a0b103416443a38cde1b4428286bd06c21b5421f838b07461484287863b0da21b541c5843f05c6108420786b88a0b1b4428286cd0daa111c1c582dd0d9204cc17c46c989fa140428785110d871084215839e8ab3023c12a45578222278c17c4555809e01b22a9c2f90a9312e42944547899a119a2a2c0a308da0e822a1c111014a11ee234847a8a7b273c25b452f8842143c27e452b93de149e4e480a2809f013402781288a4b272c4f7451d81420e7c236c46d0a55145e20684b28a27023c051450585e60b9413186c30da20e3436444dd8276144a249c19f09b906d60da849288a300ac2284503827e2802039c1b700e513e619689ec89eb071c4fa44b385d6140a117c1cd0a2d00d601a89dc82f7071c0bd4175827605d20b9c13b02e5073e0e7822e85f30ba417c41eb839a07aa0f8c1cd03e106a60e281a882a704e40a94151827205420bec1c702f9051e09b8146829304dc0a4427783a209da0f6c1cd03d907be0e681ee83e707340f9427383a209ca13ac1d104e90b1e17582c685930bac164425585de095223cc4b308f111b6259846c82431414090447d8a0a11f226ac50509a912c628284f488d7141423544758a0a11d2004c4b100111246258849088cb12c423244638962118a252c4b10949114e27c845289db13e427644df89f2137a025c52700951446293852489a7149c26944e38a7a138a287c5490a8d) (ReplayFast.packedGroup 6 0xcf4191830b005e09141268a15014e25444a788e112aa03064ab83a907e2068c1dd40a7802e029c061823b04720b14060825301ba07fc47683bd12be25944b5894d04160d0414f8a3891db23a447288df11c623b41058341053e0f2e1e584da877b068c01a8489091a122c26c850d089a0ef44ae8959128a0fc41058341034d2856140827d0476254a2a7c9570a9e25a236ac8e70a9e238228ec2191291116e122845b0432251c4728951047205f41298a4288b708944b143cb897e07aa0d3ca470795034e069845b034d108e09680890da90f961e18422867f05bc19f42f585ea0f92089c43f0a39029614d854f0531027e04f81130149284e0e280d308f128361f1840893b70c5418d818d01bd0cde19b832b12f126164ed89848447095c1114a0184ae08e24ebc13b00ee11220a3c335028e240a476c87d11da275c47143bd875209e2082c937127608341de40c1820a03024e5c32b02de0c1c4e58a4088630f8415743cd879e0f34190436386c610c2092c12505a5052651381488863019c0df843093cf28a40f649d58666279a218c431022a047421389d493930e2c3b4421d93922792037c053043a01ba276c48f09da1d8c17682e9149527ae14287188a7b14f40ee49e783ba14f44f2c3a905d60bb413949e192e21384248803493b3273c4b849c989b2139a4deca2912e126d627584c093530bbc1768a2292e30bac17680ab04e924764e88a1882eb01140f6407b893201ec0ba8103089120de12b821900b9204e244830682fb13142488306812f025c0be435987c610ea02ec05d06b117b603185c88a7301842f6435986b207f21dcc3b903150ef614f853887770cd41de43b780c218621d9c3bb076e10ea1d8c3b3076210ea1fec3df07ba0c821c9c44713910d861c7808d06c10d561aa843a86bb0d741fe8443106d05f61c989dd102605f2287c50f083924661c1823491a710dc203410982122774409c4d509451f4601e83d88f9708b41c6843f07160b5c206839d0a5212c426a82c90dfb046412a40a9815602a449d4549805228720d3c1b7034d0fae01686fc81c70fac071441386b2204a17dc2ef0825032606482fa84bb09742a442a9855209fa2a9c0510f950d4e1a98156873f111c2a9839e8f8f1f4447a88d30f8d1f4648c88d302be1f4248cc7ff02c2246a469c16b02ca2352467c16b02c224723e7c16511ad1af651a833700721af23e2c8cf07921f143da81670f750f261e4816d02be1f3a1e4c3c90ff9233e467817102ca05ac46948cf920e233c0b488f2920f05bc0b089188f970d4c0ac43c982c61f2a1d5c3ab0791240e1d483c89177220c07588f08193111c064483786ba0e82210c40f01fe20dc210488185ba0be212cc38104b208d22abc13501120b7c2ab41538092054a2dfc2e505e516c6095852f818e14ba2d7c049110114be0c082b2880300c42004523857e0b042d742bd8b620af42df447f847e22ea225c38b0a5d0b6e015844a821f103416d8101021d0ff629183fc86930d241b94397862e0c6c1cb410f821e11fc4da40df835a06ac06f81588a23110c1e1838b0a220fe247fc13f028206aa256c34906e10ace4f080ff0959038615982af01c207f2212c1d903aa0aba200c33113850ff6200842507f920de23f810e901f007400b80988fb304cc09885d088c7011450c846300d114e63ec814e834f034c0d3450f8a1e14e217dc44705f514c62988836842b0854407485192e22164426823d10a10e9e1d3848291030d1c0f9433f80560c1c1078045067d038e07181ae829f0d1c0a74073858201ca438c0bb031920fe4dd8871049626a220fc441083d20de48188810336237a40fc8ff107e08fc4834819818e1862409c05d02b1203e40d880f100d1f76006801500dd1f6e2228133057e0bea3ecc4950986115229fc0b3031d1446288853e8faf0fcc4de47c3817209fa111c22300a6293a3dfc22900e1148e29d85228a2314441ce47bd8f7a23e412288368f7b092c11e88388f6f014c0fe446f806211ba07ac2bb01e9036617680d881f304cc07c4547865e151a1edc13507b51ec601889c289c70ca4271470782d2280201ac137006905ce03b837f02e51bf61998a1c8a9f0b2c11d42b587d60ad21ebc349069610ea0d3c3d7034d152e0ce81a10f9107ee02d81fa8a930d440fe405780ae04a2298c5310332065c45f4531912e068c4a64525877206321edc08d07b627ba27cc07f059e08ea271c2071419137e1da83d0895f284c13b44a58986123a183c02b060d051e50a814688c7118c262449b826a1492243c13b064a28ba238c38706c90bde00e80ca85e30bc417b826888a3010c228444f8166032a0a8c343008605a40a8430786560c1a209c54f04a90f66028806e878f027423c43af876a0eb6059818c872301241a381ee85ff273c22742a593ca12da0e0c31b04fd061e1da818c8213025c4ec4107835e062a06bc44713de03262a483a0816b02d413f409383b2279a025c2ff03b9011e1fb816706d10096012803d007e1eac0e0804b008e06843dd4047807a00fc3d580ab075200343e3804709be09e4162823b0125011e01e87c7065a0ea40f0800d0a6213e41e383c90f861f040238093848a1efa023c23b05ca0afc160838b0dbd009602581c101ae024c01281a3066a0ea401e800d08be1224247848d09b2))) (q (ReplayFast.packedGroup 6 0x8c12582451272036403f8757001a1552081c25703f503660428023049607a448880710fc205a41a18325127a085c08180d905760da206cc1030046092c03887e1010a24f410b81e9122205a4021802712460dfc09c87530a2a126429a81730e0e05dc07980f101b2161c03d41038046092c03887e1010a24f410b81e9122205a41a183250206250c1f88369034e146a081c023049601c43f08085127a07a448882451272093449f892302060a0c069825704c9040e1258023049a24fc141824d0496008c49f893d00e21f841228939010a07a4488892301a6095c172823681a7092c011893b03a2085c0b48043004e01dc09c83250ea61d5449b81051432118c0bb84c513a2027424f8459001214544ce87070206034c52041e98046092c1228939049a24fc061875713fa0214011824b048a24e402e8937029607a424e81f100e21f820f8c4c306820734192824d0496008c49f82451272009c0228a431432094c04b823712460b2c09d807709ba24ec138845283d3052c12580230d721f8406e80230496091449c805d126e021452184c5034f1244070c30711b90376122824b0046025c0b9892281870e0c166823a80bb095c02e40858496008c042889500e21f84076893c818301f412d8236810b092c0118085128102b61668918810b092c0118757049a24fc1228939010a1f8401d80c106e60c3405640c18046092c12289390eae093449f8315015b13e42aa40858496008c126893f050a0a444a1824512720214056893704ae0d340fc80e107c20dba056c24d0496008c49f82850522250c042893b075224f446e820d0496008c3a980ad02c2077c48840858496008c49d83a9127a1d4c1228939146e237449b820d015a05ac4954023849a030406180dd049a008c06080c3034e021439388a1113e21f419d828d05022274452889b041a0ea405681611116077e1a78372834f037445085330f59037617e828f0676259a061c0850046093406e80c3051e082c4b040dd864a227c1468281114a227444d820b014d030e1928293051e0a244b48961014e256a060c22504060214011824d0182228444f889d064a030c44d80a7051a2292061c023049a0a0444f40c1844a080c042824d05260a3c4b4896712c20cb4053828912b502b614f8045006204dc12284010912123c4e884d900ea11840f881ed04ee01a41a280ad01e2026c17d40a7853e0d040e683f10752029c003800503e213044e884bf0a1a14542428471078902160118245049a021410c80c0810b021401280c1912e0a3c4a4408592a60a3c44c4025946e095c0f2800b001a28b40fe4023848a008c0068025010a03040f2833b129628dc4aa40c1844a08644a54085804a021411382190fc603b44a34085849a0914011800d004a021401780c303ca0cf40608a3708b6251c46f853101b9030601789510182238206ec3f107520eea042c08503ca0ef41408945146e253a042c08505021472042c219128900960128084814f0ea41a0832d053e0fc413b84db09b211342968a48804b03740538281004600340178137034600d40128489091a080c28681e50676069c0ef896307520b041dd41a7839a0d0410581a712b1021606e832d014e0a040e688e311ca02ac1d4829f01da09dc3dc88d9139e14cc09d837f06120d04474402581ba029c14081cd0046003409b81a3006a1224246848b09b21434226802503be02ac1d48085034e07a413b41df939a2572012c32d039a0d040d3802512b1069e19683a90712240a06ec0a7051a008c4b280ed0fde089c3ee40a7849a069c4b4833d01ba029a0d3c24d065a07fc053833b11ce259c0d1803506821234245850d089a2584105802587e2069a011c24d004a008c14080dc8047009411780250796008c022824d12c22394146808512c9008e1e589470046093412283cb08de00940ef837888df0c3418a845b0432079400581fd04ae254222dc949051a25321e5c0ed00490de6186831504320794470800b04ae07f2012c24d00460c340538281051a0de412283bf0fce1f943f787e903a202ac012832d075207944e987d5044a1f8c09d87ed053e0d0425740a7877e1faa011c24d0046029c1df83cb0fd60a043f343cb814e07fc140822f81da25620ffc24d01bb03b44b040a78046091412680ab014e254c11d8239077e0b1412982570fd625244b08041808a083414f8040814f02ac0118245051a029c10180dd077e089410c87ef0fd21f943f687e3075208e41a0829f04a60f2c13b40dd814e03b422d40a7851a008c0f28025014e091406e81df12ae28044a641df848a021402180ed1226254441b894681bb238450088de814f02ac122804501ba021447080a711c90376022895712ca029e11d8239053e083416282530083279c13a402383a609141268313067a0cec0f181df014e008c02080dd12ae25ac2a7823b047228dc4af82c504a625344b280ab04160a7c51d40dd83a6078c18980a7004601040ef833b048a093406e81ff006a12244e8822f0502254c4b38961077a08e41058a30845f077c19d894f12ba08e451b8253128a2564105822e877b254c51b894883ff1b5447140dd83a6078c18980a7004601040ef833b067a030c122826d010a238411d8239146e0b1412988ec810b02ac0e8802f026e068c01a846f010a1222053c1df0676) (q (ReplayFast.packedGroup 6 0x1ae035801f029a158400f85a70ae20ddc2d5406b828204fc008801900d61f1418980e101b104e6421816310ad03c616b80f08207040c1e4410585820d8a012c2190049040e0b5890681b30c641b840cd910e064c4754095923626540b188f48123210c41a81610f4102161168084803f16942b785930256007c2ca8599012214ba00fc141027e03842d18095063e007c00c8313027e00442c983d1019601ac2c081bd11ee233c51f88b6812b15bc2d2801f002202540658599028204fc07085950b2606c40c080c7112502562d183c30b25024616a82e105e6168203ec33303b900860dc81bf0745006e09a852680271354258822d0dfa1412004c01b0042074c00981d90012032c14b403986be1542004c00903a607540ec807d00720244122809510c101f60ea81d900fa04e411f886f053e21a204ac29f10b902460e981d503ae07640814039849608f401c407d83a607540ec89a7053e268201cc1d503ae0764433829f10d500260828009084a07540ec82b10872075c0938261024610dc16980d9038a0f4c2bc85750afa15fc2ad82eb045a10fc1c6840d011e142426a85208013041403e842503aa0764158812303ae10dc16980cd01b20b5401c80090b7a16ec2b483770b3d00e60ea84250872075c0ec82b1024e09842d985b50aca0ddc2cd4009825607140e981d7045a00e408082eb0392002427984f709a611e44ee808f0abd0026080813d09660b1c21580b1142e0bec2708091012a0022082c5b9020a15da09cc1d503ae07644db829f136504162ce856706ee16da081c9a3053e266a07dc08907b503c6116851681b307540ec82b70b52158c2b985ad06ee165a03ec0f100fa036418e831103a607641e8829881e303c406c810501f6040c0ea81d911360a7c44b410383ae03bc0814105863a00840c640f1863a00840c680f10aee008400980c70196224c0dc858881e303640784103909208fc49740fb83a607540ec893b053e24da078ca03063a0084148818d03a603c444a80ef125503c607d820501e21af443e40f181e203bc46d40fb83aa225c077892c81e3081435e40e187c606aa062c6d1018a2694122886281bb24c40cc8990818b08f406e401b8036031206ec24b10d903660108013019503160e980dd028a031407880e101b103c61c5859081c305ac0e981d711f6241411f883a81bb15ac06c80610b1903660e981d7100e205411e881c81a70d1c0a940c583a6075c36840a181120282061c08d026a028205cc22d099e132c12840a9888602a2057c4690a020be2054c08f071a0d7c2a24097826a0e7a045c4fd08e902162908473096501f61f0842480f7022424d407787160e7a023c7bd103d010e16082bf0d7500e601c8839006623e201cc0310072217a017c4390811008e3eb89ba800f011c0218023049601ec00387e1044224dc49e802f12760a7c03e89410682080c12289390472094c0f584c5092201dc48888dd02c6100203bc0230496001c3f0824512721d5c126893f018627f435c4043848a092c0118939008608c4126893f05ca09a2021c2450496008c49c8043046e011e006824b0046001c3f08757008e013c03540438046092c18a80070fc201ec1108937127a00bc49d829f00fa25041a083250406010a023c023049601ec10180070fc224f403e8941064a088449b802f12760a7c1a0824d127e091449c82cf00fe13e411b83150087094c0f589d10a2a1ae44888047125500be125802300fa250403d80070fc2088449b8341039a24f419282030ea61d5c126893f048a24e416580c1124602e409d80770506250c1f8804301f6048c03f84f9046e0c6c129828504fe225414e82b5005e07ac28184c509822744488849f08ca13ac28a804902e60b0c1b2800902ee111c0628a110115010e011824b048a24e4126893f0eae0b2c00387e1009e010c11d8069801a01aa021c24b00461d5c1228939049a24fc16580c1025202e412c831b070609fc155843a800f01f403d824b00461d5c126893f048a24e402f800712760b2c06080b90456095c11b823500fe0c6c1548128800f008c03e805f00f608ac011824b000e250c0e8826d004e01f44a0824d127e091449c8257124601a409d80771222010c042844901520a4444a408589120382003c1d104da092c011807d12820c9403d8203048a24e41d48007126e095c49e892307e201a4488834302d2121c24b4069930a281a003c3a90496008c03e8941000e01141a081d1004e0c941258023124604ec03b837f090a120425f845304de2862003c023049601f44a0804506820ea40e88027064a01ec10187530eaa091404282a1000e290c491813b00ee0dfc24384dd0902117404b817713ba114c0b484d7015e0f1c03440078752074419284c10986273c13c800709020dfc4914085949a286203ec24b004601ec11487e1127a03cc495407b8046092c122893901b201f403f80150eae093449f812900f624dc12b825d020607f41568315046a0b3421d407b8046092c06e8911020a1f84122893901b201fc03e87570252033449e8923010a1d4c126893f03ce01ec1f88943050624ec14f80d280f707340b48043004e0dfc09d8325148203c428a849913a201ec0b98a4302ee05e417d40dd8046092c04281050fc2091449c814b00ba24dc46e817d1026290c24c80dc820b) (ReplayFast.packedGroup 6 0x9c61a0820b06d10526198814884ab089c03841ef808a08340f7422d844209c200bc01713f5046608c8556821b023c080822d021a11dc26684ef04aa10ac2594177888610fc37140a3814611b40bb42db879e0db420542cf859e23f2017c9f9005e0e1207ac8cd01ea22f4125882e84e3095c3db40f581ea089416d888901ea20bc138833b0f7e1ecc0ef889102c21144044861885b703d419d82db068a22fa16dc0f50f7e1ecc10688c681eb20bc44488cd05b6100424489d1076622fc07a824d119103d607a87b3044e232c1a08281118e2314105829f024207aa16dc0f50f66089c07a87b31112232c0b187d1112103d645b80f3118d00ae0b780450056270c16d89cb03a204c4244844301ea24721d9c025048a230a195c19103fd07de0fb843085af0b5c17842a3900206643ef415d93f200bc0ae414780da0aba014c029034605bc0a3421b869a086c1b9412184a6099a03ac4e5024201d415141d1865605bc183820f03a107fe425800712d9038e0718413056903960ff80e4876308b42ac435986b20bca04cc2c9095901360268098845f08bc184439784260814408410d825a0224086435d871e0d721c4c33b03c90a6e062829701da0a6a14bc297072d0cce1c483b0859f057c48f407f859e01fa152c33305490e7e1cf886510f2091c43b439f873e26c412489be873f093412589ae864f0c9c1cf43b18c7a0b7c36743ab8cf60e2c33f439f87e20f1213fc5d30716175a0f4c1e9101e09fa1cbc80d100a09143d142b98d8a0ae4367439592fa0664495435385c61082182c15706a6105c182438985ba0b8c31b42f7827a10241b5812480730bb401c425f825a11ea12dc00d05ed01ee16f807a840308ac13182008317022430a418980c2197a05bc18904b6062c05b825f072d0e0e03085f687030d7c25e409f8112027a1bcc3770d25044e1c6811280db10dc21c806c86df27dc406824d0f450a9e15387f906de25d21b8c24b10110dbe104897e85f30be43d0436786ce0dbc124824b13250dbe42c824710a90d9e4bd8977049a21321b2c80103461eba1b1c8dd032a24021a8c351033e06543dc43518fde06443e442fb925623bc0cc897c854f0d4417d87f0846b09ec153823486b30b9420b4357851a0bca169c217100505ae4eb8488829b0534169816d02d502a603081310151098625b83f104c105ae0b5881a86ab233c47b40178c76005c4ed42c780420b1a1a8c213040a1fca163c2c70cf90d161a68372865b02dc0c640bb8616282205bc0b701750c864cb819912650c7e023819d05350b1e0de8668857722cc479819712650a6e15d82c7048a092c45c40cb8656032a11ac2ad0469070614c829b014a0b2c0e0431d8a2611b44d542ad87020ab20aec1ff02b90c660d18a1a86270c4c4bc820513010c4e105821112dd0c3618a830d06e5072618b81c88623003c4ff430985360a64172827e80b30e5402c430586ae07c20d6c43d07c9043e095810e827706b447f813a85f708344b742bd8a460af205dc0bb02510be63f8824b0ffd0bd621e83c307f10a5e14b87a5047a1ea214bc24b047e205a036c06d03e101fe03f823680ab01540ac414d91e226340b787f880df05340ab404f809e0a5a01ec03d00dd0bc648a88ef02c625e216bc16702da234209cc13910690b4e48481710f8103961f080e4859b110c1ff422f845e093c14c42c98872101a087c0c7021d066e47b88db033621fa154c8f5055222d20aec14d02b9069e16c81a680db0bd41f3806c804721cc01142c788fe230215dc829105a08f441541fd828207f2156c38303e10aae146840a8553065c49a42a1886e101214bc0e5025109e60ce81a1121509de13b88ad050222c213bc28f05122622138c331066a233206cc0d9056109be4da82c284c313ac16141258012079a02cc231082a0494130405580b20154094425d87c21022077c25d01de03cc076887e81df1eec07787aa84bb22ec3e0405785e2015a0a0c2f10281096e17883b884a30bc4292424f85e20eca117c2f1076107fe178835883f70bc41eb404f85e2013a0f8c2f1087504a6178812883d30bc41d987c283cf04f420341d985e2015c0fe41d786520772053c20b064e029a0eac20306e9074e18b830f06e50746245844d06cd07261878370819729141b4400b801627d201dc03b0195071614f845483630cd40cc83aa80730f542218038834f0404116824f09921334277825508560b220bec83510b6066442441798346224a00fc3e1080d006600c855d003e162c2c783770ad905de22383a0829702340a540fb85be03ea02dc38f00ed015e02d805682e70db41b5806c82a7022423e414d85e227f20a5c1350a55004e16b838d002501de16e807682830d441aa400980120f3209ec00907f904ee00489c481b300244e3406d80120c82035c2d7071a0e2c21f840d0026153420d401980d6006409f8011027604f40a088d501b201b4113824b11a1036609f806b11aa1f143da80d9044a092c4f44141827604f4035813f02d605043e287c701b2089412587cc828305b409e806b003204fc008806d04522484113824b123d04f60358019027e0044418816b02da1e7c1828844827701ac00c813f0022210c48d813d00da089c09d413d80d604fc48d88430f8a0364112813b8496245206cc31306320dca06bc2e101ad)))) (q (q (ReplayFast.packedGroup 6 0x1cbc01282430e61042e085878b01da1c0207bc2eb05d2190c2df864081b30004148800300020a4c049c769049a1d9203cc7bf0de900de4d480bf0e05000e00080370e16000c14987128007000c38a80d901261c6401b870b00020bac38689b9096a136451983af0e21000e03c89d1096a13044e7871b040a00dc385800105d60bb4145871904e609d4180800303b901e601b870b00f2058c3878a050ddd036638d821104261c7c06c86ee812700dc385828b000101661488000806f024c38b80370e3a03dc38982470e4100de07b8713006e000414187190e3625c44e784b7022a1c7c390832f0a92077402c86ee822b08440eb409381ee024c389410584220ca429e897081ef000438d833d077e03b437740d984461c5c049c23d0e410126103803d84c2138a000c03d01261c2c39080010092036438c82810e361c741208717004a1c540fc80ed0e3e14cc37740d9807a024c385804913c21c32049c03d0e42000402480930e320ea414789e50e361c7426c84190a5a0c9c512871e817f0bbc176817481270a24000c03d0e26000401e8721048e1c7203ec2030426081438186f704ae0d3403f81d8800300f4024871300021c2c01b871b04361c7c07687bf0ddd000601e800113d5016610282230e29000601e804904da00044f289cf096e1c6c1f580710ddd00f601e824b00b2024c01e8281051201f4126873680fb012401e807d01260164140807304da02fc1be8035091227443c580250ee20bbc17681f90f2a14cc3808045041a07b205fc24d007901ce126877c80b3024c03e803d009201643bc89e509c21244126877d051e1cc401a874080b3024c01e821d0092009407b80730b7e0994119805905da0ba405f405984ca0164218810505620abc08a8123086e0b441478735057a051c0f180d8820b1db403c874f027e04143c3833b00d904160fc878280e70bac17680730dca0e2c3734073804a01cc08e824d020904761d489e505e60a3c08a87250062124c395411593ca138424882ef05d600d405587450e7e01040fc86f30a661d22082c2b70f0a1db414780790e660abc3c1874f01da0f9c0ad86fa81ef13142608491139e2794126837d0f0a00d4147873280e70adc17582e90db61b5c21886ed058204143b78073098a130424889cf080227943a14073836e0b0408a811d084e0bb403c80730352286407b40bf8dd60e2c374409380fa1d7c01e80490e7a09343b281490ec20b2c0d88755017e024c15a8257046906c6024873d007a01f43af81490ec209343b281cf091a143416582eb03620e2c32880890c1d073e01a82850e59052601889e50292067c3ac407d848a00f203cc2ef05da16ba01ec79100fa1da4024803d0eea01e438281f90f320cec0e741f985da0ba4105826e80f301f43b4803d0eea012417782ed05d2083402281ed098213ac16183f101da1e64512873a807b01f43b480250efe01e401e8704839f01f41df876880f301f43b4821d00f2085c3cc833b03f101e603c804905de0bac17682e903f20c8c19d87990e960fc40b782c309ce13ac2638519039e0c0c1b441f981da0bf439d407d843a01240198791043608fc3cc877f00fa1dd411181f90e0a1e2410989d480fb0124102807d096a27440b180710e0907e617782eb04460d3412b870503f2084c13d86d8843b087410f876900660bc43ba87910406012410d807d0f3212d411489d105fd087e0248219044a089c3ba87990f221c141f889cb0e950876101804905da0ba410f8219044a089c1e2821d05ae0fc416184e713a226a412683bc85af1c0c14483ba843b0bbc17683c70982087416b8772843b0bb417483f113520b0c10e876c878f0bb417489cf09d6279416183f10f0d0f163b7878d0dfe26a42628491060e1d121dec2810ee1087e024820305de0bb41de8229043e092c3b186f50eba01140f684c109d60bb417482c307ea1d621dec3bd04961d9a1dec24b0092080c17682e9077a1bd4110875d04de1d8a1dec049077a0c1c39e43bd840613b21ddc78d072f03b439c437d8e8e0a043a142ff82c61c12178c21f05e2092c3cc42f1809200cc10d802d84961e42000c20305de0bb438c89d513ca000401684db0dde12fc11081ed0e290b5e0f680450e0509be1f8826f1351086e17682e904350b4e37c82430e0101b603686c884c30df44d4421b8422098403e404980921e72104c0ad03f907ce4b880ab05fd01263a680490ed6092c391416385de0bb4022820903d90126391804905de0bb40b1879b044a0cec0f98777008a086c24489d103da08343c9421b809210040b081df0ea107ce0b1821b0f35058e02482ef060e12244e88a43048a1ddc012878080931c24391804904961daa024c72300620cc429982270f360b4c3c080250eee01243e8875080930d0417782ed02c601244e184a503e50b4e1228722859f23bc166c24b11e9085610a82cd04220e5a166c2cd041a082c40542cd85a6267a04ac0950271066e21782cc822310fc0884179833605e407a819703fd05e60cc817882730bc416b82ce812b02541dd8139049624340b388d4827320f40b38830812b025412581388777057c0b68845049624821dcc191033a22821dbc19f01e9086e19d821a807f00fc227408585b202121d9c1fb08110a9601b82a500f90d161db85c2836b147c25084a70369) (q (ReplayFast.packedGroup 6 0x3ae038890f133208a44e08023081605b405840af85c6054a04fc0af013d03560bc80d5033e03aa08cc13d08110176096808900b9045e0de80b0822b13d44f8817a8223110408c84aa821b0dbc3d383711041008e43980230001037604980dc80930d7c024410b88860e02084c3df0765041612781e881cb03940f840f985b2043207bc093072903d616d82f681d706540d0887c81b3000c06c816d02ce21ea06cc88502be223a06ac0f503fe064c0bc40d3824e0cb2022c17d0126011442040bf8cf60eac2e5861902ee108c32d40bd811a097a058c6630baa188c34883770d19028e16e844a813b1104440409b814614e4334406d84ae01fc056805703f901761c5811080b306840cf8886808b065441940298cd219ec33f86190cea2064095843f07160d4a013c38b087e0f0c0148511073a10a40134029878610bc215850f05e9009e4f9841c800300043fc8143077e0512000c001131a01040a240018eb6263c014805907360e640a2821912fe214c4788027068201140e68325026e0c1c19f89cb0912026c04e89d114320f5406a80010a82001405e837b074d01660a28029043225fc0e888f08053263c058891706b6017c478814d060e00a44ba8547047a0172014c98f06b6017c4298059048a0a344c1899100da00a202ec97f00ba260a058c9df131e214c05f80d3091202c2069c9830686274429a8151049625d4012897f039a290c2438108817f051402c8281051a261c1d489908053264414782810006261c01488f080db1fe4012897f008a0734013841913160a3c14088f1029a000c036898681630c1c47840a785461eea020c2250676029c058835711a60102058c22504d5029e11283748147019c2f640798346012c03c4093833e0caa041c135014501f61f8827080f301e412a880080f32644029c0ed000722d402988271166000c04188a7051a01f2029c0030106229c16a822506761efc146882703be21fc3d7827701ea22bc03c888d066a1ec424489d1116a09144558025115208340e2402b8442014a001c8b1104e000c12488a6800722d443f88270056000c12288ab004a22a4200848913a2024c45982550f5e04845214093916a21fc413802b0006091445580251152073420084890a6a274419881370676077c1c487bf111a003c3d7814f068e034c049810903de22ba049c1a509320dfc4ce8483030a0e940c78892800701e44598255000501e619d80a6805722d405887af10fe0cc40498203044a086445988a9115e01e401540b1844e0d9a053c1df111a058403887ae80fb03d403e88ae8127229c12588268107209c12588b480fb0914125824d1156229c4588281004a22b405388a880f30fc44e5407580ea012c1b240758f76152c3d54073880a0a841f1806e80db03ac055898f124e05ac2004059931e262c1268852809706741db4049826a111403082bf037e032433780f90866046c08b8a1080870ce4020c1fb06e500060008074807b000450940378002070a019c00108ad00b600084788023000421a40098002142a002c0010a11000e0b787ae8003000c004802d000200f40218003001200cc17782eb05da0814008827504e6001418084a903d90046004803d00860814001803305de0bb426d89cf097e12dc02581ea800300f40218001006e0a0c02080090e661e0c0768049040a1bec3c38229002100f60048003005a01040048003007a016412b8037015a05041168009000603b412587048087000401b82830082000c00480330e5e1dbc021876d020a1dca021c0410e5e01b4008822901da1bda008c011006e010c001406d801201641018037042201f4029800304961dd201ec24b0e75004617582e9007a193c0088002807b000c03c80890012092c020800105da0ba400c80730c1609ac10181f500b21cec3ba8231007a1e6419c806c80f30ba42e2800300120ba412582ef0c8e15ec176864d006e010401981cb010609ac02c820303ea0b2c39d87890eea07cc01e80450f3208a4382407385de0ba405840598012000c11f824b0efd010602c80378012000c12582490f2d0026004800100820cf401b82030526000c510828d00e601e41cb870280f3085c10586f7004a0b4a039c001067a080c1468a210dfe1e2c3c68243041e1dec012876e8023022430640098002010419e803704060bb417480730f7e0a1c1c4800d002201e420182ad001208e40ef81f701261bac374868307161f1a049c357000101e60ea803680e70104000800300f20a34122807280f3000403c828d0f2d01e6121877e808301043b4405384ae014c1044041806e01041018266808300dc0018763048a1d7c12b875d0416083403c8766806f000c01b80410126098c17780bf0c921da41c5864a817f0bbc044860713921822058c64701121812049c2e90126194c3b4838b0ca9024e17480890c222724309404180060bb402085fb011218fa020c0370006024c001804100870bac1728641011217f2020c0d9006e1cb417582ed05d2190c36d827b0ec61d844b884db09d20b0c0638042806f0364000833d00060efc0208219044a0a1c05886f10dee1bec4de8036816302c405f80ed0edd02fe05f80ed098227643c140b18e6a03cc395404180020cf41df828d03ca0a1c00780f702161bc439b87330e6a01040c3872880830bbc17580b10082) (ReplayFast.packedGroup 6 0xb9404486c701e213cc23489e280230044006802304c6006c00b83770d2a005c0088089003604b40894011801a008c17982e504c600541d1801b087a005c319863507160e34035840d07621f2c1f884d307de1e3c008402380ba006c00b802306f218c2011c017001a00541ba83a306be006c03280710181006e31e8017025a003400a83a30da619c434c808d021614a423580a0802f003400a80170b920e8c2f985f50bb2071c1c785eb01c6103c01c85ee802f17241d185f30bd203842ec400d802e170400b8037001a04bc2ec838f00ee17d200bc033006a023401b800d0056005c00d835b004500d634c8033806e003401986270cae018403d4033806600dc1c7800d026a111c30b8361007618c4251852909ea0e840b48167005d00ce0068135006e0e3c04681c7088e0b8423a803507b6052c04b84fb0a0e1b340438081070e12842c2858301fa00cc27a403b806e003425c833313dd00de00686d30be61adc04586388047003415c82bf04ba0e8a006c00d0cd6008436780c307c617c431b80370d6a103c07f8023011a1a5a011c02313d900de09885f0804700dc233400d801a009404185f0801b003c01d8001008e017c007800d0d760844011809f1329008e01180478002000c0768024805f003c0124029804a003c0384015802a007621b810711a50056179801d002a0894155401581a20bcc00e8263015a00540378029021200bc003836d0132101c14c83dd024609f4082402f80ae01fc14d40298f7e003c11380290622013404a804f01b601fc18f4015803a0bcc13185bf01ea0a4446982c9002a0e1200ec2f30b7e02b406b801d0522102c03881d3061a14fc12d823b052e026c4288093008d00762df80ad060a034406b802f01b600740038094803b102c164822f00e20c3400e80a501360a5a017c0ad016e035408383df079e049400389f90782035c05682f300de02dc01780cd00e2031403683aa81af0d5c020840a806b0e3c06b400f81be080c0868a0f0006017c00689b90976124401a86bd01ba003c06640df80be003406f82290496215a06fc05f001a043410189b9141e000c25a81db0396092c110884f06821af406f8197090e21241d283110319043641a805f059a0032065c23104d102ae05586bf037219fa055c0710232009204fc6cf07161b2a02cc04b00b2243a01ec03d073d00c616f809e805717d403086708047017c011400d801a008e3df8024801b0434426810d004a0d9c006800111de00c44bc885100560c4c4b78341004602ac06540238522008a055ca05027100364bd810f09c21314000800311de0034101822112de0484129811510a20a0c4b980ab053e09d41628029046d0456000800311de04544bc412192f20d04000800303d60a7c4b98283022b25f42058318821f000c477849108be049c0cb892b001f0c440c3400d800623bc4bd833712f204dc492837f10a200ac006896f098a12fc0e68341093e1244242899d08be060c093892b0a6e061a006c26704a600044bc802b062625bc1a08001072207ac48a829d053e0f644b9800d001e0a0c0e0410d84aa009203ec1a3000500963ff87bb004a1e8408787f1049a0a343fd4025804a0484081880100fa000c01a848909b21e8408787f1049a1fec20982810fe61fdc515800080fb043c3f8828f0ff609343d040258f4204843fe810f0fe209343fd828d004a09143fa4025821e1fc401287f30802122c2268331100201f400040cf8aa6094201ec10d02e20d9a019c03d00661c1c067849481fb023407f80fd022904fe04780848227023c089413d8316171a075c1890bc103760758824814f0d44053406980020374034411b84f2012c441401b80360e4a08cc67f00c2180a011c02307e2046a02bc20100ae08aa00cc019023104a600c81e681eb006407a412580320492093c8ef034625f2083c007081103163e28007018a200408387c8818b233c06240db813a017633885c90c2e017433340d181a2007a066c2a901b60332091c30904d104464cc819912690346003825c817b044436e86450dc2034405e41118b7e1b7c37085ff0222191208ec33d09bd034604485fe817b0b8c2ff8101017a1a7203cc0790005033e06780d108a5041e0af87d281cb0c5c1a7810680db080c036821481c306d408540c18716208a056ca0d07c6001c2034015815a01fc11b8259018204a400a801d01c9008e000883f00460fcc08e40df924a211c1258928819b033447a40db833a064445140c58f9e0d52048c0670139020e030866a80d323940ca890a80870b3c41a4007800e282a014c01500d1005e1c7808d0105001e00c8403000e1efc00b80f5055a089414b80f30189005e19c837300860d641354007802e27ec50f801908060ce43df812101be0dcc04d834d01b60d1401483830f8e02440038089030217e206fc0f5055a089442840db80820a9a00bc40301b60dac06f88ff076a05cc20180df076a005c06981ae802f100c00b40db88060ce40ef81af01b603841a482508243010417c410f8ffe092c3d040c383661aca04ec68f0ba6043c3448135013a140423486210112174c0618660821f1884087866d018e19dc34785d3025a0bcc16a85b1056619cc0bf83e3141a06ac1a780de821f19b434780b1021e16fc342403b8a6e00ea08ec875049626b208dc3f712f9))) (q (ReplayFast.packedGroup 5 0x2c0ac810280271f1400240038006001c00483b510e20f040028019018a02ec02a4003801a012c001802b0346049c125885a80230ee415d4009800a283c006805f001206740144009801a0c4402f802902da0644025800701b2033c450400580120044002801b013a1f6402d40098012001430f40118c4a002600480050bae027434580fb0035002604e843f071600143ec8013013a00bc2e84005802e080c00a80b105e60b541728263000a04ac004827f003a0044006401d813a110c3438681011204fc1d880f90202023c0d38429085a104426884d7018e0a94016853b01ce03a41fd4009802a02c4179801705ca098c00282d5013a00242eb86870d02022405c83b08013005405882f3002e0b941318005013a110c00e801f001201aa00fc09d0026173a00ec09d0b9a004e211801a80131034221838d01e21f2c04284f107de047c0044005813a110c312861d0c360e2c206838d002600143e54017802e005401d80be802f00e433c80ab0c32005c33a4019803201c4113809500a2057200cc7c500e6283400c81568037006c00e400580d60fbc1f8878f0009006e0248027002a006c357801f0d5601ec317401b809e009c00a804900c200c400d8628809f01240138061006204c40174031802a1a9c22080310c55009e02480270d5a0184098804f0d521ac421f838b063a1a8c131803b0d3d013e02480270d5a018403d862c8093009c2f280150bc204cc01385e50bce00542f085e3005f01dc21580a2804f009c0308027009e0d7c03385db037e00bc07585e704c616fc2ee87cb0bbd00be09987db057e13fc064853b0335009e01383ed005e00ec024402f837e00ba013c00d0376009c01783ed007602f2013c05306be00340dd80270019014e35785e707da02a4352826300761a82024c69f0bb602f4024869a809f01842f1401f80c2179a00ec615003a197c00a85c7025a199404e813d0226197401d82630cb500763328615002e1962000c001000e0db4020801d002a0b24094801f06360e1406580b505ce0a52000c00d0452001c03a800101e6014a000c11b000101361a580d301c9011e1af8600807700ec10180710042009201dc06701620244010800d0582018c2e385d707860d7201cc20304d500de0258078803710fc1c582e3003500c609a8030806b0bec07b83628067024c088402b80b223d403e899880330c2c18a834f003202ea011c0d5001900860068021022d006e05785290a9a1b0a00bc41f0019004604e8153071615340d6400d801a0bcc00b8011001a04c400d86c104c602f403182d505ca18e436380890202150a00dc0110036003400b82f30c72) (q (ReplayFast.packedGroup 3 0x34004800100820eb403480a701e6000a005c00d0012002c0028023000201d44388165009a015400d81a1002d002e0048041000500260048a0f0026002412d800b082605540ac822b07d2078401f813a8013002400c800480130024010800e8007000c021401b800621ea00bc00311ad004600188f2801303bc001c00d00060104003801a80070014004800d0022005c0018293052200f2008c00902da05bc01240038006035400380108037000c0228033049600d200bc00301260c82001c003002e010408e8a0d143d005e0068003007e00da000c1c90002074a001c003016600241d783ad04a20c5c1878099000a) (ReplayFast.packedGroup 1 0x800300760b1c0024003802a000a002c0bd06ea001401480470021000e1358001801208a400480070016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14470 : (runProg 6 (evenMask 217) (s14470,get4 s14470 0) p14470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h76 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s14470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6828 u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1817,Z3097,(R Z4866 u72 72)⟩,⟨⟨Z249,(R Z7044 u82 82),Z249,Z249⟩,(R u106 Z2167 106),Z3460,(R (R Z5291 u84 84) u126 126)⟩,⟨⟨(R u15 Z622 15),(R Z7256 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u49 Z2511 49),Z3761,Z6015⟩,⟨⟨Z1236,(R Z7657 u92 92),Z1236,Z1236⟩,(R u113 Z2738 113),(R (R Z4194 u84 84) u87 87),Z6627⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6879 u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u104 Z1851 104),(R Z3201 u30 30),(R (R (R Z5070 u78 78) u84 84) u120 120)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z7104,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2204,Z3536,(R (R Z5472 u87 87) u126 126)⟩,⟨⟨(R u15 Z741 15),(R Z7395 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u113 Z2540 113),Z3827,(R (R Z6095 u70 70) u118 118)⟩,⟨⟨Z1304,(R Z7739 u118 118),Z1304,Z1304⟩,(R (R Z2884 u24 24) u40 40),(R Z4354 u87 87),(R (R Z6719 u70 70) u92 92)⟩⟩,⟨⟨⟨Z88,(R (R Z6916 u70 70) u82 82),Z88,Z88⟩,(R u38 Z1932 38),(R u63 Z3267 63),(R Z5152 u78 78)⟩,⟨⟨Z455,(R Z7150 u118 118),Z455,Z455⟩,(R u12 Z2262 12),Z3647,(R (R Z5563 u90 90) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7594,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u49 Z2597 49),Z3863,(R Z6203 u82 82)⟩,⟨⟨(R Z1470 u30 30),(R Z7852 u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2965,(R (R (R Z4754 u72 72) u78 78) u90 90),(R (R Z6759 u82 82) u108 108)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z6995 u70 70),(R u12 Z158 12),(R u12 Z158 12)⟩,Z2029,Z3357,(R (R (R Z5219 u84 84) u87 87) u120 120)⟩,⟨⟨(R u79 Z556 79),(R Z7219 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2364,Z3706,(R (R Z5787 u120 120) u126 126)⟩,⟨⟨Z973,(R Z7623 u108 108),Z973,Z973⟩,Z2666,(R Z3998 u72 72),Z6547⟩,⟨(R u106 Z1753 106),(R u127 Z3050 127),(R (R Z4809 u72 72) u87 87),Z6808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6844,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1822,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z4882 u72 72) u126 126)⟩,⟨⟨(R u38 Z262 38),(R Z7052 u82 82),(R u38 Z262 38),(R u38 Z262 38)⟩,(R u106 Z2171 106),Z3488,(R (R Z5307 u84 84) u120 120)⟩,⟨⟨Z682,(R (R Z7284 u82 82) u108 108),Z682,Z682⟩,(R u49 Z2524 49),Z3765,Z6027⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z7674 u92 92),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u38 Z2761 38),(R Z4232 u84 84),(R Z6667 u118 118)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6891 u70 70),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u104 Z1863 104),(R u63 Z3237 63),(R (R Z5098 u78 78) u87 87)⟩,⟨⟨(R u1 Z414 1),(R Z7109 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2230,Z3575,(R Z5504 u87 87)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R Z7432 u85 85) u92 92) u118 118),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,(R u49 Z2544 49),Z3831,Z6119⟩,⟨⟨Z1366,(R Z7760 u108 108),Z1366,Z1366⟩,(R u49 Z2920 49),(R Z4460 u120 120),(R (R Z6729 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6959 u70 70) u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u38 Z1942 38),Z3317,(R (R Z5169 u78 78) u120 120)⟩,⟨⟨(R Z484 u42 42),Z7169,(R Z484 u42 42),(R Z484 u42 42)⟩,Z2319,Z3671,(R Z5579 u90 90)⟩,⟨⟨(R Z889 u22 22),Z7601,(R Z889 u22 22),(R Z889 u22 22)⟩,(R u113 Z2621 113),Z3875,(R Z6223 u82 82)⟩,⟨Z1659,(R Z2990 u42 42),(R (R (R Z4770 u72 72) u84 84) u90 90),(R Z6763 u82 82)⟩⟩,⟨⟨⟨Z164,(R (R Z7007 u70 70) u118 118),Z164,Z164⟩,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z3395,(R (R Z5225 u84 84) u90 90)⟩,⟨⟨(R u12 Z569 12),(R Z7224 u82 82),(R u12 Z569 12),(R u12 Z569 12)⟩,(R u63 (R u15 Z2411 15) 63),Z3726,(R Z5857 u120 120)⟩,⟨⟨Z980,Z7629,Z980,Z980⟩,Z2671,(R Z4032 u72 72),(R Z6563 u118 118)⟩,⟨Z1785,(R u127 Z3062 127),(R (R Z4813 u72 72) u90 90),(R Z6813 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6853,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1832,(R u63 Z3136 63),(R (R Z4898 u72 72) u120 120)⟩,⟨⟨(R u15 Z315 15),Z7067,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u106 Z2181 106),Z3496,(R (R Z5312 u84 84) u126 126)⟩,⟨⟨(R Z695 u30 30),Z7322,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u113 Z2528 113),Z3773,(R Z6051 u70 70)⟩,⟨⟨Z1290,(R (R Z7681 u92 92) u108 108),Z1290,Z1290⟩,(R u63 Z2824 63),(R (R Z4252 u84 84) u126 126),(R (R Z6683 u108 108) u118 118)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6901 u70 70) u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1911,(R u63 Z3242 63),(R (R Z5105 u78 78) u90 90)⟩,⟨⟨(R u1 Z426 1),(R Z7114 u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z2237 u108 108),Z3613,(R (R Z5508 u87 87) u126 126)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z7573 u92 92) u108 108),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,(R u49 Z2548 49),Z3848,Z6139⟩,⟨⟨(R u12 Z1397 12),(R Z7766 u118 118),(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u113 Z2940 113),Z4582,(R Z6743 u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6974 u70 70) u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u38 Z1948 38) u40 40),Z3324,(R (R Z5184 u78 78) u120 120)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z7178 u82 82),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z2344,Z3683,(R (R Z5584 u90 90) u120 120)⟩,⟨⟨Z940,(R Z7607 u108 108),Z940,Z940⟩,(R u113 Z2632 113),Z3880,Z6291⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z3013 u90 90) u126 126),(R (R Z4780 u72 72) u84 84),(R Z6777 u118 118)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z7028 u70 70) u108 108),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,Z2099,Z3418,(R (R (R Z5234 u84 84) u90 90) u126 126)⟩,⟨⟨(R u12 Z583 12),(R (R (R Z7233 u82 82) u92 92) u108 108),(R u12 Z583 12),(R u12 Z583 12)⟩,(R u127 (R u79 Z2437 79) 127),Z3735,Z5959⟩,⟨⟨Z990,(R Z7644 u92 92),Z990,Z990⟩,(R (R Z2695 u84 84) u120 120),(R Z4138 u78 78),Z6587⟩,⟨Z1789,Z3085,(R (R Z4822 u72 72) u90 90),(R Z6819 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6862,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u104 Z1845 104),Z3194,(R (R Z5063 u78 78) u84 84)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z7099,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R (R u106 Z2186 106) u108 108),Z3517,(R (R (R Z5430 u87 87) u90 90) u126 126)⟩,⟨⟨(R u15 Z732 15),(R Z7340 u92 92),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u113 Z2533 113),Z3797,(R Z6079 u70 70)⟩,⟨⟨Z1297,(R (R Z7687 u92 92) u118 118),Z1297,Z1297⟩,Z2860,(R (R Z4322 u87 87) u93 93),(R Z6703 u118 118)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6909 u70 70) u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1920 u102 102),(R u127 Z3257 127),(R (R (R Z5112 u78 78) u90 90) u120 120)⟩,⟨⟨(R u65 Z447 65),Z7129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u12 Z2249 12),Z3639,(R (R Z5530 u90 90) u93 93)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7589,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 Z2569 113),Z3859,Z6159⟩,⟨⟨(R u12 Z1408 12),(R (R Z7810 u108 108) u118 118),(R u12 Z1408 12),(R u12 Z1408 12)⟩,(R u113 Z2953 113),(R Z4692 u126 126),(R Z6751 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z6980 u70 70) u92 92) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u104 Z2006 104),Z3328,(R (R (R Z5210 u84 84) u87 87) u93 93)⟩,⟨⟨(R u15 Z531 15),(R (R Z7189 u82 82) u85 85),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u38 Z2357 38),Z3697,Z5763⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z7618 u108 108),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u113 Z2636 113),Z3885,(R Z6455 u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u63 Z3035 63),(R (R (R Z4799 u72 72) u87 87) u90 90),(R (R Z6788 u85 85) u108 108)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7034 u70 70) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z2108 u42 42),Z3452,(R Z5273 u84 84)⟩,⟨⟨(R u12 Z591 12),(R Z7249 u82 82),(R u12 Z591 12),(R u12 Z591 12)⟩,(R Z2478 u40 40),Z3756,Z5999⟩,⟨⟨Z1142,(R Z7649 u92 92),Z1142,Z1142⟩,Z2700,(R Z4172 u78 78),Z6607⟩,⟨Z1812,Z3093,(R (R Z4839 u72 72) u93 93),(R (R Z6824 u92 92) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6839,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1818,Z3099,(R (R Z4867 u72 72) u126 126)⟩,⟨⟨(R u38 Z251 38),(R (R Z7048 u82 82) u108 108),(R u38 Z251 38),(R u38 Z251 38)⟩,(R u106 Z2168 106),Z3463,(R Z5299 u84 84)⟩,⟨⟨(R u15 Z630 15),(R Z7264 u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u49 Z2514 49),Z3762,Z6019⟩,⟨⟨Z1242,(R (R Z7662 u92 92) u108 108),Z1242,Z1242⟩,(R u113 Z2743 113),(R (R Z4197 u84 84) u90 90),(R Z6655 u108 108)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6881 u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1854,(R Z3203 u30 30),(R (R Z5071 u78 78) u84 84)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z7105 u118 118),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2212,Z3542,(R Z5486 u87 87)⟩,⟨⟨(R u79 Z747 79),(R Z7413 u85 85),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2541,Z3828,(R Z6099 u70 70)⟩,⟨⟨Z1308,Z7742,Z1308,Z1308⟩,(R (R Z2885 u24 24) u40 40),(R Z4362 u87 87),(R Z6721 u70 70)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6920 u70 70) u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u38 Z1933 38),(R u63 Z3269 63),(R Z5153 u78 78)⟩,⟨⟨Z459,Z7151,Z459,Z459⟩,(R Z2263 u42 42),Z3649,(R Z5564 u90 90)⟩,⟨⟨(R Z886 u22 22),Z7596,(R Z886 u22 22),(R Z886 u22 22)⟩,(R u49 Z2598 49),Z3866,(R Z6211 u82 82)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z2978,(R (R Z4758 u72 72) u78 78),(R Z6760 u82 82)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z6996 u70 70) u108 108),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u104 Z2061 104),Z3359,(R (R Z5220 u84 84) u87 87)⟩,⟨⟨(R u79 Z557 79),(R Z7221 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u38 Z2368 38),Z3719,(R Z5788 u126 126)⟩,⟨⟨Z974,(R Z7624 u108 108),Z974,Z974⟩,Z2667,(R Z4000 u72 72),(R Z6551 u108 108)⟩,⟨(R u106 Z1758 106),(R u127 Z3051 127),(R (R (R Z4810 u72 72) u87 87) u120 120),Z6809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6845,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1826,(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z4890 u72 72)⟩,⟨⟨(R Z268 u22 22),Z7055,(R Z268 u22 22),(R Z268 u22 22)⟩,(R u106 Z2172 106),Z3489,(R (R Z5309 u84 84) u126 126)⟩,⟨⟨Z689,(R (R Z7286 u82 82) u108 108),Z689,Z689⟩,(R u113 Z2525 113),Z3767,(R Z6031 u70 70)⟩,⟨⟨(R (R Z1283 u90 90) u93 93),(R (R Z7678 u92 92) u108 108),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,(R u38 Z2767 38),(R (R Z4242 u84 84) u120 120),(R Z6675 u108 108)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6893 u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1868 u108 108),(R u63 Z3238 63),(R (R (R Z5099 u78 78) u87 87) u120 120)⟩,⟨⟨(R u1 Z415 1),(R Z7110 u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2231,Z3578,(R (R Z5505 u87 87) u126 126)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z7568 u92 92),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R u49 Z2545 49),Z3832,(R Z6123 u92 92)⟩,⟨⟨(R (R Z1389 u92 92) u95 95),(R (R Z7761 u108 108) u118 118),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u49 Z2921 49),(R Z4466 u126 126),(R Z6731 u82 82)⟩⟩,⟨⟨⟨Z113,(R Z6970 u70 70),Z113,Z113⟩,(R u38 Z1943 38),Z3318,(R (R Z5171 u78 78) u126 126)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z7171,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z2326,Z3672,(R (R Z5581 u90 90) u120 120)⟩,⟨⟨Z917,Z7602,Z917,Z917⟩,(R u113 Z2622 113),Z3876,(R (R Z6227 u82 82) u118 118)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z2991 u42 42),(R (R Z4774 u72 72) u84 84),(R Z6767 u92 92)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z7010 u70 70),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z3397,(R (R Z5231 u84 84) u90 90)⟩,⟨⟨(R u12 Z579 12),(R (R Z7225 u82 82) u118 118),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u63 (R u15 Z2417 15) 63),Z3729,(R Z5859 u126 126)⟩,⟨⟨Z984,Z7631,Z984,Z984⟩,Z2681,(R (R Z4040 u72 72) u120 120),Z6567⟩,⟨Z1786,(R u127 Z3063 127),(R (R (R Z4814 u72 72) u90 90) u93 93),Z6814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6854 u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1833,(R u63 Z3140 63),(R (R Z4900 u72 72) u126 126)⟩,⟨⟨(R u15 Z317 15),(R Z7095 u92 92),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u106 Z2182 106),Z3498,(R (R Z5421 u87 87) u90 90)⟩,⟨⟨(R u15 Z728 15),(R Z7327 u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u113 Z2529 113),Z3774,(R Z6063 u70 70)⟩,⟨⟨Z1291,(R (R Z7683 u92 92) u118 118),Z1291,Z1291⟩,(R u63 Z2826 63),(R (R Z4314 u87 87) u90 90),(R Z6687 u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6904 u70 70) u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1912,(R u63 Z3245 63),(R (R Z5107 u78 78) u90 90)⟩,⟨⟨(R u65 Z440 65),(R Z7115 u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z2238 u108 108),Z3620,(R Z5517 u90 90)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z7575 u92 92),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,(R u49 Z2549 49),Z3849,Z6147⟩,⟨⟨(R u12 Z1402 12),(R Z7774 u118 118),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u113 Z2943 113),(R Z4640 u120 120),Z6747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z6977 u70 70) u92 92) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1977,Z3325,(R (R Z5187 u78 78) u120 120)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z7185 u82 82),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z2347,Z3684,(R (R (R Z5585 u90 90) u120 120) u126 126)⟩,⟨⟨Z941,Z7608,Z941,Z941⟩,(R u113 Z2633 113),Z3881,Z6409⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3018,(R (R (R Z4781 u72 72) u84 84) u120 120),Z6778⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z7029 u70 70) u108 108) u118 118),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,(R Z2104 u42 42),Z3434,(R (R Z5244 u84 84) u120 120)⟩,⟨⟨(R u12 Z585 12),(R (R Z7235 u82 82) u92 92),(R u12 Z585 12),(R u12 Z585 12)⟩,(R u127 (R u79 Z2443 79) 127),Z3738,(R Z5963 u82 82)⟩,⟨⟨(R Z1046 u22 22),(R Z7646 u92 92),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2696 u84 84) u120 120),(R Z4140 u78 78),Z6591⟩,⟨Z1791,Z3086,(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z6820 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6875 u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1847,Z3198,(R (R Z5065 u78 78) u84 84)⟩,⟨⟨Z354,Z7101,Z354,Z354⟩,(R (R u106 Z2188 106) u108 108),Z3521,(R Z5469 u87 87)⟩,⟨⟨(R u15 Z735 15),(R (R Z7341 u92 92) u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u113 Z2534 113),Z3800,(R (R Z6083 u70 70) u108 108)⟩,⟨⟨Z1298,Z7733,Z1298,Z1298⟩,Z2870,(R Z4340 u87 87),Z6707⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1922 u102 102),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z5113 u78 78) u90 90)⟩,⟨⟨(R u65 Z449 65),(R Z7135 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u12 Z2252 12),Z3641,(R Z5547 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7591,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2570 113),Z3860,(R Z6163 u118 118)⟩,⟨⟨Z1409,(R (R Z7846 u108 108) u118 118),Z1409,Z1409⟩,(R u113 Z2955 113),(R Z4700 u120 120),(R (R Z6752 u82 82) u92 92)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6981 u70 70) u92 92),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u104 Z2007 104),Z3345,(R (R Z5212 u84 84) u87 87)⟩,⟨⟨(R u79 Z550 79),(R (R Z7215 u82 82) u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2358,Z3699,Z5779⟩,⟨⟨(R Z967 u84 84),Z7619,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2647,(R (R Z3980 u72 72) u78 78),(R (R Z6473 u92 92) u108 108)⟩,⟨Z1712,(R u63 Z3037 63),(R (R Z4803 u72 72) u87 87),(R (R Z6791 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7037 u82 82),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u106 Z2110 106),Z3455,(R (R Z5274 u84 84) u120 120)⟩,⟨⟨Z618,(R (R Z7252 u82 82) u108 108),Z618,Z618⟩,(R Z2479 u40 40),Z3758,Z6007⟩,⟨⟨(R Z1153 u24 24),(R (R Z7650 u92 92) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2705 49),(R Z4173 u78 78),(R Z6611 u108 108)⟩,⟨Z1813,Z3094,(R Z4862 u72 72),(R Z6825 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6840,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1820,(R (R Z3119 u92 92) u128 128),(R Z4879 u72 72)⟩,⟨⟨(R u38 Z256 38),(R Z7050 u82 82),(R u38 Z256 38),(R u38 Z256 38)⟩,(R u106 Z2169 106),Z3465,(R (R Z5304 u84 84) u120 120)⟩,⟨⟨(R u79 Z657 79),(R (R Z7267 u82 82) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u49 Z2515 49),Z3763,(R Z6023 u118 118)⟩,⟨⟨Z1248,(R (R Z7665 u92 92) u118 118),Z1248,Z1248⟩,(R (R Z2750 u85 85) u118 118),(R (R Z4199 u84 84) u90 90),Z6659⟩⟩,⟨⟨⟨Z35,(R Z6883 u118 118),Z35,Z35⟩,(R u104 Z1856 104),(R u63 Z3233 63),(R (R (R Z5072 u78 78) u84 84) u126 126)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z7106,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2214,Z3561,(R (R Z5487 u87 87) u126 126)⟩,⟨⟨(R u79 Z748 79),(R (R Z7424 u85 85) u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u49 Z2542 49),Z3829,(R Z6103 u82 82)⟩,⟨⟨Z1341,(R Z7743 u108 108),Z1341,Z1341⟩,Z2912,(R (R Z4366 u87 87) u126 126),(R Z6723 u70 70)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6929 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u38 Z1934 38),(R u63 Z3270 63),(R (R Z5154 u78 78) u120 120)⟩,⟨⟨(R u12 Z460 12),Z7162,(R u12 Z460 12),(R u12 Z460 12)⟩,Z2295,Z3651,(R (R Z5576 u90 90) u126 126)⟩,⟨⟨(R Z887 u22 22),Z7599,(R Z887 u22 22),(R Z887 u22 22)⟩,(R u49 Z2606 49),Z3868,(R (R Z6215 u82 82) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z2986 u42 42),(R (R Z4764 u72 72) u78 78),(R Z6761 u82 82)⟩⟩,⟨⟨⟨Z160,(R Z6998 u70 70),Z160,Z160⟩,(R u104 (R (R Z2078 u72 72) u102 102) 104),Z3380,(R (R (R Z5221 u84 84) u87 87) u126 126)⟩,⟨⟨(R Z562 u76 76),(R (R Z7222 u82 82) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u106 Z2375 106),Z3722,(R Z5854 u120 120)⟩,⟨⟨Z978,(R Z7626 u108 108),Z978,Z978⟩,Z2668,(R Z4020 u72 72),Z6555⟩,⟨(R Z1761 u102 102),(R u127 Z3056 127),(R (R Z4811 u72 72) u87 87),Z6810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6846 u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1827,(R u63 Z3127 63),(R Z4894 u72 72)⟩,⟨⟨(R u15 Z308 15),(R Z7056 u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u106 Z2179 106),Z3493,(R (R Z5310 u84 84) u120 120)⟩,⟨⟨Z693,(R (R Z7290 u82 82) u118 118),Z693,Z693⟩,(R u113 Z2526 113),Z3769,(R (R Z6035 u70 70) u82 82)⟩,⟨⟨(R (R Z1286 u90 90) u93 93),(R (R Z7679 u92 92) u108 108),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,(R u63 Z2814 63),(R (R Z4244 u84 84) u120 120),(R Z6679 u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6899 u70 70) u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u38 Z1873 38),(R u63 Z3240 63),(R (R Z5100 u78 78) u87 87)⟩,⟨⟨(R u1 Z421 1),(R Z7112 u92 92),(R u1 Z421 1),(R u1 Z421 1)⟩,Z2235,Z3589,(R (R Z5506 u87 87) u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z7569 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u49 Z2546 49),Z3842,Z6131⟩,⟨⟨(R (R Z1390 u92 92) u95 95),(R Z7762 u108 108),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u49 Z2929 49),(R Z4468 u126 126),Z6735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6972 u70 70) u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u38 Z1944 38),Z3320,(R Z5179 u78 78)⟩,⟨⟨Z512,(R Z7172 u118 118),Z512,Z512⟩,Z2329,Z3680,(R Z5582 u90 90)⟩,⟨⟨Z922,Z7604,Z922,Z922⟩,(R u113 Z2623 113),Z3878,(R Z6231 u82 82)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u106 Z2994 106),(R (R Z4776 u72 72) u84 84),Z6769⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z7011 u70 70) u108 108),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z2083,Z3399,(R (R (R Z5232 u84 84) u90 90) u120 120)⟩,⟨⟨(R u12 Z580 12),(R Z7226 u82 82),(R u12 Z580 12),(R u12 Z580 12)⟩,(R u63 (R u15 Z2420 15) 63),Z3730,Z5864⟩,⟨⟨Z985,(R Z7632 u118 118),Z985,Z985⟩,Z2687,(R (R Z4122 u78 78) u84 84),Z6579⟩,⟨Z1787,Z3071,(R (R Z4816 u72 72) u90 90),Z6815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6858 u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1834,(R u127 Z3164 127),(R (R (R Z5058 u78 78) u84 84) u87 87)⟩,⟨⟨(R u15 Z318 15),Z7097,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R u106 Z2183 106) u108 108),Z3505,(R (R Z5423 u87 87) u90 90)⟩,⟨⟨(R u15 Z730 15),(R Z7333 u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u113 Z2530 113),Z3793,(R Z6067 u70 70)⟩,⟨⟨Z1292,(R (R Z7685 u92 92) u118 118),Z1292,Z1292⟩,(R u127 Z2846 127),(R Z4318 u87 87),Z6691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z6905 u70 70) u82 82) u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1918 u102 102),(R u63 Z3247 63),(R (R Z5110 u78 78) u90 90)⟩,⟨⟨(R u65 Z441 65),(R (R Z7116 u92 92) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z2240 u108 108),Z3632,(R (R Z5528 u90 90) u93 93)⟩,⟨⟨(R u15 Z767 15),(R (R Z7576 u92 92) u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u49 Z2550 49),Z3854,(R Z6151 u108 108)⟩,⟨⟨Z1403,(R Z7788 u108 108),Z1403,Z1403⟩,(R u113 Z2947 113),(R Z4648 u126 126),(R Z6748 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6978 u70 70) u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z2001 u40 40),Z3326,(R (R Z5189 u78 78) u126 126)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7186 u82 82) u118 118),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z2348,Z3686,(R (R Z5586 u90 90) u126 126)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z7609,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u113 Z2634 113),Z3882,Z6411⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u63 Z3024 63),(R (R Z4782 u72 72) u84 84),(R Z6780 u85 85)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7030 u70 70) u108 108),(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z2105 u42 42),Z3437,(R (R Z5248 u84 84) u93 93)⟩,⟨⟨(R u12 Z588 12),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u12 Z588 12),(R u12 Z588 12)⟩,(R u127 (R u79 Z2446 79) 127),Z3739,Z5991⟩,⟨⟨(R Z1048 u22 22),(R (R Z7647 u92 92) u108 108),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R (R Z2698 u84 84) u120 120),(R Z4160 u78 78),(R Z6595 u118 118)⟩,⟨Z1796,Z3087,(R (R (R Z4825 u72 72) u90 90) u126 126),(R Z6821 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6876 u108 108) u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1848,(R Z3199 u30 30),(R (R Z5068 u78 78) u84 84)⟩,⟨⟨Z364,(R Z7102 u108 108),Z364,Z364⟩,Z2189,Z3524,(R (R Z5470 u87 87) u120 120)⟩,⟨⟨(R u15 Z737 15),(R Z7342 u92 92),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u113 Z2537 113),Z3823,(R Z6087 u70 70)⟩,⟨⟨Z1302,(R Z7736 u108 108),Z1302,Z1302⟩,(R Z2880 u40 40),(R Z4348 u87 87),(R Z6711 u118 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6914 u70 70) u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u38 Z1930 38),(R u63 Z3265 63),(R (R (R Z5114 u78 78) u90 90) u126 126)⟩,⟨⟨(R u65 Z450 65),Z7136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u12 Z2260 12),Z3642,(R Z5549 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7592 u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2575 113),Z3861,(R Z6195 u82 82)⟩,⟨⟨(R u12 Z1410 12),(R (R Z7848 u108 108) u118 118),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u113 Z2956 113),(R Z4708 u126 126),(R Z6755 u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6992 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u104 Z2009 104),Z3351,(R (R Z5214 u84 84) u87 87)⟩,⟨⟨(R u79 Z551 79),(R Z7217 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u38 Z2362 38),Z3703,(R Z5780 u120 120)⟩,⟨⟨(R Z969 u87 87),Z7620,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2664,(R (R Z3982 u72 72) u84 84),Z6535⟩,⟨(R Z1736 u42 42),(R u127 Z3045 127),(R (R Z4805 u72 72) u87 87),(R Z6792 u85 85)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7040 u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u106 Z2116 106),Z3456,(R Z5275 u84 84)⟩,⟨⟨(R u15 Z619 15),(R Z7254 u82 82),(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3759,(R Z6009 u108 108)⟩,⟨⟨(R Z1154 u24 24),(R Z7651 u92 92),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2706 49),(R (R Z4180 u78 78) u120 120),Z6615⟩,⟨Z1814,Z3095,(R Z4863 u72 72),(R Z6826 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6843 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1821,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R Z4880 u72 72) u120 120)⟩,⟨⟨Z258,(R (R Z7051 u82 82) u118 118),Z258,Z258⟩,(R u106 Z2170 106),Z3467,(R (R Z5306 u84 84) u126 126)⟩,⟨⟨Z676,(R (R Z7270 u82 82) u118 118),Z676,Z676⟩,(R u49 Z2522 49),Z3764,Z6025⟩,⟨⟨Z1259,(R (R Z7673 u92 92) u108 108),Z1259,Z1259⟩,Z2755,(R Z4215 u84 84),Z6663⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6889 u70 70) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u104 Z1857 104),(R u63 Z3235 63),(R (R (R Z5088 u78 78) u87 87) u90 90)⟩,⟨⟨Z406,(R Z7108 u92 92),Z406,Z406⟩,Z2229,Z3572,(R (R Z5503 u87 87) u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7429 u85 85) u92 92) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u49 Z2543 49),Z3830,Z6117⟩,⟨⟨Z1364,(R Z7757 u118 118),Z1364,Z1364⟩,(R u49 Z2917 49),(R Z4458 u120 120),(R Z6727 u70 70)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6934 u70 70) u85 85) u92 92),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u38 Z1941 38),(R u63 Z3272 63),(R Z5168 u78 78)⟩,⟨⟨(R u12 Z471 12),(R Z7166 u108 108),(R u12 Z471 12),(R u12 Z471 12)⟩,Z2317,Z3661,(R (R Z5578 u90 90) u120 120)⟩,⟨⟨Z888,(R Z7600 u108 108),Z888,Z888⟩,(R u49 Z2610 49),Z3874,(R Z6219 u82 82)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z2989 u42 42),(R (R (R Z4769 u72 72) u84 84) u87 87),(R (R Z6762 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z7001 u70 70),(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z3392,(R (R (R Z5223 u84 84) u90 90) u93 93)⟩,⟨⟨(R u12 Z568 12),(R Z7223 u82 82),(R u12 Z568 12),(R u12 Z568 12)⟩,(R (R (R Z2398 u78 78) u102 102) u126 126),Z3725,(R Z5856 u126 126)⟩,⟨⟨Z979,Z7627,Z979,Z979⟩,Z2670,(R Z4028 u72 72),Z6559⟩,⟨Z1765,(R u127 Z3061 127),(R (R (R Z4812 u72 72) u87 87) u126 126),Z6812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6851 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1828,(R u63 Z3128 63),(R (R Z4895 u72 72) u120 120)⟩,⟨⟨(R u15 Z309 15),Z7065,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u106 Z2180 106),Z3495,(R (R (R Z5311 u84 84) u120 120) u126 126)⟩,⟨⟨(R Z694 u30 30),(R (R Z7292 u82 82) u118 118),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u113 Z2527 113),Z3771,(R Z6039 u70 70)⟩,⟨⟨(R Z1287 u93 93),(R (R (R Z7680 u92 92) u108 108) u118 118),(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R u63 Z2815 63),(R (R Z4250 u84 84) u126 126),(R (R Z6681 u108 108) u118 118)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6900 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1897,(R u63 Z3241 63),(R (R (R Z5101 u78 78) u87 87) u126 126)⟩,⟨⟨(R u1 Z424 1),(R (R Z7113 u92 92) u108 108),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z2236 u108 108),Z3595,(R (R (R Z5507 u87 87) u120 120) u126 126)⟩,⟨⟨(R u15 Z762 15),(R Z7570 u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u49 Z2547 49),Z3847,Z6135⟩,⟨⟨(R (R Z1392 u92 92) u95 95),Z7763,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u49 Z2932 49),Z4574,(R Z6736 u92 92)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6973 u70 70) u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u38 Z1946 38) u40 40),Z3323,(R Z5183 u78 78)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z7176 u82 82) u92 92),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z2330,Z3682,(R (R Z5583 u90 90) u126 126)⟩,⟨⟨Z936,Z7606,Z936,Z936⟩,(R u113 Z2624 113),Z3879,Z6271⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u106 Z3005 106),(R (R Z4779 u72 72) u84 84),Z6776⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z7025 u70 70) u118 118),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z2096,Z3417,(R (R Z5233 u84 84) u90 90)⟩,⟨⟨(R u12 Z581 12),(R (R Z7228 u82 82) u92 92),(R u12 Z581 12),(R u12 Z581 12)⟩,(R u63 (R u15 Z2421 15) 63),Z3733,(R Z5955 u70 70)⟩,⟨⟨Z986,(R Z7643 u92 92),Z986,Z986⟩,(R Z2694 u120 120),(R (R Z4130 u78 78) u87 87),(R Z6583 u108 108)⟩,⟨Z1788,Z3073,(R (R Z4820 u72 72) u90 90),Z6817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6861 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1838,(R (R Z3175 u93 93) u126 126),(R (R (R Z5059 u78 78) u84 84) u90 90)⟩,⟨⟨(R u15 Z320 15),Z7098,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R u106 Z2184 106) u108 108),Z3506,(R (R Z5427 u87 87) u90 90)⟩,⟨⟨(R u15 Z731 15),(R (R Z7338 u92 92) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u113 Z2531 113),Z3794,(R Z6071 u70 70)⟩,⟨⟨Z1296,(R Z7686 u92 92),Z1296,Z1296⟩,(R (R Z2855 u87 87) u120 120),(R Z4320 u87 87),(R Z6695 u118 118)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6907 u70 70) u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1919 u102 102),(R u127 Z3253 127),(R (R Z5111 u78 78) u90 90)⟩,⟨⟨(R u65 Z446 65),(R Z7117 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2241,Z3637,(R (R (R Z5529 u90 90) u93 93) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7588,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2551 49),Z3858,Z6155⟩,⟨⟨(R u12 Z1404 12),(R Z7806 u118 118),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u113 Z2952 113),(R Z4684 u120 120),(R (R Z6749 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6979 u70 70) u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u104 Z2004 104),Z3327,(R (R (R Z5208 u84 84) u87 87) u90 90)⟩,⟨⟨(R u15 Z530 15),(R Z7187 u82 82),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u38 Z2356 38),Z3688,Z5643⟩,⟨⟨(R (R Z965 u84 84) u87 87),Z7611,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,(R u113 Z2635 113),Z3884,Z6412⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u63 Z3025 63),(R (R (R Z4783 u72 72) u84 84) u126 126),(R Z6784 u85 85)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7031 u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z2107 u42 42),Z3451,(R (R (R Z5255 u84 84) u93 93) u120 120)⟩,⟨⟨(R u12 Z590 12),(R (R Z7237 u82 82) u92 92),(R u12 Z590 12),(R u12 Z590 12)⟩,(R u127 (R u79 Z2447 79) 127),Z3741,Z5995⟩,⟨⟨Z1141,(R Z7648 u92 92),Z1141,Z1141⟩,(R (R Z2699 u84 84) u120 120),(R Z4168 u78 78),Z6599⟩,⟨Z1808,Z3091,(R Z4828 u72 72),(R Z6823 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6877 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u104 Z1850 104),(R Z3200 u30 30),(R (R Z5069 u78 78) u84 84)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z7103,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2191,Z3525,(R Z5471 u87 87)⟩,⟨⟨(R u15 Z738 15),Z7359,(R u15 Z738 15),(R u15 Z738 15)⟩,(R u113 Z2538 113),Z3826,(R Z6091 u70 70)⟩,⟨⟨Z1303,Z7738,Z1303,Z1303⟩,(R (R Z2883 u24 24) u40 40),(R Z4352 u87 87),(R Z6715 u70 70)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u38 Z1931 38),(R u63 Z3266 63),(R Z5151 u78 78)⟩,⟨⟨(R u65 Z452 65),Z7144,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u12 Z2261 12),Z3644,(R (R Z5550 u90 90) u126 126)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7593,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z2593 u82 82) u118 118),Z3862,(R Z6199 u82 82)⟩,⟨⟨(R u12 Z1414 12),(R Z7849 u118 118),(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u113 Z2958 113),Z4714,(R Z6756 u82 82)⟩⟩,⟨⟨⟨Z141,(R Z6993 u70 70),Z141,Z141⟩,(R u104 Z2013 104),Z3352,(R (R Z5218 u84 84) u87 87)⟩,⟨⟨(R u79 Z555 79),(R Z7218 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u38 Z2363 38),Z3704,(R Z5783 u120 120)⟩,⟨⟨Z972,Z7622,Z972,Z972⟩,Z2665,(R (R Z3992 u72 72) u87 87),Z6539⟩,⟨(R u106 Z1752 106),(R u127 Z3049 127),(R (R Z4808 u72 72) u87 87),(R Z6806 u92 92)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7041 u82 82) u92 92),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2135,Z3458,(R (R Z5276 u84 84) u126 126)⟩,⟨⟨(R u15 Z621 15),(R (R Z7255 u82 82) u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u49 Z2509 49),Z3760,(R Z6011 u108 108)⟩,⟨⟨Z1235,(R (R Z7655 u92 92) u108 108),Z1235,Z1235⟩,(R u49 Z2707 49),(R (R Z4188 u78 78) u126 126),(R Z6623 u118 118)⟩,⟨Z1815,Z3096,(R (R Z4865 u72 72) u120 120),(R (R Z6827 u92 92) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14470 ok14470)
