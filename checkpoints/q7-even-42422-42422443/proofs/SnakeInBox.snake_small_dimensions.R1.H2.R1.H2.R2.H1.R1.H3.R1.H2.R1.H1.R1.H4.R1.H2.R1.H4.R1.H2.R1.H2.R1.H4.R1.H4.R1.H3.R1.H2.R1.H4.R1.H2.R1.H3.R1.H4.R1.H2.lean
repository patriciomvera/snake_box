import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s35415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 846770192461004842) (lf 57349)) (node (lf 1269903) (lf 109955994976272) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 1117002666804314158) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 1098959680723648520) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 3408249) (lf 882808885621522488) (lf 9597722763)) (node (lf 92487031319406406334308386) (lf 9150287705672744402968) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1098997070428668052) (lf 981894677446475848) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1153058410315284696) (lf 14496366600) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161191059) (lf 107212853051420) (lf 9002902928456405270596) (lf 14161191059)) (node (lf 32439015923739) (lf 981870486713892892) (lf 32439015923739) (lf 32439015923739)) (node (lf 193522637176864) (lf 1062972117002059788) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023663) (lf 909804096717406220) (lf 2023663) (lf 2023663))) (node (node (lf 118757524684948) (lf 878304194132918326) (lf 118757524684948) (lf 118757524684948)) (node (lf 15369609413) (lf 138546786975788) (lf 15369609413) (lf 15369609413)) (node (lf 8255266859) (lf 134155384815672) (lf 8255266859) (lf 8255266859)) (node (lf 3440927) (lf 891794097059708948) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204363) (lf 3359067) (lf 8707746001783609655338) (lf 1204363)) (node (lf 319523) (lf 136347495284752) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 819754095744565300) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 93465468026888) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42332338626565) (lf 3441023) (lf 108857825738808) (lf 42332338626565)) (node (lf 64325255864371) (lf 837753097467314200) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1135020364117442638) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 7748299120674179547148) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516071190675) (lf 4496670764) (lf 1062957271447568452) (lf 99516071190675)) (node (lf 1126002723126591642) (lf 6862999529118679597084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 81370840293396) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 801722100888158228) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 109958679560259) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 900822184887795756) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722662989) (lf 122608834904134) (lf 62129722662989) (lf 62129722662989)) (node (lf 3375405) (lf 9003074038853966594068) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3228003) (lf 97862709346354) (lf 1613957)) (node (lf 58827831877675) (lf 900822184887795728) (lf 58827831877675) (lf 58827831877675)) (node (lf 1687756) (lf 963869283820683316) (lf 1687756) (lf 1687756)) (node (lf 8121147447) (lf 115454224302088) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 117660831105040) (lf 129749620686904) (lf 1140973579)) (node (lf 12685058197) (lf 9297969744653746339864) (lf 12685058197) (lf 12685058197)) (node (lf 16711884953) (lf 14967046207) (lf 16711884953) (lf 16711884953)) (node (lf 68727329235005) (lf 6567806579146423091212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 113262784528428) (lf 1062960569982353482) (lf 1677910023)) (node (lf 16980091067) (lf 8043681221830785957916) (lf 16980091067) (lf 16980091067)) (node (lf 1941733) (lf 93462716678186) (lf 1941733) (lf 1941733)) (node (lf 3260681) (lf 801722101290909716) (lf 3260681) (lf 3260681))) (node (node (lf 85837127537679366701088780) (lf 138551552344176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081294923) (lf 1117005965339246636) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 134155385634932) (lf 7584211047) (lf 7584211047)) (node (lf 3359031) (lf 6174474278) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133315338245) (lf 3375473) (lf 9002893911361545863218) (lf 40133315338245)) (node (lf 1351139265865949226) (lf 1117012562409111568) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14698569875) (lf 9150485882748046737466) (lf 14698569875) (lf 14698569875)) (node (lf 66528440393833) (lf 118760409694216) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784716) (lf 83567380381720) (lf 945859282015502396) (lf 1224996691971784716)) (node (lf 16510279858) (lf 963853890657894424) (lf 16510279858) (lf 16510279858)) (node (lf 9224371956382669815962) (lf 6174531592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 1098955282677432332) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253401) (lf 117660831105070) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 981870488190664732) (lf 1597507) (lf 1597507)) (node (lf 135255904018630) (lf 122610043469874) (lf 135255904018630) (lf 135255904018630)) (node (lf 3195157) (lf 7231970434992514236436) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 85764859985936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 120410416439435) (lf 1116991671687872558) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 945832893064773640) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195205) (lf 1098989367538040870) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3539279) (lf 93464662835242) (lf 548869)) (node (lf 1826959) (lf 119852807585808) (lf 1826959) (lf 1826959)) (node (lf 13758980293) (lf 1117004865827602478) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 107756703236104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 3539321) (lf 103360267518008) (lf 11476787339)) (node (lf 100617462112403) (lf 819738698689380376) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 1135017065582559304) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 129749620588552) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 909834883848290372) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 810733698323693596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 945832893736435724) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 981891933365026870) (lf 1946378259) (lf 1946378259)) (node (lf 47834058006599) (lf 918833285130780716) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 103361072848956) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 9002920916466635718676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3244381) (lf 945849386410852394) (lf 1089541)) (node (lf 1876149) (lf 900818886352863248) (lf 1876149) (lf 1876149)) (node (lf 1504262753983447054) (lf 8043618184630142189620) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16980582645) (lf 846774590507466760) (lf 16980582645) (lf 16980582645))) (node (node (lf 42334217805837) (lf 138551552344099) (lf 111056849027128) (lf 42334217805837)) (node (lf 33538930286613) (lf 963853888912736280) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1117010363386036310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 8707529812508821061644) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925139) (lf 107214463729708) (lf 972892981521170502) (lf 12147925139)) (node (lf 68723570860085) (lf 8043591149838238384156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 122606955348006) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 118757188222996) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 1135019264605519907) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1135009369000722476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 122609103241290) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408175) (lf 118758664650790) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 7305757427780161077298) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 1135009369000722448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026216531) (lf 1135006070466281524) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 129749620293640) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239499) (lf 136347495456784) (lf 7748515319844572790844) (lf 3154239499)) (node (lf 1098981675319574676) (lf 7379535382582227583000) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398278219) (lf 122604941836296) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 801717706465624076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838659603) (lf 7516741676) (lf 1062964968028962898) (lf 5838659603)) (node (lf 12685058205) (lf 7600977378459460927516) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 801722104512135188) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736230924) (lf 83565970915344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979639883) (lf 1117012562409111596) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 129757338239080) (lf 7449927727) (lf 7449927727)) (node (lf 3178809) (lf 891816085010481190) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 945853784457363506) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 1135043453861691408) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443449555) (lf 9298086856935755857978) (lf 16443449555) (lf 16443449555)) (node (lf 70926621122617) (lf 1098986069003108360) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1543675923) (lf 837753098071392280) (lf 1062968271932588092) (lf 1543675923)) (node (lf 66524279136309) (lf 9298140881439586730008) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 134155384815624) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 846753702739410956) (lf 1056879) (lf 1056879))) (node (node (lf 18143619751945) (lf 13087146030) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 1134992876326748188) (lf 680003) (lf 680003)) (node (lf 62129454227529) (lf 1099000916571226162) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375385) (lf 972880883537641492) (lf 3375385) (lf 3375385))) (node (node (lf 270351) (lf 837755296490422288) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 981884780365135918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 1062926485121237000) (lf 7852679251) (lf 7852679251)) (node (lf 3342661) (lf 6980075558) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 972880885014036522) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 98959536537616) (lf 2214830097) (lf 2214830097)) (node (lf 112713566560397) (lf 1135020364117164078) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867109) (lf 801734195516096520) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 891820483057057848) (lf 7453250302387237781643)) (node (lf 837769598330101906) (lf 927825091356885016) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1540295949585891350) (lf 963882477960216652) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8255332443) (lf 1099008059235991560) (lf 8255332443) (lf 8255332443))) (node (node (lf 29139004465171) (lf 981870486713819164) (lf 945863680062013508) (lf 29139004465171)) (node (lf 138001394393267) (lf 918820090991198236) (lf 138001394393267) (lf 138001394393267)) (node (lf 876579) (lf 1004406080929234964) (lf 876579) (lf 876579)) (node (lf 1056889) (lf 1062968268711362572) (lf 1056889) (lf 1056889))) (node (node (lf 3959644179) (lf 927848738104918074) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 98963563118636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 122610043617348) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 118757188763668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1098997067743658026) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 981883680853491728) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040714439) (lf 900818889037381684) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 118759201587208) (lf 16980549861) (lf 16980549861))) (node (node (lf 112710479093899) (lf 4496654352) (lf 1098993765584617528) (lf 112710479093899)) (node (lf 11363716799950966136882) (lf 1134990677302951960) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564384969) (lf 1135026961187209306) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084829) (lf 76969572352012) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12147957909) (lf 107214866432044) (lf 108858631225414) (lf 12147957909)) (node (lf 33538661785629) (lf 819740901605031964) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 122608834625574) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 6567806583544469602324) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 109958679560236) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 122610043732050) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162419) (lf 97860293378086) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 8707709977384637136946) (lf 4765048839)) (node (lf 15704875146) (lf 1135017065582231568) (lf 15704875146) (lf 15704875146)) (node (lf 12470512453668972421186) (lf 963870383332311094) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 909830483788398600) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 138551552344080) (lf 8707746011679214305340) (lf 5301985295)) (node (lf 65424767508519) (lf 900803495874592792) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696388745191374874) (lf 4228317192) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067180221) (lf 882782497342423052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282175639) (lf 136352529055788) (lf 129756868477032) (lf 12282175639)) (node (lf 1135011022429913244) (lf 9150503880653881835548) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 1062972119015325738) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 882786895388934164) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 900803493189845008) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233316286277107722) (lf 1135043453861691436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 76968364179464) (lf 16040911055) (lf 16040911055)) (node (lf 3440955) (lf 103361072824358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3178869) (lf 118759201931314) (lf 1138699)) (node (lf 11142328850567594819598) (lf 6715317487938654404632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400341) (lf 1135009369001164858) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515448) (lf 1098987168514752520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570224147) (lf 981891931351760920) (lf 1098981670956793916) (lf 5570224147)) (node (lf 1405189058262908980) (lf 85764994334748) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389369885) (lf 76970042261516) (lf 8389369885) (lf 8389369885)) (node (lf 14093889000144529899582) (lf 7453367388276404027404) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10330428900450345598996) (lf 138546786975779) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1728707) (lf 102258474074156) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 122609103093816) (lf 1925227) (lf 1925227)) (node (lf 3522841) (lf 9002857866071852417044) (lf 3522841) (lf 3522841))) (node (node (lf 188431) (lf 981870486713761808) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 918836583665713198) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 81367618715656) (lf 8255332403) (lf 8255332403)) (node (lf 3293511) (lf 801734195918815274) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 7453367404769078444074) (lf 1597573)) (node (lf 270353) (lf 112155286683664) (lf 270353) (lf 270353)) (node (lf 15906480269) (lf 1135026961187029038) (lf 15906480269) (lf 15906480269)) (node (lf 13724936103172250681396) (lf 891806189405683720) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 24740957888523) (lf 3506557) (lf 107759119401016) (lf 24740957888523)) (node (lf 1089973376620322962) (lf 1116976278525018136) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748119) (lf 1117004865827897420) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 6936642381429482881036) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331474) (lf 1116978477548462108) (lf 1098997069488488516) (lf 10182836931263069331474)) (node (lf 846779546229620890) (lf 85769423536156) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 1098955282677727244) (lf 2105593) (lf 2105593))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 918834384642424876) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 1062930883168403476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3514795) (lf 846774590507515954) (lf 1155205)) (node (lf 1400875) (lf 900819985864507408) (lf 1400875) (lf 1400875)) (node (lf 13893214409) (lf 9298077846437966217268) (lf 13893214409) (lf 13893214409)) (node (lf 2023543) (lf 103358120001544) (lf 2023543) (lf 2023543))) (node (node (lf 112160656171146) (lf 107214597963792) (lf 134154915053624) (lf 112160656171146)) (node (lf 134702859460787) (lf 7600869289869380583448) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441666201) (lf 14965792806) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926889558109) (lf 76971988271116) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12147925125) (lf 112155286667299) (lf 118760812642378) (lf 12147925125)) (node (lf 11658617006051033448476) (lf 837755300114546716) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7315693637) (lf 14966030374) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 7305676346494193844244) (lf 3383707) (lf 3383707))) (node (node (lf 51129237020685) (lf 1117012562409111587) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564270279) (lf 112157702848556) (lf 14564270279) (lf 14564270279)) (node (lf 138554371817676) (lf 1099000918718709842) (lf 138554371817676) (lf 138554371817676)) (node (lf 3309875) (lf 103358120001574) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 972885283597484082) (lf 13745036271623)) (node (lf 59927477723179) (lf 1135019264605519888) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698602707) (lf 9298276005921082507318) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 103361072824328) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 83565836787736) (lf 972886383780216892) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9298077831044803428376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 122608834625544) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 118756651499532) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 107214597963822) (lf 134148204068956) (lf 12282159239)) (node (lf 1548449) (lf 927827292662120476) (lf 1548449) (lf 1548449)) (node (lf 7986798631) (lf 1004406082942500914) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 81370034929684) (lf 3490065) (lf 3490065))) (node (node (lf 6936696433977169445004) (lf 981868287690473488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113813212455051) (lf 918833285130780718) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 846753699786227720) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309885) (lf 107759119400998) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2885804043) (lf 3309941) (lf 1098976173398655026) (lf 2885804043)) (node (lf 63225878454323) (lf 7600761203478323494936) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443285653) (lf 9150503904843137646664) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554777) (lf 1098989367538040840) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82814444134824463330082835) (lf 1116999920173121560) (lf 972886384317087812) (lf 82814444134824463330082835)) (node (lf 1531963) (lf 900805692213264412) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004418175020449804) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8707745985290935238668) (lf 2105567) (lf 2105567))) (node (node (lf 119307817394325) (lf 900827139937992756) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681079912863791333380) (lf 117653515911212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 14966030392) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 882786897804951572) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 3087368208) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 1135009369000722478) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 945837291111350280) (lf 16846332147) (lf 16846332147)) (node (lf 3260747) (lf 7748434245155675324458) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 882798990016839722) (lf 90117)) (node (lf 1826971) (lf 112155286667280) (lf 1826971) (lf 1826971)) (node (lf 12249052438445024641036) (lf 1135017065582231598) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846315731) (lf 93461307244552) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 3424633) (lf 909830483788398648) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 9297861658262689251352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154513055892) (lf 9150566955237920948296) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905708437720) (lf 129756868476936) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013723795) (lf 107212853067804) (lf 7748542345840383574084) (lf 12013723795)) (node (lf 67623924949035) (lf 85769423519772) (lf 67623924949035) (lf 67623924949035)) (node (lf 23623368736) (lf 1099000914021089292) (lf 23623368736) (lf 23623368736)) (node (lf 2023647) (lf 909804097522712588) (lf 2023647) (lf 2023647))) (node (node (lf 118757994471574) (lf 900827140072210486) (lf 118757994471574) (lf 118757994471574)) (node (lf 13758931077) (lf 819754091852234796) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 1004410481660166204) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 8707754996888236507156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3391835) (lf 9002893906963499352106) (lf 1597579)) (node (lf 352291) (lf 138546786975760) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 7379535397975390371892) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 1062942977795899400) (lf 16712114419) (lf 16712114419))) (node (node (lf 24740957921293) (lf 3473791) (lf 108858631045176) (lf 24740957921293)) (node (lf 33538661834773) (lf 900803493190025240) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164759) (lf 9298276019115222040654) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 972858892767887372) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876947) (lf 13086605356) (lf 1098986069003403332) (lf 10268876947)) (node (lf 1548349) (lf 7379508363183486566428) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 122605479460884) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 81367618863124) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 109964249923656) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 963872580610506796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930637) (lf 1062972120894373958) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 93462246801446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3260771) (lf 97863514652722) (lf 1105927)) (node (lf 32438747488267) (lf 963872580610506768) (lf 32438747488267) (lf 32438747488267)) (node (lf 1687752) (lf 981883682330198068) (lf 1687752) (lf 1687752)) (node (lf 7986896983) (lf 14495973384) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 119859854393360) (lf 134148204068920) (lf 1140973575)) (node (lf 16443220149) (lf 8043600154838469885976) (lf 16443220149) (lf 16443220149)) (node (lf 136903761928345) (lf 14966030399) (lf 136903761928345) (lf 136903761928345)) (node (lf 68726792364093) (lf 765688906225369100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 117660831105068) (lf 1062960569982451786) (lf 3691192343)) (node (lf 103916399665309) (lf 900805694897848348) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 122606955462698) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 6936777493816350752788) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280084) (lf 1135043458626453624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829174317131) (lf 117655261069356) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 14966128732) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 129749620293670) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209157) (lf 3408241) (lf 891810589734125618) (lf 40133852209157)) (node (lf 1351139264859291660) (lf 1135026961187029008) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 133605092909203) (lf 9298059835337991585850) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393785) (lf 107758314094600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1224996691971784712) (lf 107212584632344) (lf 945859282820808764) (lf 1224996691971784712)) (node (lf 135252212596886) (lf 9298122867041077215256) (lf 135252212596886) (lf 135252212596886)) (node (lf 6241869901) (lf 14966030344) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609204256956) (lf 7231970430594467725324) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 13745439023113) (lf 119859854393390) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 9150566931048665137180) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 122607492628530) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 7305757411287486660628) (lf 3277077) (lf 3277077))) (node (node (lf 846764701413179532) (lf 85764994203664) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8634058124478226456770) (lf 1135006070465789998) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200706664) (lf 118756651139080) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227973) (lf 14496366630) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 93465468141610) (lf 155655)) (node (lf 999887088542466190) (lf 7516553232) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906480331) (lf 1135019264605519918) (lf 15906480331) (lf 15906480331)) (node (lf 2007157) (lf 111055640772616) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 3187075) (lf 103361072824376) (lf 11476885643)) (node (lf 102816485367955) (lf 837753097467297816) (lf 102816485367955) (lf 102816485367955)) (node (lf 47834326425623) (lf 9298276015816687157320) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 134148203970568) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 8707773037675025088580) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 819740897712652316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 81368088772628) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 945832894541742092) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378251) (lf 107214598438966) (lf 1946378251) (lf 1946378251)) (node (lf 56630687899719) (lf 927840484519739436) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 122608163815484) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 945837291782946836) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3277149) (lf 945849387216158762) (lf 872488965)) (node (lf 15302295684) (lf 918833285130780688) (lf 15302295684) (lf 15302295684)) (node (lf 13893198023) (lf 837768494254080052) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028021) (lf 882803388063301640) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000833945388945089052676) (lf 107212584452112) (lf 1062960569982206008) (lf 81000833945388945089052676)) (node (lf 64325524332597) (lf 981868287690653720) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 1135024762163953750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 9002677717688710758412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339658901) (lf 107214597963820) (lf 118760544108614) (lf 99516339658901)) (node (lf 33539064438813) (lf 810733702350274588) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 122607492284454) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 81370840088596) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 918844280247222316) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 122609103339594) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457327) (lf 93464662720550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 972880885550907442) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 918844280247222288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618214931) (lf 837769593765707830) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 134148203675656) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 136352529055760) (lf 972885284268572732) (lf 5301723147)) (node (lf 1499191) (lf 7527109335172172431384) (lf 1499191) (lf 1499191)) (node (lf 51133398278171) (lf 122605478772744) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 8707664920497642422284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 13087146028) (lf 14496366684) (lf 5838921751)) (node (lf 16980091061) (lf 7896125283639350624284) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 122610043404330) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 8707664924895688933396) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 810731499300257808) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 1135026961187029036) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 134155384815720) (lf 7449731119) (lf 7449731119)) (node (lf 3211577) (lf 945859281344233510) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740205143286557491204) (lf 3506545) (lf 945853785262669874) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 702645107706527768) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564352149) (lf 963872582355566650) (lf 14564352149) (lf 14564352149)) (node (lf 66528306077753) (lf 118760543928328) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 1098997068951617596) (lf 1812111379)) (node (lf 66524279136281) (lf 1116976278525575192) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 1004384090159480844) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 8707709956493916209164) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 136347495284771) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 9298275991627431346204) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 122608163455032) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 846758099980615700) (lf 3424537) (lf 3424537))) (node (node (lf 516129) (lf 900805692213133328) (lf 516129) (lf 516129)) (node (lf 8634058124478159274122) (lf 100063074762798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1098955282677071880) (lf 7852679219) (lf 7852679219)) (node (lf 3162439) (lf 129749620588582) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 846770194608521258) (lf 1106053)) (node (lf 270365) (lf 100059182383120) (lf 270365) (lf 270365)) (node (lf 130305886871693) (lf 1135024762163740718) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 93462246801416) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155085) (lf 3416479) (lf 909834881834975288) (lf 1155085)) (node (lf 1089973376620331187) (lf 963853888912719896) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1540295949585793046) (lf 9298122895628379537484) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8255332411) (lf 666609713215078412) (lf 8255332411) (lf 8255332411))) (node (node (lf 15944596496389) (lf 981891931620196380) (lf 118760409890884) (lf 15944596496389)) (node (lf 103916399583387) (lf 927827290380156956) (lf 103916399583387) (lf 103916399583387)) (node (lf 942147) (lf 1004410478975811604) (lf 942147) (lf 942147)) (node (lf 1056881) (lf 1098997065730392076) (lf 1056881) (lf 1056881))) (node (node (lf 3959644171) (lf 963877535123947578) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 1116991671687872556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 122608700588100) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 1062968269248233492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 93465468436522) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 98963563118608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 9298059832039456702516) (lf 13893165199) (lf 13893165199)) (node (lf 139104664461493) (lf 97862709297160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112710479093893) (lf 13086588944) (lf 14496268344) (lf 112710479093893)) (node (lf 11363716799950966136852) (lf 6862999526919656341528) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711885015) (lf 9298276025712291807322) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019293) (lf 846753699786440716) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99516339626117) (lf 109955994976291) (lf 1062958370959196230) (lf 99516339626117)) (node (lf 68723570810925) (lf 9297978754052024352796) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 122609103093798) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 765693304271880212) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521685) (lf 117660831318102) (lf 51129505521685) (lf 51129505521685)) (node (lf 57729259970569) (lf 1117002666804314156) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 122609640112210) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195187) (lf 882803388063301670) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 128655344099466) (lf 963882476215304208) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470404365078690807826) (lf 9298140897932261146678) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 945859281344233480) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 702645107102547992) (lf 9002893916859104002108) (lf 13892706443)) (node (lf 65424767508503) (lf 8043699234030272217112) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696388745191309338) (lf 14965735432) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224719085) (lf 891789696731381772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429659287) (lf 138546786959395) (lf 134154915053672) (lf 14429659287)) (node (lf 516155) (lf 9298077833243826683932) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 1099000916034355242) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 909808493555810324) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 918817891967762448) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291233317385788735498) (lf 819754091852234798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877774) (lf 765688905285599240) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506491) (lf 909834881834975270) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3195253) (lf 118759202029618) (lf 1812045835)) (node (lf 1466419) (lf 6862891440528599253016) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 9298276008120105762874) (lf 16443449541) (lf 16443449541)) (node (lf 13872496543863466164280) (lf 945866977925742600) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422773267) (lf 83570400190488) (lf 1062952873401057340) (lf 3422773267)) (node (lf 11511308765289750364184) (lf 810733698323677212) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492372788972978204) (lf 122604942196748) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105595) (lf 972885281047347212) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598984) (lf 138546787147822) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613893) (lf 109955994992684) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 122609640030264) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 7305793440084505690132) (lf 3375389) (lf 3375389))) (node (node (lf 516111) (lf 85769423388688) (lf 516111) (lf 516111)) (node (lf 42336231399437) (lf 981886979388424238) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 846758097832804360) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 6936777505910978658346) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 972885283060613162) (lf 1138823)) (node (lf 10805813401) (lf 113254932529168) (lf 10805813401) (lf 10805813401)) (node (lf 130305886822541) (lf 136347495825454) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724918087124272316468) (lf 945849385739436040) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42333143932939) (lf 3359103) (lf 1062957271447273528) (lf 42333143932939)) (node (lf 1482805) (lf 1134990677302935576) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1135019264605814860) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836929063844724740) (lf 1116999920441557020) (lf 107759119597636) (lf 10182836929063844724740)) (node (lf 1126003273486450858) (lf 1116978477548290076) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 122610043224084) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1062926485121990668) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 918844288233209928) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 100063074762796) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930667) (lf 1004413780866187334) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260715) (lf 1098959680724238356) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 882803388063350834) (lf 13221601413)) (node (lf 32438747504683) (lf 100063074762768) (lf 32438747504683) (lf 32438747504683)) (node (lf 13826097352) (lf 8043708256622689763380) (lf 13826097352) (lf 13826097352)) (node (lf 8121147507) (lf 107756703383560) (lf 8121147507) (lf 8121147507))) (node (node (lf 918820095354028164) (lf 107214866432016) (lf 6980075576) (lf 918820095354028164)) (node (lf 12148170901) (lf 8043591147639215128600) (lf 12148170901) (lf 12148170901)) (node (lf 136903762043033) (lf 122608700391487) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926889492573) (lf 76972793577484) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6641530511650192507012) (lf 112155286855724) (lf 1062968272872112202) (lf 6641530511650192507012)) (node (lf 95509714816837451367415836) (lf 9150422815860589019164) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564549) (lf 14966128678) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 972870987932844052) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 1117012567442522202) (lf 51131384569877) (lf 51131384569877)) (node (lf 14564270277) (lf 1117004865827602476) (lf 14564270277) (lf 14564270277)) (node (lf 138554371768524) (lf 14967046236) (lf 138554371768524) (lf 138554371768524)) (node (lf 3326259) (lf 107756703383590) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133315338247) (lf 3342701) (lf 882803389674061874) (lf 40133315338247)) (node (lf 59926403964941) (lf 1117005965339246608) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 7896107285733515526202) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1062952873400696840) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 83567380365336) (lf 891816087292264508) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 927825093638864920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999919527894007962) (lf 122609103093768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445872513900345131196) (lf 76971988418572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642887) (lf 107214866432046) (lf 1099008059235991644) (lf 14429642887)) (node (lf 2105533) (lf 8043744272225569259548) (lf 2105533) (lf 2105533)) (node (lf 6912794663) (lf 1004410480989077554) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 81370840236052) (lf 3522833) (lf 3522833))) (node (node (lf 720662262378037388) (lf 83570400100368) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314784459) (lf 927840484519739438) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 882782497342062600) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3350935) (lf 1062957271447273510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885902347) (lf 3342709) (lf 1062947375842918450) (lf 2885902347)) (node (lf 32439284424723) (lf 7895909108658213191704) (lf 32439284424723) (lf 32439284424723)) (node (lf 134154915823812) (lf 9298077857433082495048) (lf 134154915823812) (lf 134154915823812)) (node (lf 141303956283609) (lf 115454895603720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 891820484533469252) (lf 10134659219)) (node (lf 33539064487979) (lf 918820090991181852) (lf 33539064487979) (lf 33539064487979)) (node (lf 23623368796) (lf 122610043158540) (lf 23623368796) (lf 23623368796)) (node (lf 2056439) (lf 9002893890470824935436) (lf 2056439) (lf 2056439))) (node (node (lf 87971199107220) (lf 981891933230809140) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 119852807602220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960523) (lf 14966128696) (lf 7449960523) (lf 7449960523)) (node (lf 3490077) (lf 8707745989688981749780) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 98959536521232) (lf 1319055) (lf 1319055)) (node (lf 59929625468997) (lf 927851479636181038) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662547) (lf 81370034634760) (lf 16443662547) (lf 16443662547)) (node (lf 3293515) (lf 801734198334734378) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 909820588183715882) (lf 155653)) (node (lf 1237135) (lf 113254932512784) (lf 1237135) (lf 1237135)) (node (lf 12249124504285601153036) (lf 981896874993221678) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315699) (lf 3758407688) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 3449251) (lf 945859281344233528) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 83565971079192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134154915709076) (lf 9298140907827865796680) (lf 134154915709076) (lf 134154915709076)) (node (lf 140754200477912) (lf 134154915053576) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 972888583340376132) (lf 14161207443)) (node (lf 67623924883483) (lf 1116978477548273692) (lf 67623924883483) (lf 67623924883483)) (node (lf 843877) (lf 122605478920212) (lf 843877) (lf 843877)) (node (lf 1153058960071049438) (lf 8707773006888699510796) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 118757994471572) (lf 927848737836482614) (lf 118757994471572) (lf 118757994471572)) (node (lf 8412634141899923931268) (lf 837768490630152236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1004418178241675324) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 972888580119150612) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3440987) (lf 891806190882308138) (lf 1597587)) (node (lf 417827) (lf 819754091852234768) (lf 417827) (lf 417827)) (node (lf 61028197523471) (lf 7527109350565335220276) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549875) (lf 1098971775351734280) (lf 16980549875) (lf 16980549875))) (node (node (lf 42333143965709) (lf 3506559) (lf 1062958370958917688) (lf 42333143965709)) (node (lf 64325524299827) (lf 918817891967942680) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 981902374027870294) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 666609716838957068) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626131) (lf 98959536521251) (lf 9003074065242245660740) (lf 99516339626131)) (node (lf 33539064504365) (lf 7527082315773431414812) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 1062972117538930708) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 846758097832951828) (lf 3252619) (lf 3252619))) (node (node (lf 14698111115) (lf 1135017070347386952) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 102262098051116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 1004418179181199434) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 882798990016725030) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1062947375842525234) (lf 1006706695)) (node (lf 58827831894059) (lf 102262098051088) (lf 58827831894059) (lf 58827831894059)) (node (lf 1671368) (lf 9298140896832749518900) (lf 1671368) (lf 1671368)) (node (lf 7986896951) (lf 6174474248) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 13087146000) (lf 1099008059235991608) (lf 3154255887)) (node (lf 134702859460757) (lf 819738702581776408) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117012018962432152) (lf 14966128703) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852675792889672658419804) (lf 801717703244398604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 119859854393388) (lf 118761349513298) (lf 5838675991)) (node (lf 139100906021045) (lf 9150485866255372320796) (lf 139100906021045) (lf 139100906021045)) (node (lf 2007269) (lf 1004410480452206634) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 7231925398996240449556) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 702645106632753168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979623499) (lf 1135024762163740716) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210991) (lf 129757338239068) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 134148203675686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 7748542335944778924082) (lf 40133852274697)) (node (lf 1351139265865949196) (lf 136347495825424) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8929206034056095482002) (lf 918836586081779770) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 107759119400968) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971768328) (lf 878301993096364056) (lf 118759873019964) (lf 1224996691971768328)) (node (lf 16510279830) (lf 981868289167409176) (lf 16510279830) (lf 16510279830)) (node (lf 8389369947) (lf 14966128648) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 972880883000770572) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301653) (lf 7516569635) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 62129454243913) (lf 122607492726834) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293461) (lf 7453331363877431509012) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 810733698323546128) (lf 270363) (lf 270363)) (node (lf 8043708269824413548682) (lf 900819985864507438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 76971988058120) (lf 1990771) (lf 1990771)) (node (lf 3260741) (lf 129756868476966) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 1062942977796014122) (lf 155659)) (node (lf 1318945) (lf 136347495268368) (lf 1318945) (lf 1318945)) (node (lf 13758980237) (lf 981897974504865838) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867123) (lf 14495825928) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 3219847) (lf 1062952873400696888) (lf 13624369291)) (node (lf 133603213615283) (lf 900803493190008856) (lf 133603213615283) (lf 133603213615283)) (node (lf 1540295949585891398) (lf 8043708269816829296716) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8389615707) (lf 129749620686856) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 927848736091652124) (lf 9002920942854914785348) (lf 1220629)) (node (lf 103916399648939) (lf 837755296490569756) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 122605479067668) (lf 942183) (lf 942183)) (node (lf 1056893) (lf 118756651794444) (lf 1056893) (lf 1056893))) (node (node (lf 3959660571) (lf 1135014320695902262) (lf 3959660571) (lf 3959660571)) (node (lf 47833655336967) (lf 963869282075574316) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 1004413780731969604) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 9002956945263654748180) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 118758665060394) (lf 1409359877)) (node (lf 56628540137479) (lf 927840484519739408) (lf 56628540137479) (lf 56628540137479)) (node (lf 16040714443) (lf 9297996781644673400884) (lf 16040714443) (lf 16040714443)) (node (lf 16712114405) (lf 891810587452260360) (lf 16712114405) (lf 16712114405))) (node (node (lf 81000834017446539126980612) (lf 107212852920336) (lf 1098989367538040888) (lf 81000834017446539126980612)) (node (lf 64325255864341) (lf 83570400280600) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 9298276023513268551766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 765688905285812236) (lf 2072701) (lf 2072701))) (node (node (lf 10537345173) (lf 102258474057763) (lf 118760544206918) (lf 10537345173)) (node (lf 68723570860077) (lf 9297969746852769595420) (lf 68723570860077) (lf 68723570860077)) (node (lf 1089999768121016514) (lf 14965735462) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3318163) (lf 1062930883167961108) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 963883583041880142) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 963880277192015916) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 1062972121162809418) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506479) (lf 93465468026918) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3260777) (lf 846774592655032370) (lf 2617368583)) (node (lf 12483649674) (lf 109958679560208) (lf 12483649674) (lf 12483649674)) (node (lf 63227757748243) (lf 9297996782744185028662) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 882808885621522440) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154239495) (lf 138546786885648) (lf 882808887232200764) (lf 3154239495)) (node (lf 31339772796967) (lf 837753101091291160) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 14965587976) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 9002812825677532119052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893331) (lf 136347495268387) (lf 129756868477020) (lf 10268893331)) (node (lf 16980091037) (lf 8043699236229295472668) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 122606955757610) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 9002812830075578630164) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 819738698689216528) (lf 103914386186389) (lf 103914386186389)) (node (lf 99739700883462732043010058) (lf 136347495825452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 1099008066416705644) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359035) (lf 118759872757798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143287027277830) (lf 3539313) (lf 8707809056576439468082) (lf 9740205143287027277830)) (node (lf 11142328850567594852390) (lf 702645107840745496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400389) (lf 9298140900131284402234) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259515496) (lf 108857825738760) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422724115) (lf 900827138058944536) (lf 103361073086524) (lf 3422724115)) (node (lf 66524279119897) (lf 1134990677303492632) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369933) (lf 122604942049292) (lf 8389369933) (lf 8389369933)) (node (lf 1007727) (lf 9002857861673805905932) (lf 1007727) (lf 1007727))) (node (node (lf 31338296188937) (lf 136347495456814) (lf 31338296188937) (lf 31338296188937)) (node (lf 1630403) (lf 98959536537644) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 122608700391480) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473689) (lf 846758100785922068) (lf 3473689) (lf 3473689))) (node (node (lf 221207) (lf 918820090991050768) (lf 221207) (lf 221207)) (node (lf 1679437) (lf 1116992771199516718) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 81366410756104) (lf 7986896947) (lf 7986896947)) (node (lf 3211591) (lf 134148203970598) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 846770195413827626) (lf 1138821)) (node (lf 2214797329) (lf 102258474074128) (lf 2214797329) (lf 2214797329)) (node (lf 15906480325) (lf 119854284357678) (lf 15906480325) (lf 15906480325)) (node (lf 13724936103172250681444) (lf 846770192460890120) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559947) (lf 3441021) (lf 118760409694264) (lf 15944059559947)) (node (lf 1089971177462849682) (lf 981868287690637336) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441748167) (lf 9150566957436944203852) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255266907) (lf 6567707499954620760076) (lf 8255266907) (lf 8255266907))) (node (node (lf 29139004497941) (lf 107212853608476) (lf 118760409989188) (lf 29139004497941)) (node (lf 138001394393259) (lf 963856087935991836) (lf 138001394393259) (lf 138001394393259)) (node (lf 942115) (lf 1004411578487455764) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 76972794019852) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 1135006070465789996) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 122608700686404) (lf 15772246187) (lf 15772246187)) (node (lf 3162411) (lf 1098997066267262996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1062942977796309034) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1116991671687872528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714383) (lf 8043699249423435006004) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 97863514603528) (lf 16980549813) (lf 16980549813))) (node (node (lf 85771370446980) (lf 13086605328) (lf 14496366648) (lf 85771370446980)) (node (lf 12685058227) (lf 7379508360984463310872) (lf 12685058227) (lf 12685058227)) (node (lf 14564384921) (lf 1135043453861691504) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019261) (lf 882782497342275596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312389) (lf 109955995164716) (lf 1098987168515031110) (lf 10537312389)) (node (lf 68723570810909) (lf 7379535384781250838556) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 122609640030246) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 6936741465019331723284) (lf 3449251) (lf 3449251))) (node (node (lf 51129505521677) (lf 1135024766928781398) (lf 51129505521677) (lf 51129505521677)) (node (lf 13490512069) (lf 1135017065582231596) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 122609640210514) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227955) (lf 1062947375842476070) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 7305793456577180106802) (lf 13355901063)) (node (lf 128655344099466) (lf 112157702848528) (lf 128655344099466) (lf 128655344099466)) (node (lf 12470512451469747699730) (lf 1116992771199991862) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 118759872757768) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 702645109250031640) (lf 7453376421863937851452) (lf 13892706439)) (node (lf 30239992635415) (lf 918817894384107544) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 122608163454984) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 909804095509299212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159251) (lf 138546787147820) (lf 1099008065946943596) (lf 12282159251)) (node (lf 516151) (lf 7896134290838605381660) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 97860763189298) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 945837291111645204) (lf 3440913) (lf 3440913))) (node (node (lf 103914654638221) (lf 927825091356721168) (lf 103914654638221) (lf 103914654638221)) (node (lf 120410416455883) (lf 837768490630152238) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 801717702841434120) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522875) (lf 118760409694246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3228021) (lf 97863514947634) (lf 2885787659)) (node (lf 32439284441139) (lf 7379400274593406222360) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564237461) (lf 8043699260418551283784) (lf 14564237461) (lf 14564237461)) (node (lf 13872528070710259417144) (lf 111056849027080) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570256915) (lf 83570400452632) (lf 1098981670956892220) (lf 5570256915)) (node (lf 1405189058262908952) (lf 819740897712635932) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827035) (lf 1004410478438940684) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 882782498953134092) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345582600) (lf 138551552344110) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11953940561512800755778) (lf 112155286683692) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8255283307) (lf 14496030776) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850932691550222) (lf 1116978477548142608) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 59929625469003) (lf 102262098051118) (lf 59929625469003) (lf 59929625469003)) (node (lf 111830139851395719213236274) (lf 882786895388639240) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3195211) (lf 7231925411090868355114) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 882798991627550762) (lf 1204359)) (node (lf 1319069) (lf 117653515911184) (lf 1319069) (lf 1319069)) (node (lf 1062962225558880396) (lf 138546787516462) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936101522781798452) (lf 118758664650760) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944059559941) (lf 3383707) (lf 1098986069003108408) (lf 15944059559941)) (node (lf 33538930286643) (lf 810731499300438040) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 9298276018015710412876) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 7305577262904345001996) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 1135014318951071772) (lf 1062957271447470148) (lf 10182836931262867980292)) (node (lf 1126003273486450842) (lf 1134992876326207516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 81370034987028) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 1098955282677825548) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 981894683016511560) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 1116992771199516716) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712109) (lf 1004418178912763974) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309867) (lf 1062930883168501780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3162467) (lf 909824986230226994) (lf 1220741)) (node (lf 25841543503883) (lf 1116992771199516688) (lf 25841543503883) (lf 25841543503883)) (node (lf 13826097352) (lf 927840486801653812) (lf 13826097352) (lf 13826097352)) (node (lf 8121147495) (lf 108856349229064) (lf 8121147495) (lf 8121147495))) (node (node (lf 112160656171140) (lf 109964249595920) (lf 129749620588600) (lf 112160656171140)) (node (lf 16443154611) (lf 810731503327019032) (lf 16443154611) (lf 16443154611)) (node (lf 16711885001) (lf 122609103093823) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 1062926485121449996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 112163272884268) (lf 1098997069891141706) (lf 1237015)) (node (lf 12685107381) (lf 9297996768450533867548) (lf 12685107381) (lf 12685107381)) (node (lf 16443613413) (lf 129757338239014) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 765693306687799316) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 1135026965952036954) (lf 51131384569869) (lf 51131384569869)) (node (lf 118760746303684) (lf 963883575726948396) (lf 118760746303684) (lf 118760746303684)) (node (lf 1957999) (lf 14967046248) (lf 1957999) (lf 1957999)) (node (lf 3375413) (lf 108856349229094) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 882803390479368242) (lf 40133852209159)) (node (lf 59927477723149) (lf 1135020364117164048) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 8043681238323460374586) (lf 14430134419) (lf 14430134419)) (node (lf 9150697582724241866934) (lf 1098981670956531720) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 107212584615960) (lf 909830484996472892) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 9150512885654113337368) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331868826) (lf 122609640030216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975676) (lf 76972793724940) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429905047) (lf 109955995164718) (lf 1099008059235991656) (lf 14429905047)) (node (lf 2105505) (lf 963856089681149980) (lf 2105505) (lf 2105505)) (node (lf 16040911047) (lf 1004413779524010034) (lf 16040911047) (lf 16040911047)) (node (lf 3522835) (lf 1062930883168108564) (lf 3522835) (lf 3522835))) (node (node (lf 846764701413228692) (lf 1116976278524854288) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 120410282221707) (lf 981883680853491758) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657386792662171752) (lf 891789696731021320) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3547567) (lf 1098986069003108390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033385995) (lf 3252619) (lf 1098976173398753330) (lf 5033385995)) (node (lf 63225878470707) (lf 8043483061248158040088) (lf 63225878470707) (lf 63225878470707)) (node (lf 118761350267028) (lf 8043708267617806041160) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153058410315284696) (lf 1062964968028782600) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 85764860043292) (lf 891820485338775620) (lf 10403094675)) (node (lf 33539064422427) (lf 927827290380140572) (lf 33539064422427) (lf 33539064422427)) (node (lf 23623073824) (lf 122604942491660) (lf 23623073824) (lf 23623073824)) (node (lf 2056431) (lf 891789699013197836) (lf 2056431) (lf 2056431))) (node (node (lf 972865490711134356) (lf 98963563118627) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953940561512599404548) (lf 7516569644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 129757338239032) (lf 7449960491) (lf 7449960491)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 100059182366736) (lf 1826977) (lf 1826977)) (node (lf 51132458639373) (lf 981894675969933358) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 81370839941128) (lf 16443662515) (lf 16443662515)) (node (lf 3342667) (lf 801734199140040746) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 118758664765482) (lf 286725)) (node (lf 1826967) (lf 117653515894800) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601103884) (lf 112157702848558) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16309182643) (lf 103358119854088) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 3506553) (lf 118759872757816) (lf 13624254603)) (node (lf 102816619602099) (lf 810731499300421656) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 1117002666804641864) (lf 1761367) (lf 1761367)) (node (lf 140754200461528) (lf 6980075528) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 909834883042984004) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 1134992876326191132) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 1004396185324437524) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 9002920912068589207564) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 963877534855512118) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 900818886352863276) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 118759872782396) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 909808494763917332) (lf 3522847) (lf 3522847)))) (node (node (node (lf 873778601320824964) (lf 3539291) (lf 891806191687614506) (lf 873778601320824964)) (node (lf 1482885) (lf 837768490630152208) (lf 1482885) (lf 1482885)) (node (lf 1504262753983479822) (lf 7600896326860307644468) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104664576181) (lf 97860293378056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42334217707533) (lf 3539327) (lf 118760812396600) (lf 42334217707533)) (node (lf 64324987412501) (lf 927825091356901400) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 9298140915524447191126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 666609717644263436) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 98960543219756) (lf 972888583474593862) (lf 10537312403)) (node (lf 33539064504349) (lf 7600869292068403839004) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 882786895388786708) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 1116994970222805036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 122610043666506) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 891806189405683750) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1098976173398360114) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 1116994970222805008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1116991671688364084) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 6979780616) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301739535) (lf 136347495194640) (lf 7305793462074738245692) (lf 5301739535)) (node (lf 16443154581) (lf 9297978751853001097240) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 129757338239039) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 7231925394598193938444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175955) (lf 7516553251) (lf 115455700992082) (lf 3691175955)) (node (lf 139100906021021) (lf 9298059818845317169180) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 1004411579963850794) (lf 1876165) (lf 1876165)) (node (lf 3178765) (lf 801722103706828820) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663780156267462668) (lf 83565836697616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 58829040082955) (lf 119854284357676) (lf 58829040082955) (lf 58829040082955)) (node (lf 7449960527) (lf 134155384815708) (lf 7449960527) (lf 7449960527)) (node (lf 3522871) (lf 882808885621522470) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9002920932959310135346) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 138546787516432) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352197) (lf 9298077849736501100602) (lf 14564352197) (lf 14564352197)) (node (lf 70926621122665) (lf 1062957271447273480) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 837753097467224088) (lf 118759873118268) (lf 1204243)) (node (lf 31339772813337) (lf 9150566928849641881624) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 129757338238984) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 846753701934104588) (lf 1056887) (lf 1056887))) (node (node (lf 31337759301641) (lf 7516741678) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 1116978477548830748) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 1062972119552196658) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 7748479269057321205780) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 819740897712504848) (lf 270359) (lf 270359)) (node (lf 8634004080183119200394) (lf 963870381587218478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986913395) (lf 76972793364488) (lf 7986913395) (lf 7986913395)) (node (lf 3293509) (lf 134154915053606) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3227987) (lf 1098971775351849002) (lf 286739)) (node (lf 2214830105) (lf 138546786959376) (lf 2214830105) (lf 2214830105)) (node (lf 130305886871749) (lf 1117005965339246638) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329415221) (lf 6174326792) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624500363) (lf 3375485) (lf 1098981670956531768) (lf 13624500363)) (node (lf 102816619585683) (lf 918817891967926296) (lf 102816619585683) (lf 102816619585683)) (node (lf 1540278906820018198) (lf 8043744298613848326220) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8389615675) (lf 134148204068872) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496403) (lf 963877533110681628) (lf 972892981386952772) (lf 15944596496403)) (node (lf 103916399648923) (lf 900805692213280796) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 846758098034458644) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 118756651892748) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 900827140340645946) (lf 6107144219) (lf 6107144219)) (node (lf 56630687883271) (lf 981883680853491756) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 118757188665364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 118758665158698) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 963869282075574288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893197967) (lf 8043681235024925491252) (lf 13893197967) (lf 13893197967)) (node (lf 16712114357) (lf 909824986230177800) (lf 16712114357) (lf 16712114357))) (node (node (lf 81000834017453136196747268) (lf 2953076752) (lf 118761349333048) (lf 81000834017453136196747268)) (node (lf 64325524299797) (lf 1116976278525034520) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 1117012562409291866) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 801717702841647116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876933) (lf 102259078152236) (lf 1062968272603676742) (lf 10268876933)) (node (lf 68723570860061) (lf 6863008536317934354460) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 122608700391462) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 1098959680723795988) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 981894675969933356) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824868412175078228012) (lf 1099000918181838922) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3522863) (lf 1098971775351734310) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 846774593460338738) (lf 4764917767)) (node (lf 15704998059) (lf 1117002666804314128) (lf 15704998059) (lf 15704998059)) (node (lf 63228026183699) (lf 918834387058524214) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 891816085010481160) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723143) (lf 138546787147792) (lf 882808888037507132) (lf 5301723143)) (node (lf 31339772698647) (lf 9297996766251510611992) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 122607492284424) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245805) (lf 846753699786588172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893319) (lf 136347495456812) (lf 134154915053660) (lf 10268893319)) (node (lf 139100905971869) (lf 918820093407363100) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047274567) (lf 122606955855914) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 846758097833099284) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 837753097467133968) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291179273090748661770) (lf 138546787516460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 666609712007053320) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 103360267517990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143287027277828) (lf 3424627) (lf 9002956961756329164850) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 6641530511643681980440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 1116994970223247418) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 1062958370958917640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570207763) (lf 963877532842246168) (lf 1062952873400959036) (lf 5570207763)) (node (lf 1405154423445291032) (lf 9298275989428408090648) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6241755165) (lf 1004400582834143244) (lf 6241755165) (lf 6241755165)) (node (lf 974959) (lf 7305793435686459179020) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 136352529055790) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663171) (lf 100059182383148) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 122608834625592) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490073) (lf 8707709960891962720276) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 963856087935844368) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 1135007169977434158) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332435) (lf 801722100888010760) (lf 8255332435) (lf 8255332435)) (node (lf 3260743) (lf 1099008059235991590) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7305793452179133595690) (lf 1204357)) (node (lf 270361) (lf 109955994992656) (lf 270361) (lf 270361)) (node (lf 13758931085) (lf 1117012562409111598) (lf 13758931085) (lf 13758931085)) (node (lf 112434676557187077582389300) (lf 882798990016725000) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 24740152582155) (lf 3473789) (lf 107758314094648) (lf 24740152582155)) (node (lf 1089973376486105234) (lf 83570400264216) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804250415315) (lf 9298140910026889052236) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255135803) (lf 666609714423037964) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 1116978477548199964) (lf 1062968272469459012) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 981870486713909276) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1004413777510744084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 1062926485121892364) (lf 2105597) (lf 2105597))) (node (node (lf 10537361555) (lf 107214866874426) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 900819985864507436) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 1062972120760156228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195179) (lf 81370840530964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1098971775352242218) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1135006070465789968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092016033906830) (lf 918833287546896436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 1098976173398310920) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112159649513604) (lf 107214463729680) (lf 129756868476984) (lf 112159649513604)) (node (lf 103915996995733) (lf 7527082313574408159256) (lf 103915996995733) (lf 103915996995733)) (node (lf 136903762043081) (lf 122605479125012) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926889558125) (lf 909804095509151756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147990677) (lf 109964249595948) (lf 118760812544074) (lf 12147990677)) (node (lf 68723570745373) (lf 7896044218846057807900) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 14967046182) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 7231889370199221420052) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 119859854573658) (lf 33537050976269) (lf 33537050976269)) (node (lf 119310502125765) (lf 963882476215304236) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307833233612) (lf 1062972121699680338) (lf 130307833233612) (lf 130307833233612)) (node (lf 3277107) (lf 1098976173398310950) (lf 3277107) (lf 3277107)))) (node (node (node (lf 108861718642823) (lf 3260781) (lf 7453367409167124955186) (lf 108861718642823)) (node (lf 33538124898317) (lf 1117004865827602448) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668770955282) (lf 1135007169977909302) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 103360267517960) (lf 16577781975) (lf 16577781975))) (node (node (lf 113259295359110) (lf 878287699444989976) (lf 7748524327043827548220) (lf 113259295359110)) (node (lf 65424633258023) (lf 9150503878454858579992) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 122608700391432) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527037) (lf 945832893065134092) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642899) (lf 107214463729710) (lf 129749620686940) (lf 14429642899)) (node (lf 516143) (lf 8043708243428550230044) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 122607492333618) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 118757188370452) (lf 3457297) (lf 3457297))) (node (node (lf 103914386137229) (lf 963853888912556048) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509478091) (lf 900818886352863278) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084186217) (lf 76969572139016) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277117) (lf 107758314094630) (lf 3277117) (lf 3277117)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 1062947375842820146) (lf 5033271307)) (node (lf 63225610018867) (lf 7526974227183351070744) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443449493) (lf 918844282663174216) (lf 16443449493) (lf 16443449493)) (node (lf 13872528070710125199416) (lf 1062960569982205960) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570453523) (lf 107212585173016) (lf 7453376426261984362564) (lf 5570453523)) (node (lf 1405189058262892568) (lf 837755296490553372) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 882782499758440460) (lf 2105583) (lf 2105583))) (node (node (lf 119307280507029) (lf 878304193998700596) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953832472922519257092) (lf 113254932529196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742795) (lf 14967046200) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 882786896999645204) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 1134992876326060048) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 1116994970222805038) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 891794094777597960) (lf 16577896691) (lf 16577896691)) (node (lf 3244363) (lf 7305712387385840779306) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 882798992432857130) (lf 1597575)) (node (lf 1319065) (lf 7516569616) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 1135043453861691438) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 93464662720520) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 24740152582149) (lf 3408255) (lf 118760543928376) (lf 24740152582149)) (node (lf 31339638579221) (lf 819738698689396760) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 1117005965339525198) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 7453151215494289850380) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331460) (lf 3087368227) (lf 1098986069003305028) (lf 10182836931263069331460)) (node (lf 1126003273486385306) (lf 6715425576528734748700) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 122605479362580) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 9003074034455920082956) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 109958679560227) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 1135007169977434156) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 122610043633734) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326251) (lf 1098959680724336660) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 118759201636402) (lf 13221666949)) (node (lf 58827026571307) (lf 1135007169977434128) (lf 58827026571307) (lf 58827026571307)) (node (lf 13826097352) (lf 9298086853637220974644) (lf 13826097352) (lf 13826097352)) (node (lf 8121147479) (lf 111055640920072) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 113262784528400) (lf 134148203970616) (lf 1171471)) (node (lf 134702322573461) (lf 9150395792063801491480) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 122609640030271) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 1098955282677284876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 113254932701228) (lf 111057654480970) (lf 1677910035)) (node (lf 12685107357) (lf 7527172387765978988572) (lf 12685107357) (lf 12685107357)) (node (lf 15906676933) (lf 134155384815654) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 765693307493105684) (lf 3227913) (lf 3227913))) (node (node (lf 85835946946058649289785356) (lf 136352529055856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 113257214492716) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 129757339123820) (lf 7584211051) (lf 7584211051)) (node (lf 3424565) (lf 14495973414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 8707746006181656166450) (lf 13745036271621)) (node (lf 1351112876580225036) (lf 1135024762163740688) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16309248211) (lf 900822187572265018) (lf 16309248211) (lf 16309248211)) (node (lf 2039929) (lf 909834881834975240) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 83565971005464) (lf 909830485801779260) (lf 1224988445433233416)) (node (lf 12282380438) (lf 8043744270026546003992) (lf 12282380438) (lf 12282380438)) (node (lf 1126021967331803290) (lf 14967046152) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606910140) (lf 1062926485121597452) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7896026202252887867526) (lf 109964249595950) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17181409440) (lf 9298122869240100470812) (lf 17181409440) (lf 17181409440)) (node (lf 16577781959) (lf 1004418177570586674) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 1098959680723943444) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413228684) (lf 1134990677302771728) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 129207314800843) (lf 98963563118638) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 909804095508938760) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178821) (lf 118760543928358) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033517067) (lf 3375481) (lf 9003074055346641010738) (lf 5033517067)) (node (lf 63225878437907) (lf 702645112269930520) (lf 63225878437907) (lf 63225878437907)) (node (lf 134154915823764) (lf 963880278936961096) (lf 134154915823764) (lf 134154915823764)) (node (lf 140754200477940) (lf 1098993765584617480) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 85766403620892) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 67624059232299) (lf 963856087935975452) (lf 67624059232299) (lf 67624059232299)) (node (lf 193522637176864) (lf 122604942589964) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056415) (lf 972888579582279692) (lf 2056415) (lf 2056415))) (node (node (lf 972865490711134356) (lf 98963563241524) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13758963909) (lf 136347495284780) (lf 13758963909) (lf 13758963909)) (node (lf 8255266891) (lf 134148203733048) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 891794096254402580) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 102258474057744) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 109958679560238) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 1062930883167813640) (lf 16577880275) (lf 16577880275)) (node (lf 3391821) (lf 9002812842170206535722) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2046394881085ef07cc44082f710e546362a7839085ef00a42a3822b0536017c015802d1d263ac416382bb1d7e3abc29985eb0cd60bdc30d50218e42212a439c02f00563ad23e5c56f0a1a185217bc8730e421f2c17b488183e61fb40d58029017a105c0178fd88fdb00ac75d47b78e521eda177c7210fd907ce062806100be031c0f981ab11021544000800704661e2c39087f5005e0bbc01480bd016a0214043841707da0024001901908320f3c2bb902085df15440048001000e08cc3c8872d0fe20e443c587210fea1e2438e88490f9200a474d85470456151c1b5802b005a00a4004800305de3a741da838507da102420a8e9f1d52462e2bb83ce85df0a6c2a882bb058e462477082ef1d994626299856f0cd611d476c4e9b8002001c2a882330f121c74424802f005600b40148e9b1da24634115829b23160b1c8c49102a31b14bc2a2856f231319ac77d4881805e00a439c80bd016a021420b901e8e7300ac017802d0052001c00280011102462414d8ea7058e3b7478e8277859a17ac11782830f1622343d941f3818a01840f48007000600040f982770aa208cc3c4878b0e3a1c8442487970e72091a3dfc88b10a509de13b81f30356031406387bea3173a6c15d8ec6a30f1c2c2f047bf805e00ac0168029110202f405a80870f7e160c8c347bf800e000c123879d0e5a1fec8c647a5911a1e2a13bc1f3035603140038003000209dc11987890f161c7439087c90f2e091c2bc802f0aaa017c017802b00521efc115829b05dd15562a38541224109de00380030002142c12387970e421e2c11782cd04ed090620b838483e7031403081e9000e000412085550aa208cc3c4878b0e3a1c844248797107e07cc39cc5070af215f42b6856f0e1e1cde2ef873390ce1cdc41a850283e703140f981ef03d200ac0168009000e000c125832b037e1dcc3bc87390e6e1f343d2830904ca1a4c29885168aab0904062800700021ccc119878b0e421e5c41f81ab018a00bc015802d0052001c00185550656092c2c18881017a462c05a4881a32246222aac1ab018a07cc0f781e9005e00ac01680290012001c00181bf0ee61de439c87370f9a1e94132857904960c2434985170a5e15541154733848206ac06280c7000e000c28585490ab61ccc195824b0f3a1cb43fd802f005600b40148881231a464676482bb1d4d463601480090006463405e47338ab6152412081ab005e00ac01680290e6622028c7c879079e43f639687fa9103462411580bd016a147428f85470036008487e8f7920ba04ec8b882950cb6054c1724733805e00ac01680290aab155405e8417219e0b047bc45559d923ba415b8ea684ef00bc01580290f7d090613b80c500c2017c0f781e9005600b400480070002155411987890f161c7439087c9109220fc8c882fb048206fc8c787750ef21ccc39b88810f4a0bbc13285310a2e15b42b7863b0bd61c3c33851918f661e5c003800500060a14287824aa31f155400080c5000e08cc3c4871d0f9209dc0d5805f005e00ac01487bf05df0b341774555818a15440d580c7005e00ac0148007000215543fa87210f1608bc16687bf9dba02f420b90988aab156c2a8850b005e00ac0148009000615543df918d87da02d41e7918b810e461e20b9108a207001c00082cd05e61ed4117480d91161e223dfc02f005600a400480030aaa0fb41e78ef708123c0a3dac78911161f2239ac5472211155605e91871dee0dac1c28efd07723c3a1c0c7b5056721f43cc4277818a07bc0f4802b005a001c0018001066206fc3bc87370f4a09942bc8277045e1e2c390879704960c0c13c8001018a001c117878b0e4220fc3c4871d10a621240158331005a07bc0f481bf0ef21cdc3d2826500c21554159853105eb15442b742b380020314003822f0f121c74429878b0e421fd4406883f0aaa1f240158331005a07bc0f481bf0ef21cdc3d282650eee1cd43df805f00120e0428b853705ea0aca1c0c0c703560a6c1c0802b066200b40f781e9037e1dcc39c881703e2002400285590ab6124c22a4381805e00ac01680290012000c8c480bd016a0fb404383cf04560e047ba910508d6440a2aac02b066200b40f781e9037e1de439b87a504ca1dcc39c889b053600a400480070aaa145c297822a8aab0a6c0d581f3005e00ac01485050aa215542ac86f10e121c3c8c585aa84ef00ac198802d03de07a40df87790e6e1e9413285790eee1cd43df87750e66218c3b9873911360a6c06280070006000416b82cd04ee09d4159824b0a6e1e543cb871d0e42214c438878b046615442aa918d231e16ac2f0870f0c29463e0f986b70d5e1bc28c6c1ab005e00ac014918b87da02f48c4c22b230f151c77b518581ca460e41a918190d21d5a2ddc15702b6009a2dcc5bb0a3616e28bfc15902aa009a8bec14f029a009a8bdc69d033a13728bcc0c501c545de0f981ef0d1e0c2c36591758f9a227444751738b8a1c4c06282190a0220bc41a87390e6e20843ab886709a603841fc85dea2e30e9c21c83a8a2df03fc8b6c5fd052945ae0fc81ff03bd45a68b4909707e642a28b4c3f707fa424a8b3c6f90dee0db41b78436a2cb459485583ff212545961fc83f32135458e299866b0c2945860fd820103bd457e8af8eeb07fa43ba8afc3ff07f63b9a735c3ad076639aa1bbc36306ed) (ReplayFast.packedGroup 6 0x1fac28f851b23120f9a7c2c52f06f51e56721852f010e3b640158547212a0d8c1d9837b1f0a1f8c39288550fbe1c7441e87950a8e42541b180871db2023c8038fb3044601c401085452172462c2bc91b1203240fa8d9c6bd080216ba8d8c52f0a3a16bc12486bf05f2421c15a829686eb0d8c1ba51af90a6222c41e51ad86ce15dc28b51ab8bd217ac857810b207d46a635e861ca34f06ac08e51a586c60df28d1c57904b616b28cfc21b02fd465e1bc85af232b1f8c8c8c87d10a9463e35f861c9f073e0c3ca518b87e20ffc85380871db1462620f842b213e153c0258390a2df1ca443b861ca20709243ca871d0fbe0df280cc2250a5e17ac28b85511f7d3f1e32d815d05c53ece12d8f858a8242da3f9c7f31f07222c3ef4f75837202ba7a6c53b006a0df279cc6050d520a5a79bc0ef02393ca632d815d09553a7610981f509fe1dfc44e882e9d370da42f480ef08ad2ad636480e31122224c3a9476390be1d8a53bc03b070922063b78839110d1e5e34e84dc8f27021405a478b8aee0fd42d747398a1a15ba370cf4f05863d7a13bc2c3056a3d320f9c36b082e0eec1c240fb8d4e0c6a004c0fd01f6082a003c0c700be018406281f300121b840168277082e00a405e80290a8e08ac014836b026e0e141da80070b720d3c31a878a800f3cb40038f8284ef00bc016879704ee1ce420c8f7a8e7300bc014873904560a6c16382bb08321e4a39cc02f0e711e5e13b8029005e02f401687971ef6150411585b910e70d3c38b87fb843a0d7a3cbc029017a075c3cb47ed8f62222c438479780521ce4115829b058e0aec3c58793a24a426c82f8fdb0cd6440a3c5c5b90b6e161c38b86dc8e7314bc2a28541224a426c3358fdb0aa24654371c56f0aab3a6c3c44277805e1554017802d00523de413b8a768dc31fb439c86e1082a00a42a3822b005600b475482c71d7a462478f46e18fda0dac0148547070a0ed4015802d0dc23a740038e928dc300a43f68547045604dc0988a6c801307cc062806100be031c05f800910e5185e37086f30dc5090602a8026845f0afc8b74009805a08bc0048793082e00a42a3836b070a02dc042808704820eec7944241800e09042bb8617076a3ce2120c3bb1f090026017802d0012000c120879707da10347ba8577079e1fd4390878b232a3c9a3cbc02f005a00a405b8085010e3cdc7ba90190c2e3c9a396c15102f5185e2988009000615448ca87890f161c7439088490f2e1fd42b691970b4e0f3a120c02f00521fec115829b05760b041638009000609041f68ab507da14c4004800323163f1c7dd8fb30d7e19ac20685eb0c2e3f4a120c531005202dc4408085010e40641208fa51f8e463c39647fb8a8a14c4017800900061fec44083ed156b10348868577079e1fd4390878b232a3f72440c029017a02dc0eb8085010e447c86990192046220488647fb805200bc3fd918b2322072c0eb81d10162467c27c84390a3e3f1c7dd820b055645f41148ab4a33f147c6978fc71f76082c155917d04522ae28c5c3ed0a6200240018551232a1e243c5871d0e4221243fa856f0cd610348c590928ff700a429880bd016e075c04280870482463c80c85450ff63f1a8c7cfd707ea3f4a120c5310aa246543c4878b0e3a1c8442487970ade19ac840900304b2465a117c02d005208bc8c7836b0a8e09041178793231f00bc0168f79005e00a453bca7704560b1c8914a778a8a448a117c02d005208bc1b5854714ee09061208f2b076a001c7c04a77845e1e4e20b8a768e631cc43c94a77805229da003c009000e00042ad823307221fc63c88735905a1fc2117c02f005a00a47bc822f04ef08ac15d9099005208ac14d8007000a000482e82771fb108be016802f1ef2463c1f680090006147420690990e6a15dc1e787f50e421e2c7ec8007000208bc16582cd20ba03fc15d8294a31f00bc01480bd016e075c04280872212406429b860b2236433c80f888187ea1cb2439c1f3018a0184063888110e6467a3dfc7bf0f293c1e37885e111363ade44e886090e7151c1f6802b005a00a400480030e7208ac4398f07058e102474f8eb71d253c1e1f680090006102475f8f071d6f46542bb83cf0f1622343fa48738a620fb4015802d0012000c75b84091d3e3a9474b8577079e1af433591a110e53ade14d82bb0582462429883ed0012000c7588eb31d5e102433586bf0bd63adc30bc6170aee463a8d0c88b0fe546262a891950f121c744249188a33f018402f87ed805e00ac3f6873894ef151c53b822aa33b0b1c8cdc54504552206030805f1101466638e87eaa32b001c000855104652206014873911020dac2a3822b070a465453bc13714ed4656015802d07763a8a74dc88b109129de0988a6b14ee169c53f4881805e00ac3f6ce9b1d691ce639c87ec85ef222c3ca42ef85de1fd20f9c88103e606ac0628061018e0bdc8ca9190a32f001c0018579048d46560d58029082e02f28c8c02f005a00a405e80b5010a021c79383ed0052464411582c705823e947e98fdd1f8e10642c185330e5a3f6a8c8c5411fb640648c847fb9f4a1cb600480070006096412387950f3a1c7439688530ff616bc1e786bf221946462a291911fb940662bc85772031464e3e482f2a32314bc1f6800900063eec7e9866b079e3f5c3f986bd0e3a21ce42488710f95)) (q (ReplayFast.packedGroup 6 0x21da415c85f10551f5e42f87d68fef21f43fb474990fa1d222e6c88d0b991e1e44587868e37222c38d480b9116202a378c8a30de1217645386f0908f227c3784845914a1bc2421c8a10de1210644d86f08beb21bc2fa45cd90ba173228bc8430a2d20fe4208516907b20fc28b4787907a145a3c2c8470a2d1e0e422851683eb1e140fa47818f0607d23bfc78703e91d763c081f48e5f1dfc0fa40f98eba03e2008c72f00211cae39580108e4f1c9c00847238e46004238fc71f00211c6e38d80108eeb084c280883111261dd40c681c311221a3c364882f113a1f341538308860f0d4c183430986a60c22185c35306150f361b383cc87a30d9c1e843cb86ce0f2a22bc36908ad48b627a922c8f2f13d43cb5245843247228efc58323bd46ee1b791baa383181c8e04f8586de3e127a6c3631e991fae1a987ea8e4b0d943924a7786d629da42ac4f510a907ce01d81f2886f13e421b438586d60e1226cc4f509b10fae1b783ea87cb0dbc1f243e386de0f8a232c37108c90e9e1b683a6895f13dc25744ad89ee12b2255c4f709550ea61b683a8874b0db41d243a186da0e821d1c36d07450f9e1b783e687d30dbc1f444a789ee129a254c4f70951138627a84e089bb13d426e44db89ea136a26fc4f509bd3ca627b8f28a48705c4920c8330ed722143b54eb19d623f0c12d8fa2a47f00d41bd523da3a20dea91dc5230c6d1ec63d8888b10e2186a91cc7c5103f20e440f47c3910a1f0a91bc4bf030148d630d837b24671f9c43c523181da4862917c76510f148b60d2879686f70d8c1bd522b8ca248a60a882e2a44f1a7436e5225831a070a3bec2131076070c3ee877ca447070c12e81c0a4431a7c18d521f82a20b7a90ec833110722144414dfba43a37ec0dd81bd1b9d37ee6fd81b71bc948766f98dd90372395a90dc6f50df61b6290cc363006a046c8e8837aa42f0dc41b58480a42b13dc32b83990959484e1de842b075148461b785950a59483e0fb81ff02f548362bc80750a2e091c423879f8fb61e7a6f6ce071bda06dc6e8520b83fa081c0bd5209a40e086c0ff81dc850708941415207843605ea902c69f0639480e2bc822304b21cf2900c71706bd213e4278743905a1d0a75bc21f0f4f0d2c1af45ed9d6e1e9a2acc0c504e10b5e2ac85ed05ae145c11a8731108d47fe34f831ea3fb066c0ef51fb8b2a023c12951f98e12184c36451f78a8a0af411551f58a6a15ba8f9c22300ea09228f7c3bd08620ea2525ca4b167e028c5d550f9a3de44541d890f8a207096c88151f1a2e20ef28f7c3b3075e44b2782ca8113ba028c54c4ef99db205ac7514ef19de23be477a83f11e2d3be67788f0507de3be28f6c3b30a6a0dea782c3f51de13c0621683ea9de33c1478083fb1de147ae01e813aa3d31bec3798684a3cf1c2c36451e587ee0fcc88e51e380660df28f0c1f703fe05f28efc22300fe09228eec5fb08f90df629c837ca2070ffc29c857906c6088c03a803322051f9e41687e6a3b707dc0ff8182a3b3151431b4765905a1d928ebc0390455475629e86d70c6d474e1b183fd03723d3439491d18fd21d9e3ed87668f330fec1fe8de88d57148429186aa8eaf1c5c36f464584321c4c2e28357018a0be44178835113a21a43bf87a711361d5c43391cf04e2038407185df0bc208e42a8804900ea00ac2bc853104921e743cc882d10fa1cac420878d0022145c11a81470c8a07d437881870d120c7a8e7c5c506ae031413751cd9122224c43151cb8b8a16942ef51c98e2614028e3c5370d7e16ba8e2c1850ebd470e1b684f909ee0ea20c2c88b0f6106060c081f903094706085846485b30d5416c51bf8e421f828dec02f06f146ee04383e4a37313dc2dd8027032e082a8dbc89d0f4d46d628081c1236320c48d7c8930ee946b610f91ab82a6060a34cceb7100102f634d86990a5902e605c80150179462e0f780e0a313063c2694fb38b8a17827c2c08707d12156350845f09b920de41c883690970544414c21f03051fae34b819506111f2e27a86a90e091e5625e867c8f1318a436e41e38c0e042c14a41e183c207dc0f1473d8a2e46bc2d74729854e03b408e47258ab601441c94721911a1cf238ed0b51c86151c84a83b30fd61e5485383670a5e150485b83f106f21f8c39288550aee1c7439485aa8e3b14bc2a290b91c861fac3ca90a70a8242dc2a3909507660d9c1f883790fbe1c7441e87e10e42212c7df82210aa246b4306856e8e731f84390884b0e711a1e2d28bba8d071a1c37a86828e531f2c2a090b71c86151c84a83b30fd61e5485383670a5e0fc41bc87df0e3a20f43c485452172147411487291f7e158c0248235235a0b2c2f591ab052a40fa3e5c2211f7d1ca62978e430fd61e5485383670a8e42541d98541216e0fc41bc87e50e5221dc3f08721109615143e590b88fd700bc41447958f2a147c28d87eb06c60d9484a909f081210ac1f347eb8fd620a62a390948fd71e54721851f0a360ecc7c287df0e3a1fac414918907d520a62a28373090a3ecc1f684c72166151485c87951c860ecc7c287e50e5221dc3f1872510521f84390873d0fbe1c74405918b01ce46ac0808457215d462e7218545217214bc28f8541007a42dc01386bd008613cc8c5806b0356058409d518b85360aec30e90198bd640fa7d9c7951c860ecc7c287df0e3a) (q (ReplayFast.packedGroup 6 0x12aa8f6c14523da140a9b7c53d0c6d4db60248234a6d701940b953698b26094a9b3c115041e070a9b2c21322e54d8e34686caa6c313c42768b509e730a5c79c860709b94d7e213935d900a20d29adc197024e076a9acc2750fd54d5e13a8308895b057425647a990de1ea29aac4ff24961b229a9c0c7018a303a9a8c465090545de11d9176a49f1c349275343a686116437d84dca69f0dc41b784daa69b0674093846103b6103426d53338476473c999830aa69708ec8e75349833607728d9c1ff029e053494292bb23654d1e0f880e2a68b192416c534388b2136c25583dd0b754d061ee933f834a137a99ec183030204bc8be533b803a04ea99cc70b0422169499bc0a323954b2e965880290131dfc404477981c61de40e153358ef61f4a999c7cf0f5149f62d2927ca66301242a891e4a65f00dc05a477589e21dd2996c15323514cae810883ca65306441845327815a4c963a787e8a647092402492a38e561e72088c11125454c8617392bea63f1fdc391531d8ade4c6e81087e0a633492c27f53178abe0e9a943c69d250d4a6e128824d0b2a4a6a98ac5410455123e0a28503091e4c4e40d8832a6231a7c11c831ea61f460c96e530d904620c2985c0c701c14c262e180c723954c1e2d192dea60b205c4178502a607050409f82830f6e1c9a96ac18d25a917b62f685dea603065c0cc8026a5ab0cbc96a52ff833a077a97ed1810f014bee43085dea3c308642814c47843604b48f081d897c31bd417241758a0649040ba4b938fe60dea51acb93188e28d497c8be0a5cf1714062880910021d6c3d7886125cd4be6389821925ef140c97ac5c5018a20bc41a91b72302219c973d1cf25ce038244dc1950d2e226a979c6f50df61b7a42dc74f10b5489e913847103b94bc63298704a5df172c21352ed8c021c12975c5cb04dd4ba610e91fca5cf096c2ef52e5807a08aa971c6a7063d4b8622c84dd0df612aa96fc0c50b8a472a2e4c32f0b914b7606280e0a5b71c3428052d98d3e1d5a96bc18d25ab1a3c18552d38b16093a968c69d25154b3e11d830aa59b210c965c81b09254b2603280e2a58f04b40c052c58d3a4b0e0ce9286a583166420e52bf8432019495ec503248205ca95dc0b3026a076a95cc0a325651d563b58754a56f019407292b5a306140a959c0c5047603848e791b70ea14ac6102817aa55f1a5c1e084d2a55b45fc17252ab81a210a2954c5a523954a9e2789276a54b1aa427052a38312070a93bc2130146491493b883503de460407052a18712191e324814b09251726347818d06a613c43868213105e20c43e691af10de0c2c18481c3038a1b2c36488a500ea15e42f580ed014a16b442982f7030a1e1c12382830c8e172442052738b8649ca94fc51d05294a760f18320a537069c26f5299832a1a5c1855297838a1de40705295832a134a147c28f05bd4a4e0a882e4a5230f5426d528f8e1a13b42d4924ea51b05140b9528b833a137a944c18f09d61a34269528787aa137a93bc21324ed4a1610d812d03b54a0e1ec8090a4fb1c2c93e9244a4c31a3c44885c5047621848db87cd24c209ba8bbc68f0d9645dc44791b704dd4a061ea85e3834e1aa426f45dd8bc61ba42ee527f8426140293ec831106a21bc43386cb0dda177a93dc8370a0549e62d986310db149de92291b1038949d641b87aca4e7031c2135271a302038a937c18d038949b604380baa4d707148d88500a4d31a7426f52678b860e2421452658e361f7a931c1f102dd49860f7830aa4bf140492ec83710d546f68de80e2a4b720043a852598b9609c292bc7670f0949560e280e50ef346043bc5253a39a1b2a928c2050305493e27f924d8d96492e4378830a4934914923d18301c5484e41b8500a41b1f9c3c151ed8e5e20ba8c2c219014e461428051e58e561e0a8c5d18b0389478e8c29244a3a707d442251cb81c2177c8dec75b10d946d629d9234a36702c401351a9872a12b28cbc68d2311463606380e2a2e71c348b8c4f109fd3c063ea883a914f042c3038296914b1b2429b86ca91470dbc90948a18446483244fc36f1e0122761b191969137138c8b942d784420b5a449c2132369224638591ca911b14dc8d4488b8a6e46ca442c3f923c921f61ff91e290ef00bc8f6455986ae15621bec36306f921a61b191bc907300d48e9482d86ca4632394c0350e511e5632687948f131c543c44277858209da137c35704dd092611182488497088c12542478446091a1e9c36707a50e4e1b2839285b70d5416d4235844208d2118c221046108ce1108232846f088411b427186ae09c21e7c367079d09b61ab826c850b08941424281844a0a02403c36d22e10de61b183788fbb00d41bb445586d211521c8c365072111461b4845088a70da4229477f8fba1dfa07cc7dd01f11f563ee87d48f8f1f743e347af8fba1eba3b8c7dd0ee11d6e3ee875a83eb20e40fa477b90721dea3edc839100d1d6641c87588edf20e43b740118fb600423a7c7db0e9d1d163ed87448f771f6c3dd472b905a1caa3a6c82d0e99204e416881290cf21a4433480590d220123d5c8690f5517d644285f49037221440d486f91262242411c89310451ffe44987fe8f9f224c3e747a391261e8a420c89d10811cbe44e872e904322744104817913a205a400c89d10011f3644e87cc8f8322743e0485f90be) (ReplayFast.packedGroup 6 0x139c2788ae895c729c455b8adf83fa080c1a4813703b92ade6e186ff0df207f410184f51576139427184e715822adc53792791b7a11dca5f4a719b8629c456f829b0a8a530414d93fc95bf0a6c27a93a70a8a475c67f81b925ca348a538cdc315be35ec14d82070e0615148eb8cff27fa348c0dc862915020ba41728a7095bf0a6c37f86f903fa080c1a681df28021b7a53dc6f909ee07f427a8b5b15be370c27384e514f62b8c1a6835ea98307f410194bfa3ae076a975c0d125d52d6e5ad920aa97b33e42414b5b9b86081c0fe812d02622d6c5af8dcb08ee060a5afc6ff0df2182ca5e4b5b96b613dc27a8b5ea97b529436c54bb807a4672a5cc12b25c952de1098ca7a95214025afcca709ce2d7a5adc4f709ea13942788b5aa96b474408b54b381de17a48f254b189ea13e48dd949d19fe0ffc6e454af9b9210046e154ad8e921cfaa55c713248a52a692e85e099f71d243914cf799ee33eaa53c10108c9528e07f91ea99ef33fc67b949b8df207f41af4cf986e2470267bccf72946526429a83790fbe1fa43f081850ece4084a4d94a719d633cc32f866b1a060b0c8ea85e50bf617f467c8cef01de0a7c14182eb0235529ea4c94a30a6a0de43f09021293611dc681866b19e552962a092e4a94700d467594a18a82527e16092e499ef0fb4a4e8cf719f9527627a84f90b120f8aa4dc53519da15442b794998766332267bc3ef07fa33da366c70d0d99525e35481a7063d513629c944c8be317c43478284a92b13b4338921d09fd524e90e8670868b0d1490253a7a74e29f28e2c0ed0bd60a9c08d91c5050952461ba948fa63615b2a46c0510465510e03b83f72885522e03b80ef03720fdc264811d0ebe468440583d12913143c22b54878bde17cc1844813a8ca1ee640987b8a90b1a7426c54838b1616da056c07707f202b2a40c551009208caa3fc30d052d51be03b857728dd51f62a783b100960e428c7c577079d3cde157918f036e21e43b28f36a8f715e412d91f2a8f31a7c36d54778aa24db2a3ac7310f0951ce2a783b10add51c63d2871ea8df0fe41e7546d902a51ae3b3811aa8d30ffc1bc5467811a023c18f53a98cb64ea21f3c51b0a3210ac1d2801b07cd519607b85f308ad504ea098844a8c70fc42bb85ae98db00341424b3d98da139c59e485790be215aa30c2850f761e12a2fc3fb06f901361108079009a0042a2ec4c908ad516e39887e8a8b3143414154578e361d7aa2ac2910526005c28e822aa8a705ac1d99218a8a3005c01080b6a89f006c05b544da34a46542d6544b8fce4692033c04902d6019a8c7c5e9231d5126024806aa88f19ac30d540f8826503aa22c5791115510e26483d0a8830ec4a11484f80d2213c2b6543f88d21a12a1ec077079d501617d9404a877153c2b642ef85de0f3aa1cc79d0e9a4ffaa1bd1bf06f550d6017837b237e01a2a19c7350f0550c64169199285f1f7c1bd47efa2de1fbaa16c02f0fd21f843a2902100d60bac8fa542b8e8a01aaa14c7c30eb9509e28c85210b6d509607b871a910322040b85423809601aaa10c66b1469507e2938636a83b012c0b5806aa837207c422532ba65615baa0cc5790f0d505e2c183cea4f714841f347c5a4f61f12a0ac29b23ad504e06881f4a8234664416540f8b123e12a06c07f0b060f42a05c077015d502608586070531501e20d8384a80b000c002824907020a12a01c11b245e186aa00c54123ad4ffe03a80aea7fb00f48cd53fb8762153c9fcc04b07254fde1d6854f23e94fd62f980f708a94fce55d84e515814fc642f861aa7df17ac30d5239a472124a9f6c4c10d014fae8c191e0a7d317142ef53e786a61a3c42053e5964630cc1978c2288c7118c25752ed8c0a4bb2365c68f0d954f8e31f866ca7c315ac2ee52ef81a24bba9efc15302f94d7e98c86c4903b0864063935f0a051ba6063881d102e201441784290dd247829eec049005e01ac8df83768483082c9cd8240a7b7051438893d9842e4f5e0b8876b27ab20cc28153d3834e1aa426e53d18e2a18a434053558e1a4d520bac21700ca05d29e7c18d279b1a3c18453cb8e1a1394280530b84324c2a9e4c37f09050b6e324814b05b54f1e19b823b25ad4f160a2863f09214f0e3e187d0a78310642dc53bf8bb2219c37853bda4961b329ddc7c710754ee68bf802705120b8a9dbc5c30bbd4ed6109818f09ce49aa8c5c21323154e7e175939ea7670bac0a1864105b53a8e0dd81bd1d454ec69d693af9796139c58353ad89ca13c458053ab8b4a1b329d4c15d095d4e9e2728a82a74b1a3492753a3842e05ca9d0c63f0ce14e7e0a19390a73b3bc4442910707fe45029cdc109020a082a9ccd13b1e220fcc88b53978b4e168c5e84b6589da13bc2718b64a72b12642415393826e07629c8c711257b085c95e538f83360c7a9c6c19d07b6137a9c5caef09ca2b9a9add2bb26b6009a9c4c7130b4a1a3427286caa70f0664941c0d325054d160a59344a70b08ec94c538385764b9298ed31d06f14e062c58250a6ff1f3418552958d2e4a5299ad341034e4a6c18f52fb8d2e4cca8c5c18d0d2e139c185933503891dee42092fa8eb308443ac877b23154dee052937aa6fb031c9bdc21122e745cc9bcd18301c14c26389821926114dde091812f004d4dd64088456a6e74bf407052b584324ad4071537188b2)))) (q (q (ReplayFast.packedGroup 6 0x46943f2885f0fd21d3c691823722de187211bd2d71b9635942f483cd0a7646943ef880b101a05f41768dc30992132c6d594c91a9e05f49ed817d0e22085c6628455001603c40b887690ede1cbc44386750c7a190469d8267046d4b5e6918dcb1aca17a41e6853b234a1f9442f87e90e9e18548b7cdc309ea13e426484eb0d7a36ac6e494c9293a104c2c483eb1a9e33fc03894c3015d35961e68dcb0a7646943f2885f0fbe06143f4817d198a13dc27a8db506e247046b288251a4611ac6de482785364b92412c5eb0ece14ec1b182a70e5203b430e861b041e063c2f88285050613ac268832f0286209441387c30faa1dfc9d9804d25ad0f366e5853b234a1f9442f87e90ece13dc27a83cd1b6a0dc48e08d650bd6370c6de846b1a46362e1538a7b8e5213c430e43cd879a370a41cc145042e1c3492184fe879b05f46e5853b234a1f9442f85e90fbe202c228845701de0f346e4853b234a1f7c40585e908ae03bc69187e510be20e430e86c1298120e629d91a50fbe202c2f4845701de348c0be8451028a1f9441c8a7b0d724f640be4a7b90be14ec9ed86148823197c26243cd8a761af430e8615068f0bb49ed417d882236ac1e6857702fa36541f88dc3068e36d4264800314f6372c2f48457001a00141e887f306f929ee1a38db51b8610446d584c902fa36541e6800328ca359453d8d231b1608ba001c3f10aee203c40887f70fca0f44001837c9b17081c38182e494f705f46ca8dc3068e36d42088dab09920f341f88577006a03bc1be87df0fd2468440587672886115c08d8cff0bd20a6c53d43479b860f342088dab02fa36541f884f709ea0dc48e08d65068e348c01a80ed06fa1fa43b38117023606e414d82a719fe29ee9c58dca868f13dc27a94d3068d05f6a6b8dcb02fa36d42f484111b5636f423a8a7b1b86348c3fc84c901de4dd253dc17d1b6a535c6e584111b560f342bb85990dfe1be427a8dc30db20fd426494430d7a33fc20b8c9682fb0d1c10381fd08de119c0be43cd868e081c0fe8a7b079a53546ca43cd94f60f3467f8dc9082236ac6de846908ee36d46918dc301de00d41f784c91b164694284845722de20526c5ca7b1b7a11a46da84111b56370c26484771a4600d40778347098237243ef87e910161d9c22b811b022e179414d81bb23aa362a8b7c76702360a6ca004a7b94f6370a5abd16f0fc929ee1a38dc914f6365429f83cd19fe2d5c53b84bf1b7929ee1e68cff1b9210446d5834706e60fbc53d4b57879a33fc6e4834707da106c53dca7b0262500253dcd951b9613dc27a8d23090600d47a6837123821fa46b2876701da0a9c08d43cd879a29ec6da84691b7929eea6b8a7b08ee36f253dcdc3082236ac2648447068e024c10192851b2a00cc03b836714f613dc27a84f91a4611f40dc80ef097e24445ab811716821d7c1c4871b1b42010c1d154d7868e081c0fe94d588e611e40be43cd879a370aa45c3f3234920e615594c0879b37241e680310066348ca458d94879b372c1a384f709ea20e4a4583cd1b6a534e080813108ca147497243cd9b96365429d8abf0fd21d143ef880b234210446d583f700ee0d1c53d84470bd213241e6845728ca039c6b2813108f612fc67294d31b420e24a1154d3840e13dc38184f907420b94a68c5230529522e23a8dbc9073348c41c8d950a7e522a41cc1b9082236ac1fb88391e9a35943f4922f0ece36d4a67c0ef022d522e69184111b560d1c10381fd008208ac14d948b02fe119c6da54cd8536122e2a380410455104627b84f509f253246a7848b1b6a53342088d2308de04042388d9508ca370c6e585270a760fac0438cff00662afc3f19191288a102c6e4544584b65112a66c4f709ea13e41f283e30042149c2324411882233fc27b84f506de122c6da91c11aca13e4a668dc90b12103c1f58d951b86008441c84650bf6372aa66c3ed082233fc01894c91a9e01d427b84f506de122c6da91c11aca03b412d8dc3037202bc3a58763022d51aea3587e8882313dc27a836f091636d48e08d6501da13e4a0791bb010e37241f6841107d6365428d8539006a46943f48767282a046a245c4f509f2122c67f94cb881a46ea245d4c9068e122c69193fd1b92370ca658d4f0df207f41af812d0262096c2bc94bb1b96222c42982f728f60be41a854cb8916348c9fe86ff0df22b7aa64c4f509f2531e047859507d553162fe8296a987095ca60d4a11b15122e2458dc927fb102ca4e448b821a122c9fe94bf1b2a11cc6e5859901261bfc37c81fd0406370c0ed86d908021af42048b52a97f00c40778369296a21f29fec10d068e081c0fe817c891706e46e1448989161224211842123a5033e00d80b48197032c067871aa77f48cc8d2538b8a8a475a917c4f709ea33e25afc4f709ea13e41d083a30a42006c1f54ae3a94a2b7ea5d86d8957f0ff48d24a718c6a1b72331d22f0c390d1e37c8a7115be1bfc1a3834b0db90d1e53886ff0df22b7c36e86d90e0619fc6e58d7b1b8633145718abf0cc61c441a34ae3855a2d7c69143478b3213d427c8abb1572139c537834715662af434b85c3277d2b7e37c870314e219fc6e58dc309ea2b7c9c58ae309ca184c55d4ae39af6081c3818ac105d20b945634adf9b8613d456f8b5a956f0d240ee4a719b8613d45388ab715c64e9e31a8b5ba74e) (ReplayFast.packedGroup 6 0x13dc27a84f908ce346426485e907760e4c68a854f001e15dc6928415191e32341c48c74872713dc27c83a1074614642a48013070a003c20a85771a4903c62a18dbd01e20e4c34a847508de05f437c87030cfa11422a6c4e716a111461fb84f5198237046d884c9192a26e42a684508d2b150c078817d08ea132a2a6c577082a36fa265d2d71b810e4e23a8da681e336f42a1809302fa1bfc37c882708d615341b1853500660ff407883931b4a36bc2f491a50fbe132c3c382251aba36ac36c841d1b5a1af44d444cb8aa234ca1c9c3fd02fa14d41b1846b00ee1a5465f8db907260ecc43b84cb0fbe1fa43f0880d23421d3c81083d1036a34d42a8804928ee08cc9ee856f0ada19042e281430cce4c9234ac3fd0066510c3f991a4872711ac66e40f19b7a150c413854d02fa11ac28580f11b4a36e42bd857f19ba0ff40198535234a1f8481087e90e8a1f7c8cc846b197e13e41d984430772367402583930ade01ac330866728364f12265c3b30a6a01146cd40f18a1e36f42a188270a9a0ff4019817d0a6a46943ef87e92332202c3a78b49197a36bc66d83b30996115c006800b01e203d434a85c7036a31f46cdc0d9286931f64048426836b0ff401981b501b602aa34ac4f509f251f46cd8c7c89970ecc65e83fd006614d48d287e120421f7c406850b0d2a132c699804928ee08cc9ee856f286a15b432085c50286199c06c80db23a5366e1dc8d9a9b071dc442e4b499b7a150c413854d07fa00cc0be8535234a1f7c40585771af62d246e68dab1ad132ee29a8dc29693150c6de88270a9a0ff4019817d0a6a46943ef880b1af613242bb87e12042024c27a8cbb1b060ecc63a841d259a19ac5a452cd8a1615ba6c1cccf1b56339a65dc5431b7a209c2a683fd006605f429a91a50fbe202c3f090210a160eac2b78d7b0aee05f43358d7d169336ac6ab454d82fa36346cc854d0cd635b2007c4c906ce510c3fc90fd10221e0c0078456901f154469746b9836a036c5a480aa8a9b36642358d8f101e05f2228c4c90bd214cc1b394430ff243f442f88110f06185422884570a9615342a786b10d720524966480f80ee0fdc2998d831ab613242f483671976203c2288457001e05249ba94430ff243f442f87830c2a152c2a6854f0d621ae496653758aee36ac6cb4d83899217a46bd880f901e202c3fb887107a218542bb86c11b2e52846c1476f86ce35ec07b876e904f209c6c85325899e13348e948278a8636f40be8dc1104e4b5e3358d76904f209c6e0516f89ee13d4a534827806614d455f87e510be209c23d4dcb81fe0a5a413c53509ee13d408084650bca1474413861a9b870ecc2b74dbd8a8636a40be8dc71b7a370c6c983f30a6646943f090211b9619ac6bc4dcb82fa364c6e48da10a6615ba6e4c3b319c5370e23a8dba9b7b00ac6714dab8a824e0a6d0c5511a71365669c804919c5353e2c585b4998b1c4c39b4bcba4ba177a2a1c09302fa07f410194bb1a3e345c0ed83f700ee150c6928d95198a2f2c2368d130a6a00cc55f87df0fd21d3c05781bd1a9e34425e5cd1f012607f410181db1a32132427a8b01037a4eb468886d7179533166d0880b057a34246bd8cc51a31368603b83f70e8e0b0c68881bd015e00cc68984731a353656a5d8d1f1a2e024c0fe820303b6150c692836702fa36543ef8da10586347c04981fd0406076c2a18d2502fa0d9c6d0853d0df21c0c27c8cc51a3236ac68485fd23aa1a146dac4bd088536ae2649465101e1fdca218507045600a40208abf1a25368629e8d1104ae341c6d0822b0082332c43b8d129b2b14f468f8d1707ee20346ca8d1104ae341c6d0822b005201046868ccb1a0a344c1d980490aa208d429a942d234936862c5853d0c6a16d26cac09303fa080c0ed8d171a3e0b0c6a74d7b899251926a7c6d7101646841a88cc51a321324a2194650b0634241868d06998b11a468d454387ee05f427b84f50a62150c68c846d0bf6344c2328033234a005c3f19191198a3444691c5451ac9150e2bb836702fa1324a2187f9234220443ef885328ca21f46848d130a8611cc6918d071a9e097468880411acb0b0c1154d4f8a621e2c35686c31a220c3469dc2b906a1348e2fe817d0a621be4381825b0f161ab43618d1105721a1431b4cff8bfa03fc15f829699cb197c8fa4cc58d860974a314237a7fe4c941be417d846e36f423b8d2302fa35ec0b58ce4969713d427c94ca967f1f8c8c88217167e1222421c88310852d26a568068967f1c4c38685aa922301442ad8390846f24446ca823707da52c46d583ef1b85244611b8911167e33fa488c9111b560fdc6e1491187da5274a574237846e36544888b3f9b7a10f620b84f9077610f2488c2371b2a24446d58dbd1b8633fc0fe820308ea348c0ed81b909ee13e420483bb16922d2c5af8b3f07123682488ccff19ca00ac11b8d951b9605f40fe820309ea0d9c03b8dc31b7a0eec23384751b6a348c0ed85e9099203bc0dc89111682115c02e876f90221c9a11bcd7b1b9608dc01a8d231b7a11ac6da85e9006633fc002853b02fa058437c84f70e0613d427c867f098a0eac6e183750fbe1f94405885f08ae13246d591bb0826372435e861d05da185211bcd65046e0434223837309051da610b871109fe18f690e8674879b096c9ff42379b9635942f483cd0a76)) (q (ReplayFast.packedGroup 6 0x141469b480f9a6a470469545058aa234b4407922f199a013c0168d3501de1412407c5510a9e34b45aa882718b234c2282c16b0aa2141428694530236203c3b2847310f2511c69f4c598aa214142a484f709f20e846958ccd07560edc076816b2432203a5aac10d009d2d46406873a95bf021412849a98832207e27c84408dff14fc01d9406899708648f1444f844614c4a0c404f8dfe1be422784cb15be132c227804f1352207c67e8d010d7a52ec681481f840e1c0c17286f903fa2d4428e835f007a0b0440f4b518df207f497289b985820d7a4d4c4cb007a113c027817d0df21c0c8ce867f1352371c6bc866b1af2081c38182e51a7231641668d63135703fc15d929f270526a637c8703007a467433f817d040e526c16092e50a5e14742a382e5103e34046818cf519da33241fd94990aa201244348cf30cd650b462c481f8dfe080c0eb8351265e1e4c01084cf852a0c82265c44f009e05f437f86f909ee13d427c8ceb104e349468f85310996349c36c86bd099e46ec68b83670aee0fd44d489ab192e132468c91c11a1217ac28b885f22c63432267cd1f089e34942658d270d7a1bfc37c86d9009e33ac65b817d040e13dc38184f509f2207c686867f0cd6328c6568a691386031c10c8b4b082e345c24184cf23824dcc171814b18b1207e693817d0df21c0c27a8d0d0cfe19ac6594661903e2da2265c44f1a4a013c67580391a3e1bfc37c81fd040613d49c591f70586342418e81dd1a221b7c3618b3d05f6341c042824c889f013c0fe8203137233aca008419089e0b0c0ee80b8889f013c4dc84f519d6503c68b8419280200e468f817d0df21c0c69384cb056a3424686867f044a17ac227834f0b71113e335853306ce209c05d9361010a458c683844f10e1132e02789b91a4e33ac20c94010072347c37f81fd0406077468880bb010a341c18f8661099634224dcc9b9058e500467b847919e926e64dc841919ee105467a49b98df2528437f86dd0b71213609b80b88cc31be40fe82b506bd132e37f86f903fa080c27a83230d820bec0ee86dd167903c607b85f328c1013e02793fd01e10f8e12b81bd015d03c62658d1b009e532468383e302fa347c200809303fa080c0ed857904b6209c29886611a4e11a42398d191a2600cc07889b9220622742f982f90d5a1b0c6848d3b1a211986200857904b6088c43a86bd1a26119c68c83690cc1132e1f184cb009d15f698d91f48997132c0be8531299215f44268d4d1a8a0d8c6a5846b1a9221f43f287e110be40845a885e90c292d46a64817d16a247d49fb83ab16be351a30ac6bd0c292136265817d16aa323c2f2916f109a37046c885e522de36c42f98d6119fe0be48814c8f96aa132c0be8d91191e154469b4c8f8a6226e25aac4cb02fa11ac4268b5508ee36625aac17d099611ac4268b510a6226e42f284771b7217cc8818d6905f203fc15d829696a305f42a884771a7d26e61b18579044626e2426c579044614c4426836310ea36846d985e91373483443e484d8af2096c11185311b1e203c4dc8d928afb132c0be85312992213423584770afa35146c7880f1b263664111825b0af226e61b484010d7a19862f4873c8afb53245a8857d1aa619ac6a1457d87fe00cc12d857d137219825a8c3ab075a0ecc5af8cd8937315e412d83ff006614c444e83790fd21d3c27893fe8cc3371c6e482c70cc115f612d83ff006611ac43a8db31b9217a42be484da99221346a58d911b7621d61b19445232a21f2426d4c902fa352c6c88dc104b600cc1ff82c70cc20eac1d68b5f1b3d19862bc865f0a6222742be86ad0bca47622bec579044614c41b183790fbe1f8c3c391910ac616b2265c47908ea370423a94c91a961bfc37c84790db211d423794c902fa132c2a392e4899715e412d82230a62024c37f81fd04060a6c16082bb27260c7c265857d06d217a430d887110ea1e1c8c8888b1b4115f627a8d851b66357c35f82fb16790f8e0be8d2507c614d42998c8f1b2d0f8e0be804f1a4a2d546db94c91aa226e45a884f509f215f41f185710a3619846cb8033285e0da411187870be64e0c6b3466188ea36fa2bec57d0056339a2bec3ed02fa013c69289b90afa0de46cb8c8f137232c4426885f0a8e2d546db803d0bd208ac14d86610c3532c65a8856f1afa19ac647c4791b9919863358d7c8b0317a430d457d9a4a15f4a5d8dcc8afb1f8481087df16aa36dc1b494c91aa2088c4dc8b51198e17a43c3857d0b0215bc2b6870f0cc21dea5aac46b1b7d2d462a88d3c9693008409d49b987562d7c6d183ad1b7e11d46cb481f89ce32c23bcc0f705091a5610887788ccf0ecc434457b8d7e480a2a1c3b3285914462c58252889f160c3c343c9a5fa038a1c9c71b089e1e1a078c3b31995013e049817d03fa080c2a180f11a3e345c65b81db1a4e0d9c03b83f70a660e4c6898033157e1f7c3f487e1101a46843a2874f2042209c02783d10a2215ec2bf8d05199601241d981b50e3647d40358235028e198433586671b0605c2027c8270a6600cc55f87e510be1f7c8cc8367196e13dc27a84c9099a34641b891c11a1208942f586950cc2199c3c3857b0792211440f89b9091a12441d6804f072126e627b84f909ce2d52413c5511a091a562f5861b054234321c9cd2702fa0e4c68d445189ce2d121c9c53307ee) (q (ReplayFast.packedGroup 6 0x57417251339d1a44841d79132a53f156ca465143a2863c6c1f99120a2c7041c8b141c9a2f6137a0e3c1c703ca0722930c1ed038548e63e182d8a46b13c49b291b103911dd63868774a40747d498d8374a3db19fc26251e3a3c647b44e582e9139947b617582ed1449478e51e8a3505ce2772610d1d5146a30841758abca3ab475417682e91589475662a82e715d5470e15c947ea383430472483b3213546fe388863c98f716942d38c7aa377069c19051b38092367a8cec551290215562aa856ca337184c6434e8f8c26524c2814e6b8c264e82730ce811cd63982738ce711d1e0eb4734517b834e06741a8516f80aa12741d35163861e0a5a8a2c217228945560a19320a28b19040a187110a0620cc894c76b0f86220c16c8171054e19c2893c6410286474a87fc7111eeb085c28140cf8026033a79bc7430f393ade1f888689b9b1e4439a872484a70c4c1294dc9972a168c5c44dc7822a4f5a6e1c17103da06fa6dfc4b1178536f607f82949b73002409d4db787620ecc87f4daf8cd645526d6cc8d178936ae6468b8c9b4b4e6c232463d8c7a140a6d1c7490f19368632086749b3f00bc0348d9da37e21a26cdd21d0a05366644188648bb3219c2ec4d978fce199a042c085016d362ea2b811c96a300bc1d9804929022d440344d85828a4af26c1c5eb01da0a126bcd48f06f135a608e800d015d359e0768cac9abb21fc3384d5393c227fc1978a0e81e30da4078476f844a1dba6a8c53528a5352e10b91ec9a93085495b48a184b6228244fc58d113d227629c889c9a8f14cca2343e380ea0f8a30ac5370c29350e01a948a9a7f14dc79b4d3d89ca4e9269dc70b275534de35493349a6b07e48d94d33865a49823bac3290ee934161098d049a0708646814ccd89ce3332647c53d191d2afe0198abe9a63087c0bd4d2f832a4aba696c337254d091e12d82469a57056417244638ca6118a694c32f279d21f61b1887c90ef0d8c43b4d278e2e3ada692c4f522f5199e29a8666848f01d42bc8246895b196c25642d98c820b6268fc4591a2d346689c914b0992451268bc19d09b9345689591290992449a689c055074534460ff81f903b534362ae83a480a7014c1054d098aa208ca683d2ed052d341627384fe91df23bc29645cf8b9e14b2681c0c526f24912680c5a50e16177a67fc0c70b8610a267bc08504a533b637b86fd0db133ae38a867c99cf12f4672c62f0d05336e2e194aa999b063c65f4cc78426070a660c219279532fe10981c499731c449d04cad8bd60a0a646c711042e4c149e24c7589ca2b6259fc4f709ea29ee2fd84648d7717f431b4453a3a2047221dc53d0b16323a208c53d23aa1b5c29385b4879b1c449da41b3809e34e416d843b1a5e0eb4658853506f61fa43a787df101646842088d35195a043469b8cb909ea13e424181b3079a34cca6483e5293a46ec69480711a7a33b412d84011ee90f3627a84f909920fbc2298457191a31d428785ef097e12f41e88ad3192a01f410b8711091106ce16d843b1a5e0eb4658853506f61f8c8c887e90e9e1d9c3ef880b2342104469a8cad19720fb41e68a7b1a66132422984570a1e17bc1e883cb00fa106469e8b3f022e06cc24485d70d7616aa53dc4111a6a10ec6978cb105b60eb429a837b0fbe468440587e90ece1d3c5a583cd995a13d427c8ced0372047414d83cd0a7a10f4699858907d60054115443d89925224a2143cd99da0fb469e841d29920f34694443b882234d469b850508e634fc69c85330bd210f41dd8ced0876102420a8d331a7a15dc007443b89f210ea208cd370822119c697441188220eac69b853519620dec3f2885f0fd21d9c27b84f506e2470469584691a7234fc15385eb14f5104669b82db08ce34bc29a8cb1075a119c69784f709ea0dc48e08d2b195a11a469f82a70bd6486491a8161082132f614d938a996f008400b80b4996300d40274b5f86fe02da407c02d28390b6e16d85331a7e14d465b8d2e85b7333402782db02d634b216dc2db1a6e119c69a836b197a34fc4078ccd009e00b40208547195a34c469c83b719622d7c3af8d331016517265ec2db196f11cc69b4cb1995a046c14d822a85b70b6c69a8cb108d234da658cd2f06c6333443b87e510be1fa40278cbf1a710b6e6978ccd009e32b465b8d2b19620b6c69f4cb18a8a34bc1b18ccd10ee111c27b8d310fc240843f487670766013c016810d08fa34e46588cbd02c2330265bc4f71a6234bc1b18ccd10ee1f8481087e90ece013c656802d198e0af465b811702c234dc6588cc0996f33340278d2f07660d8c43b87e90ece32dc2a2802d022a32f469c4cb78a8a32b4016811d196e34e2663c447009e04342414cc18772131216dc36310ee1f7c405818507660a9ca29921902c60b6a65fcd3f0ece34bc08684f709ea120c1b891c1101e362c6954cbd995a486408b829b196f06e48eb8cec996333341d9850519c90b6e2f9828308aa0b6c3249238995b03bc0768cad1a6a181c6954cad89ee13d407380ef08ca34d2647c6d70b69203e27b84f50bd217ac40745058a0a0a6c2a785510a92323c6958d312386004c02782a7233634fa647c5050536153c2a885491a5a323c69f85fd040e1c0c69882e52386007414a4c8f8a0a0ab40274c59806a0dec3ef818501da0a0c9d99218904f1c843b045058aa2) (ReplayFast.packedGroup 6 0x529aac0c5eb01ee32b43dc8454a66f084499b557f89824f4292cc0d124b135de6bb820aaafb1bbc33a557b8c9a192c29655798dda1b1aabbc7192ad955d631f8674aae7193cab8c4b30cf955be3289292aa43548408e531b828a4c6aab6c3490ff54dae10a936aa4431c5c910556b8e2647821f0c3e1086d01be38a86d880db1c3c8f08833106a220c433866d0dde1782000c06f000201b2ab4c2c32715559e1a1938e846f0ffc11b4133826602cc0f0550d87425434ab2c55f0e092fee2e185c517f50fae0ef819907d553862b594e12a7129ee2428a7b08f9558e2e295389b3315ac2e28d9927c554e63879538aac308ec08f50c9a192438c1d98e52aabf1714420555d825a0772aadc937004d556628c85210b6936666cc85e0aaaf161c2da55558c5219faa9dc34b036552de387953a9e0f1c3c78341b38c6a185a08fd2eb25de1f6c3d64119836605f2002c11f000a0462a58c713296d019e01680669a7f00c469f46538ca652c2a80c2bd2a01528e15d94a2a6eb0bac9ba52ab8b964aaaa45c6a12915057632d815c88c7055c231538d8d4a4e321c9c369072509061b682408d7300ac35c5461844a5182a4ac70929294d0e9a79342a607050c98151f1aa5a47c28f7d52d23dd5516aa293049a1b10c468655539902139c5a152418e2213fa89bd1131e1a0fcc89b43e380660f8a64ac217248115362a68c9489ab023426a81a8a1f306e408e800d015502ee043841301752f2e3898bcb21f1497e389925f0bbd55462bb85792009553e1ff889ca487085c921554d9bae0ecc7684ddd9bba0eb46f3513587660ebc89a541780fe505a8f2c05123c929c61a58a70aa9717a430e55498fe60f3a65fc213197d329e3898ca6aa0b45f40c1512fa22e44bc8a895051d05551e01a91b4aa8b1c4ca545543897246aaaa0c131241d54fe1138026a9870baca6147378e26169c39b553d84764baaa9dd3050ad652a2a9cc56b0bc154de0c784e7198d54160259504aa6b43e492ed25d0bb954ce11d826caa630ebc77e4307859a0c1aa97c2171989530611485b6a44318ac33f5205a4425304902552d86da0dac1de552b8d1a063c27584d09e034d9478092d49d1f1c4474744e1830e13826cdc7111b3632e29cec1ff040a02448be42d985b207b4184510b833a4a12778c2192a552216778939d110a10041fe910aa3f3492c8fc552b814a13bc935552980a208d2a93c1630e5d549609b81e0a2e31c248b8552385da48e28d4c4b1235154863b388508d631ac4420551f90de1b12794c4b11e5118f6388863f0c794cb625c932ca7270a1c9c9831caa3b0e7c02b4dc3841e04546e1551b820211eaa8cc3291669545e0fc82e48ef317ac3bc55158bf64762a89c3ad287554461f783fd1e054c662789318a4c3045493053b98b46493a7efc04b00923f7a22ec45d095530ce69593b8985f30cc2728c2eaa1f439c86583b31ca954362ae83a0aa170a8c8235509a11e3d3c1539038a9b31c0425794d906e2173aa83c5511fbd541629a8d9ea3df47bc2ae83bca46b084c91a55038a72367a898d131075e446aa80c5fd23b153fe0418081041553f601d80b4a9f7004c00a80d68b1f163c12854f984ea4d12a7bc08b041504868be8121004d53d6009822aa9e712fca69412b82564822a78c2730fd553be1d98de2a9db19ac8a754eb8e1253a627684fea9cf07dc9024c3589da139461a54538c261c44a2954e589ce063c74e54e386e24f4c4de529da7a64a6c94e4bd385d62f4aa70cd990ce5537e2c7824ea9bb16942d38c38a9b7084c0c693051e020c1aa6cc45b095d535e01c8792a253050c3209128a9ab0e24281935d2555534e0988180824304840bd54cb8a46149c2e954c38286190444054c18346094291cc70d022a13c4930475da4721d72a58c45b0955524e3849492a95f07fc3cb54938426524aa56c37f0909529e22f83d509b1527601b813aa93716142da54998dfa1bdc36e5493866a524a930c20f09fe20cc418876b235e49840b8549389e2184ca29d45309fd523e2c285b68b9f17442e7548d851a0c72920d24102dd522e22f8d16a91342dc84a83ff1db1371e0a1821705ce371aa3fc37106da250c9d4892aa8cb1bdc38084c30d09129e1b8836d094d518e25e86848dcf2374296467792a214b2339c6770dce19caa2ec70d28b921fe3208da104ea18f443f81e70f820b62a2ec4ed09f5514e4198831110621bc33886eb23f132fe65f84fc89c3111c2705447842e050c92152cb81a2052c9655319a6321b2a965c3890c924b2aa22c4b1090133ee67d80ae910322043385435814e028c588542d8e22140aa0ec0a515f1506e010801d01ad490e92184fca833045419a936509e220cc418876b235e05bc0f68cc6a80f083c38484f10d9b4c6436653bd8e22184c9de53fd829612429dec4f126ca0cd49de477d8efa140265fd1b1197d4f5e08a8170a79f1bdc380867ea75b0d041a58296a757373494f52cba59610a29d2c28706894e6e05484ef26414e4e0ff82e2a6eb050c16c533580d21c7e390871ea643084c937c32b24dd1f1638887c4a63718fc24947c5842e1f12982c7130a054bf60a18170a1f31c4c27d47c58f8a4eca730d0f91cc14b5e004815ea59b19041758674a2cb459476f8ed107e23b5295ec6c30d7e42fa95bc6af10814abe077845482bb))))) (q (q (q (ReplayFast.packedGroup 6 0x485a2a1d52d1306443cb19952d0a3e14a41b6836f06e23f7c476899b0b6a1ba44ce8d191a2a199c2a78543215e429c26490b289030dac1b882c3058212024cdc52907da5302476c023004a007c00c952d2ab60dac1b789a311da0fb42d380b7273123b6a96836d1fbe443c1b5836f133644bc476841ca9734c4c333512f86d60db4a81912e91db54b428f8023003202d4a5c88ed042a268c0118025003e0064aad92cb12bd443eb19837106d6443c1b791052a5a009400f80230a5200644af955b04a2268c45e901b047658644c784c9067a432c12b8d02ac67147c00c822a9d6f14e475b4d9d9b3a01aab18c4c9281954a62ad9528a97352e40c0562fa976078236dc6fb0db558b64c693a91369584e27884e52c2558ae05192dc928325040688922ac530d541ab89588e6f171439b5627818a589610c80e0ac471b14b10c899106e13eab0fc21926f34de42805177865a45dab06d6072c1a2472b0ed181106a1402b0dc21924bd58661b78371131e4a944ce56178b4a1b2ab0ac1f706bd584e45695f91185129e25984a6ac2308741a69200ac1f241c9d4890eac1b139c4de560b8b863312b04d3650eea1722b03c4f109ca244ab02c023003202da254c1530951129e32784a6ac0720d48c0930aac0304dc24155ff897a54b2950c32f0d951ba61b7837129090e261c486e9254157f60ff81f903b957ee85d83b31c8957e60ce934ea1f70ec487d42bf868a1a7c15f86dcabef531445381070f2d57d60c682130e223414419882f1062220c3e691af0fd6070c14f95f3854e4e82092c197024a077255bc21d156d41de7cc9077054e456aaf8c5a324bd57be10b917127764dd2af6c53d0b6d57ae0a984bb02fd57a621994fa8a0f141c1e7526b831a13bc19580a924d5579e10984e70ef9579667c82c8abc713c4109924eaaab1c54aaa43e788120f9aaf0c5850b0e1c129d1c14305d64e8aa91c3352a454f4632893d0a83f146ca0f55df90024aaa22ec64f08b9577638086f70d0936be6d79150a6e71c649b94bed85ce2fb2a3cc71728f1576e2af864f07515766a5d8682a64f21f40199326abaf14ec29a90c2abab14d42a88d7898db0bec636824888a700d41fe845306f14c360c7930caba74d74ab555d18b4e13bc92f542d843250b2141c5eb05420a0a91ed23d000915f61d9857d0ccd50e6a1c947aab9f087c396487f8ad621faa38d0c528e23b82ae6c6a706414f0e194827526b24f0c9a255cb80960da48cc871b089a4feaae4c3ff2b92100482d541da83a280293dc42b1a251656073848708c9023e047859504a10f9e1f3842b070a004c00a927b0749572620083ed20e2571e1dd8cfcab8b130c0c05429828650a49ba41c5831a0cbc0e255a58e325692ae1c717069a1b7a986c21309ce472498684d0a3bb477431b55c180ee06f41fb80ae845b061411085eb01da1e1c38d822d19594bc627b92f0ab7f47ec245841cab7b13b492755bba5da0a62a01c5e901de500a0d0c1a108c2136aadcc3f306ed039629e8d6481bf037c0f480e490ff1c4c43f55b786aa050c3bf55b58c22167c36255b383fe0c72269c4e30782140498684d2ab1f0ee421b548d8d465232a7bc33324f952a692e9244a8e3096c80747a98b4a1a3c11d86c70f52473a158c3290561518638c87faa72f093404494f6a6e7194434252f78b8a4b5e38994a92ad54b2e38992f6a573084495c51e581ee563a6d9d2d7041536a617d94609b2b14e429a853b22b9364e29a853b22a5358e9cb8bcd0b5232d26a6c65105c534e614482de99fb01042a38384846751c41194ce3a8e251da5a5c031036e02ba2b6c5510ad926a62e592ca8f8315e42d747bd86ea48cc6a342838aa20b342b78849101a061411a800b05050f9642d93fe82d336cc6c981691352338a0b4cdb31b26013c01a817d0a6a0dec0b487df1a720fb46d98d9309ea13e43de807107ca36a41f983f10f8105a60b48ce28f7b36cc6c9804f006a1ef41b182211b2a1c6a0b4cdb31b2605f429a804f006a0de43ef87bd06c6358c0b48da929922d2c6a68cfd1987088c03a871a82d3358c6d98d9302fa14d4027803506f21f7c40687bd0a0a0d8c661811904424f74119871b1b3e058c0b480c500ee01f49b94dc58236209c0354dbb844247926d9cb550df213dc3818dbb077611cc90591ec9ac7012469c49a9876605f23e0ccfd135237123dec0ef01da358c9178db28d9b1c3436642d98bd2115a158c2e904ea1a3c30982d90f7a0ac216cc7c10f9a0b62ad8c4f104264d522edc6c70dda176a411c0c526e520664118818ab4718b4311852ca4d7084c93541a5834a568aad7c2bd063956b6350959909bd56ae350852d07be137aad4c5f90bf6345aad3c1a70d520c72ad2c21f06bd56661b7853d2b31568e0d08026ab430f6c26c52a5834e4a92350c6a10d4a14b2acfc53b157d567601c80b4ab37161c2c484d8ab33162429655978fe60de2acac2ad1a8d564e2098087016d01ee17b807b0492064438d55918a7e10541c2558f8be60a0aac6c57707a1562e0158068a627154402487df0a8620349b64493a60a4c4c249475d81d603a4076875cab1319443825017a02e407c1d88e16a83b029ca0e5587976a2e1c3098bb2a6d30c549b446038c0617fc382558587fa199a2fbc5f90bee1c12ac1c211066e028c0e254a78d42) (ReplayFast.packedGroup 6 0x20c48d788330ed60db41b88673132a204c0b88839028617c2409c33d05d623b44c44673865e48920e1c4f10e1a084c27f8831235e0dac1b7837109064d3c26c810d030e07dc37988130385155e0c784f10e1a084c27f883110de46bc2ab83372712560c462455789e21c340c788b30aa7084c27f883b12460d5c0628e9d2b6e0514a3f442592460d5c2e28d0f10890e0606e816509e21c3410984ff106246bc001842511e20e04455442586d60dbc1b892a511d6120c197818d021a070a1c0c4f10e1a084c27f8831235e063cac188dc82cb000c1b5837102ca580446b4361906643fa0d7d47d2635059610b800302ca22b44818901259624520b2c36b06e2580206ec8fb0702270c38882171152000c1b0836b06da0dc423d8483021a04dc48e90ff106620c43b5881b235e03740b281c1035e05c40b782eb005626344ba93a906ae26d426294e5278a0eac06480c5019a112c99a438186da0dc40a281432c5906be06e836d06de0dc44de94e3269e13644cc81ff04021bec34486fd06a612bc21b89b5135e0e044ba4165923a037487f8833103620bc388836d06de0dc4273960d29c64d3c26c899903fe080437d86890dfa0d4c2578437136a26bc31f931b1a96109442040f1818e352a06ec187031e4d3c4de4003800623ec4e180dd026e43fc41a918106922adcab681e10402459c04989af2616234206ec003138623ec305891d0e22085c1b6837112ea0d5c078888701ba0bac4c693a9136a051487f882f02ca539406288d082cb0d5c4de934f030e2344062872e81e320dc87f40dd8e220db41b8867119721904b16400381e203742a9836f06e2155c26c960d06e20dbc26c85530e1a182c001832312821bd40b288f911e2235c47188f70d1a341419783570b8a20bc420863f0c82244c472416586460dc41b784d9021a0dac23e870d0a56147c2948525042e13fc417890d065e06bc33b821709fe20cc44186f502ca32e433986710c82244c4c3898b096215ac4c1491386da0dc49d493931325059637a82eb02ca244c4ad939312b1244e37a83571d3a02fc068916713224e4c4c2490d9236240c4898915121a0d5c346955e9283154c48085530c16000c19180230a520cbc1af8251126222060fb831e8aaf22049a7960d11ba182c344855706461bf4379852b0a3e14a42928901035e19dc386860b042e13fc41988831a1e19c44a0816b19c1343e31f864128fd250610b84ff1066220c1b6836f0ce205941af8e9d03f610dc4a0490d86da0dc431f86412c1d220637e86890df61c341b6836f06e2061c0ff8201095e10dc44084f111ae246c481890f121a085c1ab8381828a18fc1c0488183ee1bcc344860b0aae204e191835e8aa7182c01185290aa60b0c15e8251000658643d4c3192c6a0c6a2a9c70d06da0dbc1b884f12c0e235c48d92a5269e136410b8909030e07fc10086fb0d121bf41a98437095e243448781450c7e240c1c0c5cb2825000e1b5836f06e2155c344868f0d1a1a2c26c89951376244c478833d280e043c86690dd21c2000c22b40dd81e2182c08680dd102657e4272870d12c62adc0cd89952c260cb43d489b681bb043438680dd09f657e4386883110de2adc0cd93990b4a485c364832d132d0376afc810d0e1a14ac28f85290a4a1b9c4a282170d1a13fc9aa882f106a0c8c8c081e10126085c459810d12462adc1ab80c5030e549c06e40f181e204dc1c0855310260b0c7b54813abf213944a24553abf2008c294855309ca258c1a48ab70336265411d82511e6917c64d893a91311154e1a48f6a870357e4386860b004614a41c0832d04a22adc0cd899511d61a3427282171e7a13fc12c951f10610e06a8095f90536008c294836f06e225142728f8b1f0e3d1c2f9838104a23cf2078c60b05360dc4240847701e20c8c15c85532c1a3e2c7a380f70aae1a3440985f08aaf56c49aa821711ad154e386836d06de0dc49a784d903fe1bec34484af05c656c4487890711ae246c0a2863f05d6085c44040f18e1a0db41b7837101e23d947b18d0f1ece3dac278960711ae4d3c26c8217030e07fc10086fb0d121bf42578437121e122448640f18e1a182c1b5836d06de0dc4b1b960d1f163ddc7c38f7f2c720be42a988d71226085c34684ff105e20c443780f10d89154e1b68f7f06de3e1c1b58f7706e23e2c386860b04260cdc27f882f106221bc07886c50d1a2512078cd1d05361ad42bb8539057a3d1c11280f10aa6155c420563986d658347bb870d0c16008c294963911d624244ca8217031e34144188255235e21bc79e81c122064e62b1cd60d004614a412a8f3d05f654047a3563786de0dc49a784d92c6b07dc379835eac330cdc1968908ac074eb490053c385ce4f0aad9cd03118154b62f98380a7331b1490bc68f0d1a26528efc0a51a05465e1e09196a26f1944340512f86ae255a254c36d06e212a2887c2030e091ec629d85eb0f624792882c65105c11ece16691e50f661e94a94438181ee0bec142838123bd3f7eb01956a9dff00443fe83d29a2b34544ab4543a26e150c88283f71de5346638694e49a2b031445b454387de0ff477f448186d60db473096330a86147c1b58371090226749c1847c933b0b8416f86f5133707e41af48ed850e0b8416f86fb2b65150eb19952d1306150c721851f1c1a0b347189383057a)) (q (ReplayFast.packedGroup 6 0x31c0b68167032231f21b7c4bd0c521bec675436d8cf219ec382436b806a52d41bd42558ab636ea06ec02f1139006600c8e4d0762433a00cc3af075a3962001c25500060dac49b40038902000c25e852b01ba006445e92f912bd03761b7852b11564be4471401980061c6433b852b00321c4c10b9305106a46041b680dd116e0f2466288d10b320d2c31586db24411ba629d837a8dcf08ec13a8ff08a4b086496f436d843201949a392be86d714ac00c836b06da248c45980c525ee55ac10c88352302038c29283b1212114ae2958255134514ae37385250a55154e848855321311b9e00c836b06da424484c82551346154e1d88e3a8a5700641b5836d1c7614a671e83ad1c8d149600c836d0a3f0ebc1d990a2887f107421f44a7886e110a1e4c0dd2c2616945e5401986de00621b8c0bf086d006600c852b0a3e14a429286e7003223dc45588e306e223ac95c8d3311ae584447d4371803223dc00188ab11c603142e2871911de23c447d933911ad0dbe00184c10901006600c8255abfe000a012c2a10f61008e1d990268033000c00c865106de14ac0129105052e0af438c867e8033008c1b7852904aa14ac012836b06da0a641b88019117622f445a88b30476129c1e482cd1f4a0ebc7d343c986d60db47fb83af1fe900661b7837105ce000c012852b0532006401183c912ae257cabb8065120602d42a98922879308541b7837105ce050c00180250a560a64011852904aa00641e48065131e25e4abb890b016a24dc11d80a31d820b3475643c980061c64011852904aa23e425383c92ada25dc11d89288793008c00c80b5079224244988553814637441668dd48793031411d8901031a0f22253ce11059a380a1b8c0230a52095400c89810dd222e44ac8371120e02d4495823b0146374a1b8c51f0a5258444c6892b0b6a262c11d85a51c450dbe1b8836f254a0be4001871911de23c4486835f2c1a08344568913094e154c46888c325b620c445988c510de0cdc9c4455383de03144ba870d0aa634b44b449138006243e38c835f03f22412253c8ef00061c64478837106de4a944569629094e050c1b8836f254a0be44878913137a539438989c0922734644a28d2d136d243e4688d191185241632882e4894f000c4c689891a32129c0a28986915b22b44828900921b0cf4b1948f1867e1fea477c0030e32008c294869f06820d7c0fb8251063d23960178d9c91870dbc1b888c3254a22ea465c56b25ed23068b48eda91531bec36e43f7a2363bdc1fb91088e3f1c7c0354381843250b4053930e81bb171445a401f9cc639b41d68e868007000c465800312de26fc97c8950800703741c0801f0006230410c942d106a46044b09611128658ac48746e99306019445c40dd81ba1ba4001844311521c5c28f801906be0d2c11548a98a3e0db41b781f903f6536421b40dd81ba1ba600f80030a56147c294852511de120426289b3042e1ba44d8871121fe20d48c08867115226cc38888e50b324fa44b048e5934e138c4d9836b06de221404995b312c122a61b5836f087223044d680c701c24edc04992c089131bb421340dd8962120200fc71100060374374801f11ca08648f0883523021224454890501464b744788956920b245497c890291e30864051833125ba0f344b148e580061ba446180dd091222dc45488ad11ba22ec443c21f117d007e459801f0a3e14a42db836b06de5814442893c803f1c4400f91e1106a219c1b5836f11ca221c20e48e58b324f844a548878046006445480b4803f009400f80230032221c45e955b12be4be44d14887910e037246ec32709ce57d245fc3412401221e25f848089130dac1b886350262120a06ec0031152037446b88ab091214ac28f85290a4a221a244c8ab0dd223c446b82bf106a460410992dd11c50afe3888d0481bb000c06e86e91186258c4db92f91289037646e88a90006085c3888635028a0db41b780dd021a43fc6468833105e23943b5881b1042063c27388930efa05bc98d83230e2e48040fb81fb0dba0afc34486fd231210dc47c94e50912036445f48f986a60d5c4ad40dd8c6a0372472c8330f8620bc45688e511f21cbc062890291f3061c0ca8909068a4e941399375120d23961ab89028fdf14cc3f7882c91bb0514454867700061ba4897890512f61c4468a94e491535844001488781461b9a409c70f1b3119de14d96328be3085ca754425a71e1bcc3fd41c38432491a001d6330be2000ca798131004614a410f888711ba0d7c40986f304a222a4afc9567242e1c348f0882f106a20dc3e68867084a070c4b48997136e065419692ce83874b2c2d2896f03861772212c52b0a3e14a42928677084a252a454c0230a520944454920f063d23764438349067a22a6454891512d2265c4a5823b1e0122a6386852b0a3e14a42929305106220d441b886f10ce22a433b89310d1e1092454c70d0b4a2244481895b09e24a82443c2191027232c45e9613118a22cc2b585a52a6917c62f8821911a117c600194f3134a270c4ba89c10aaf1714a5b44a98b9653521c0c4b50951070e4b4856b12bd05961a1934881bb0dac1b8848280070e0406e81650006155c278870d042613fc41787cd038626ec4b185f1021a204c4ca93c71289204e19e8813131257bc13982c890270cf414382c88be313c4386821309fe) (q (ReplayFast.packedGroup 6 0x1fa43b387df233200d4104956919e60ee40dc8cd31ade047464b93fa84131c0c10382e5103e0fb40be81fd1ada369c3f48767006a35ac0dd811d05360a8c6e68d568407197c0fe8d6d02fa141465d8cd283fb0b6c0b0881f0df213dc381837f1906082410381fd040635da16dc2db103e081c37c84f703fa1c0c5618b5519ae05ec1bf8cdf190711cc8f64ae78ece1ff2561ccb115862d541b986f909ee1c0c573867f090a482c2624ae78e06081c172804f02fa14d440f83ed234a1fa43b382db15ce06e40dd8c83199203b408d829f19a533266ac956919dd320e381820705ca2cfe15e8dcc95cf045c00280e701da03bc14d8b3f22da357a561c17d0a6a207c1f691a50fd21d9c1b982db07562d5408c8ac315ce33a42348c83009e0b6c0dc81bb199255a466a4ce988fa48bc6b04ae7809e05f429a881f07da46943f4876701da486408b829f054606e46b5956919e52b0e1d5817d0a6a0b6c40f93c9245e29f255dc2a7246129f60be8cd319d2333c335828285b70b6c027436b8e8a508a16dc6f90e06043453e8abb05b62b0ca1f867e85b7043453e8abb245e05f440f83ab06fe0b6c6b68d570a6a03b41b59219037206ec1538cf31ad655a46c042db903e0dfc1d5810d14fa2aec917802d02fa0fb416d87410e8a1d8c3f48d5b01da0a7c08d42db805a01ac40782da9587043453e8abb245e07f4103817b005a05f410484f7040613146b08d7701da0a7c08d8d510eca364443c846d1b8217ac6a34abb83fa081c0bd881f07da36846b98d9d1b1e11cc6d84a7d83fa081c086817b04061c0c27a84471b4229f42648abb15ce2b0caaa8b5b03b655a40ee4ae78232207c1f683ab06fe2b9c9ee8d6c95cf04340fe820702f6111c6d08119009200b41d5806b0e76088407783690e36207c1bf8a7d09922aeca6483ed1b3a351403a8ead19e92b0e0fe820702f6207c27b84c5081211f255dc81f07da35c46ce8d8d08e634d253ec703040e0b940fe810d02f6080c27a8ac31d5a076c5ad8a7d0c5218d40dc8ae715760ba46794ead8a8a07f410184f5007255a40ee93a70455368640f86f909ee1c0c33f847f2792131221ed1a1101610f268dc4f109ca2ca266ecf4d0fbe061407685eb1ace14ec7a68da10fca0bac9f847dd806a51ac3ee4ccb8412081c0fe82031a35114e0dc84529907332ca678cdc88a311446414e878a6a480a736c0352479388e01a811d23a20dda6e9cb8f09ca2e5216cd58d001a0b624f8c9f709ca27c26e6c5450bfa36ee14a80170455369e29a80352349356e66786671ab536867a6803528d5346e6bb8cdf02d6346a6cec17d2972046234cc5c30e2649cc34c85de9b33011c38f4d4d818e170c9544d3988fe0eec2414d359b4e13246d84ab7826e2ada16dc04905b531d60a293d895a731d45694c97842e0bb46cd4b4d992e2d4c2728b4c992f139c2788c969a5f30d461c4d258a4e14742db4d1d8026513a68cc6292435345637986fb27d9343e38692be99d719249fe4ce19a5e2084417945c93370f249c982e30de6266a636c70d2c42479a619c71913363532538c5b10b6625624e1c2c32b5d270601a83ef06ed26fe2f585370d7e15e430e887105ee061463649bd81a603544a049bb855a05aca0149b78a760fec35e8b5706f926d60d386a9292e0c7404781e3254926ce13786ed259d26c62d482192b7926be0519172935b1c2c2d193e8934f1d1c9ff48b7831e22da43fc2e910fd26960628980934713bc8ef4999906e55aa4cbc143028a258a4cad1af2b05014e02a805293271c4c93f479586fe1a743148715120e1e5423d92790b62117c296499189da47224c7c71714e12636a0783e90b221b7a4c5c21b241e07624c4c21d0e2e0d340ce92271a49261e1c9942e930b035401348b5833a22d24c1c459295e4dc24c0c219249125eea19839088af03bc22b4979896a46aa4bbc70b0b464d8a4bac2132ba125be27695f092d3085403291bd2a71258e6e695288abb1574ab240038006568a4b0c0032b59257e00195aa8d43000c35041a5800606924adc00326012566001957a92af000c9564951800654124a5c00327392516001953e9287000c6194121800604822e7c0030b9d25060019376927b000c9ad4937800634d2498c003267924ae00191b8817b000c05e4929800645fa491c00322f916ee00185ba804f000c013452d800614b248ec56b27c5246e1949358922b143c44542c58c9e57ac25d82c50d01244e019837691f3084c47c490d8e164c1a240c32d0901242e2749196921300ccadc49078d3a1b6222ec4b308b91e9e38c87a69207055469c43e7876a0f9a480c355224d23ee01890f88efb084c3be48f98e1a4c6247bc2e9225123be109941891d7085ca4a48e3844a4c0a46bc335247123461079170918b0bb48a248c38a7216aa45ec19525f522ee05385a72395149638985249173139c8c445ed8b8a1c4c2f691ce916f13ac9b342458612091418548b584365572459c21d25fd091612282d6915b087c90048ab8c521a0a44ec37f08391ec61bf83bc8cef03b46c545c7826e52b2295c70b0b4a1b1a240c70b2c2d0f2637d86f5067a585418e43c3867e525a140c7111b4105b62f583af0ab614ec01783630092088415082cd2a521e443c787a50e6a1d0c3f387b7107a2444a11806906f232b414085c70786) (ReplayFast.packedGroup 6 0x9347c38b6495773694ab98abaa493434472d83b321e548fe91f825d04ae403291fd08d04b640026dbcddd0046096c6db523d9c26096c72452399bba36dc12e8018a46312d49ef51df82a619724adc49508c9094e02b895a82bf193c0af4121844e0482045c08b04a5409e7d382e297db17dc8134bd397a6477c1768beca3bf477c557522f87ae165a913c037030119d63878674a44b2b145768aeb05622b3289dc3ef227548662d28d3ca42f198427884e516c1482e09480268ef31de43dcc7b927e9470e37d91c286270c4c5b252038cd6407a8fac6d70a7a47b665885b4a3bf0ba454f51cb8cd60bac62b8b3118f6312a18ac5930629470e2cb8fa6a37b502424151bb8d5246ea7c9c1d51f253ef62a8854f1f7946e629e941f0b6946ae2d985b11f4d465e2fb936e874b074c1d24f8780363e1a251c4a30fd946269c18482862b0c54127517f842e514a8bec24d049e005428d822a874b4b940e683a4a2e712c42424f139e1e19ac78951718bee47628b3c0a31655451637a894299931c64664513380860e9a620cc4114693bbe37d831105c50e9628c83a49bbb3bbc6ee83b32a6144be74191170766454241cc4f110713bbe7778ef70762376a894c5870d4614b2893d2f10cae14b2592c4f11649428e8518a28a22b086487cc64105d23a3a82cd119212a416488a82831fa9431e1cc8560810b00e404250a393d629444e89523149d33862768ce0a04f180c2415017897a1a0a6e0cdc11d053fde77c8de29ef73e747bd83b31bfd3fd635e90449f173e2c8eb4f739df619ac77b4df79bee3de46fe83af1f0137de7b983b3075a37da7b9cdf507623dca7d3c6590caa14b27d2c6a116bf069426f403b80762d7a7c9d451016e057c56145918b221c1264acc951ee93e2e28d8cf69f0f00840af4c41957a32346204f8394d2235c4fa43138626082a7bfc6d10daa1c126dccdb91ca93dde6eb8ed1075e3b4a252c2cd2b01015602a84a49cdf421c873866b21d535e60198d789c4319ac86946638cc6047270cc3b31c3936de8998db71cce0eb47374023a02e38840118e189c430eb41d78e209ec7256433f4d918152029c4f54019803236448634ef39e1e53bc7794f47aa9a3b72141c66b0a660a0a79dc6dd0df6158405e4f3593e6291447c8a669ddb47fc14b82de8107020c05a4ec186ca0d9c86a4ead8a82353a6e6d5c5098657626becd7d1dd137060b58f929b7305ac7b44db39c3a05ac79d4209845208226d8c20103f607726d2c6fb0de619fa6d0c4b126a1367601d84170109364686d83b31c9d363e21b84409b1b14fc20a85b69b0327ac19b8a509af314d46bc4a77882e29da427c0490aa2213a6bec66b1dd935de56180b697a728d45e98a9c9ae7172c40e4d71834a13726b7c01d08c935b604880269ad71a8426c4d6980621d943a68d689acf0a6c14a4d6580061c0a6b0c81f0529357e09882c89ab71a8426f4d598c0611926abc0ef037200c421e875f0239354645385e319f10b6629b857706ce13242f4883f0a2e1fdc40882d89a8f06941ee80909a8b41040768f589a8713c42728b40833f068c0cf80269a6b1a043258294894b129498b4d1b83f64ac2683c151041533d62e29532998f034c221499b850e0cf44cd404d8d2e084c920882f104246241b3818f09a220c48d787cd10661f0c1a98711199a331c1858309290e4d9c03b8113021e238c9fa8e9d102a01343dd93b323c933ce22c95a099df0c3445342f58a660bd2674c4c708c9337e29d923e99b30a9c6b34cd78e5247443744cd587de58c2669c69f06821b72667c1351a21332e045820a9993194433f4c7b8d1e0cbcad84bab843a066c19f81d8896f12dc5d88bab0b462ed225bcc7b18ee16a464440538c9e12dc34240438086014a2aec0430ab90db6021836c9977010c6dc4cb180865782641c0431b652d96021939696ab010cadd4b4d8086341a561c04329fd180e02186028bef010c2fb4abb8086543253ec0432b11207e02192ec8483010c120400980860022382c0430e09082e021820a8fdb010c3018da48e07256434043a58086014c1d246f996ca2d32282c0eb035a047227cc58b049e13de04785e289eb17f48e144498892190c24843a38ab61e1a16dc18f2bcd0a8e29d8aba846f17ac1668d670fda5652104d48d0a59081e56f851b23ad080e2f4844e83fb2a5c4628b9a82fb14d46a141699f060dea08cc0132675010e0218168809f096c11b404396aa0b6c665820305b6058438186f9008619fc27b84c507563684917804f03fa05ac0be853514fa0462101c2db02c2010c6d08467009e07f40b58cd680870b6c0fe804305d6046416682e7040611cc381820705ca05f4027816b103e0fb427b84f919ae333c6d382bd0bfa0a543f08a35003a408425e93f707463362021c20308e607f40be82db009e05ac40f83ed0086369c66b4043823205f428284f709f21f7c4069529046a010c66c83b90745080e66582da83fb013c27b84f503fa080c2428a7b002e039c2a28d650411080e40f83ed009e05f40fe8d6d1b4e1f9442f87e90ece1f7c29a836305b6058428284f5040636846c0922f1aae089439482a70bd606ac44687870c3a35f42b886ad1a3608a42da4203809e11a46b980ef0c160b6c0b084f7103e0fb40be81fd1ada369c3f09021040613141d5850523ea)))) (q (q (ReplayFast.packedGroup 6 0x56045174aa9a85a20cc41a881b1106219c5708aa91cd62b1a570d3c515c12b1e41a886710661f0c5678aa929f22b1aac0cc8d13953e0e7c189dc95c3231457047d98fb22dac1948b3aaaf7084c2815567939a27744e782b113bd314645384828caf195c8934be78e1e177a570cbe718a12aa657093e915512f9e9f48be6aacb1c44338555f91524bb2080c48508f604048f55519ab1e11029f2d4770056368e6d193fe98c7516ca3b4aefa7ca2bbca8c8b4695df0cd41938c6295032bbc2788a80aabb1714422555b96263312aaac7110e1a1c4c65a498581a62612304c45b0c1122a637a88a88957547c2554d6da4ea15621cbc441072e10cc2158d6caa9b02f436e46058c0a4e3aa96c1b71e29195e37e8656a20f395c86683b321d939d673d8e331cae387ca968e74a03b416c80e91112a5a441aa9fd11b1e2a0fcc89f5533842e582aa98c19d09b5135620584a68213042426a482386ae208aa97c0a501bd549e74c83f31ec91fc63f89528867306dc19c551f8df61c048935207825a481aa8ec1d11aed428676d90a1212d5356a6a82e705da2e723ccc7991cce10046ed550d86560cdc631513597122eec1768a8ea2030ab4738ce71226a44041d89122931704b44c555058402350a355d01304b643ba30cc6ab0036007430c49af843226baa7fd183285953be1ef8fa68cdb1c443364f43a9de0ab41508f42a9df3dc414f9052a83b248c02b49bd937a346a665c923240d02260448ccaa6bf02cc058892282ef05dc561932ea2c303fc5a64d91811e4a92525cd911495154e0ac935e8a5319ac29989ba83530e9c899801b0351147e2a9851f0a5136466c8941c91871af44614253a2d6077c8b08252a9d7007406b831aa85f1934a174f93817202dc00d8f929a33346433f524780ca08649238f74a57b4af486286c12179532657c832f17413e16206858d1f09056e0ad94c8a9c712cc5f69350a9b30ffc731544d87fe5132a6aca8915320ba454354cf9b9e37546698dea9187230c1be54c981aa547298bd3171bad52d62769306a8ff0a9c81d544d80665132960c20525814e76a3f939d07fa0ffc85e539d9dbe0fec76d50a1a1764e7485054af89620b7c32e515f83c252ec30b4ee3a2be3b8c868840121990a9615282af1e81010e09381cb0086009a782c2190426271256ecf0515022bbc56e89dca92b0cac6395487866e0cb459d48c3a32a230a926c5a90d1e493280dc62f27152b769be8adc9c3340bc70c901aa8ff426c84b84011da151ae18d8294a8a7015421b5451843e2542a27c35b062a1c123f9c7f3282d50fe2e493649ad33bcca878d692872095c1d9901aa8733c3c8738257205d365e29a943296a352045a88791014e365aa19d31310d150be32783a6a8574d4c4d75429881a02daa11c54129055066382855d0cb9504e5398d3314d94e5e7d382e09103162c38c835f272e22045aa540f8a6a14e486052b1805e00d46f84f339eba3ccc12d8e96a47f48fc9588ede8c3f106405c46198352010a284c61f0a121862413c8270009501e3ee87e9001650aa905c1392415497692e91c8a80710e405c53fd8b6234629f8c33327e234029fac5a50bb94fc6376852aa7db0ccc2d2852b239a17729f1c5c519894f8672286bd1c914f7e00b8464820f041c18f4de386360a5a6b4cde31caa095c70e47d9864e0cd463943399ad21f6419c476d8f561db2895c52722551aae35583a6962717142e18b128d571aac2ae4cd783fe335a350c6a109b94ea60ea81cf0415470e38091c2a477146491d53a7852e532c5a6431b82060c6a679ccf30b714e4e36091568caf195c05e48c1a2d223049c983ef1da94e9629e8cb10d9e16d29cec54f1af14e6638a867ea5db1c5c9764591a99617da2c6c58d0b214e5e3288cb0a72745a476853778e2a3d8a9b1c7150db93e3e78681b71f1d4d7e15a82de9ad306dc6b4445f88be35aa381c7150e0549462e2952ea25714742da5113a296444c1d6912a9e6b27cc79a832f1489372637d86fd0ac133ce29e86d3196216da66ecaf3172a0cbc5c24cd783f2076211bc2ad046d334e1538cdc937f0a944df497783f6494248ed4dd1b91209601a8cd68a0b00c428244e989d225da352c70f1239013e019804e851b1a8c146428f8d4a33ca0aac155051d117638b8cd282af055c22e47bb8f76209277fc3671dfd08ce11082328f7b14ec3de535b86aa50a228ac5152b9501ee111807a8ebb0d543ae4425867e10929a7c25b28714d2638795b4a68f42dc85c9087207e26fc80348a18bd6228299ed49719f14cee0c69366a6331c6ca1744cf9f4e0b9218dc10704150a36146831a834700840d184cea62f38ec1ff8e48a49b13b49264ddfa62e377c1f88de8a62f0ffc1f98e76a49b1c34926945ca60f1c349af5303abf6425a026c4e70099449e893870491f30cbc47c5301951a2ecc5cb88c5170d4bfe27784fc8e07256438186cf0e0936ae51a8dab150d4bee262846b27514bc62788bd0a5db1a7438252cb8dfa1b7a683cd0722c6487a6a1c55d226532166a18b4709ce32120d2c1a509b54b060ff809112514afe27886cca18f14b432bc657218d01be314806e8aab15442aa94768d770ae435d52b19d8609647675227a44e25424ddc02d13754ab62c9824e9f93012c0248fc8a553426c768825b200509561b28254a4ff) (ReplayFast.packedGroup 6 0x2341f4910ea24315e48ca504d8b8a084ca5b4e9ba8da3a6a7e7d089209a3f3c878828321d9417e8209009217e26fc85e4fdba0be44948908fdb0506426aa3cce071cba38e41418e28a70f3ad41418ec6a247365429885372245135e2a085b687d3135c1f449bb8a6e26ea18dc31b270d341e688817a8c03487c94986f50c02341c1af546b9b2a51ac8918537224151ae298853322490a3607d828ca32b14dc2d791951e9941ce34f8788964b2c942769072964b2c9461c54378766416aa15c02f286d44ee1fd913aa843113c3ef5405876a353a5a3d4052a1a2d1c1968b34a80b53245da51bda37a0b229e4d0bb0d82422a9d2c3dd08394e1ea3594cb1ac14d86804825b21794ba6127852122dd4ade156942096af14ec5ab5297805e3962902d2051dee3c6c1fd8f14a40b481489083fd22ad481620083ff223546a637d86f3274945fe85d8f5b03723b72839c4ef16590a36146852ca05f40bc8a989bf20e51536ac7854ca1ef175495b50c7864a0ccc52450a18fda506c232501fa90e52545b54fe78e1a140a411c2151045399e867912320ba407c4df91209cbf399c72f83f91bb536ee29a83749b2f1504a7a4d93817200dca8e413b839a04ea6adcb8115e223e45b84197832e120a6acc0a316d535361b1836521ed34be9b08d4d19391b1638486c4986b34bc61a84e3188935369b084ef16d525664ac946296c7549c7b042d987ea0b62597c70b1a991e5625e8794958f0bb48bf49bf84b226fa554c0b1270d286e19f92e8931b0d04a3c42458dd609123ddc0350f7508b6153822c92f7084494b496186ca25ea302c0871319171e29e896088b712fc1cb43e384ae40221cbc39706fe04a21cbc3970b8e040414d8129295a0aec23d951b0832102c21c854114360fb41d590591b262cbc1ba87df0fd246843a7845b2166421c76c83e3200d116e2a08a1b293a04a41cb85c707da1664563845b0c0a15c4554866b227241cc7879439205e452c2f58e6f280a5702563cac70e2e557c6ac4ac78b3244ac2da84650ae2131c554866b22723c3c03b83d095532b1c554445b88b6431a597d0b922a63a146cb8fe68b8f0e5c09485c72b55286e969845d1a9d1f665ca86b19b762a6a32cc85f0a11104e5978b6b09ca2d8a1cbc1290a82527420c83b9077610e4209839707da0eac2cc82270cb2356c75687d9158e1c443588f052af620d48c090a127c6582c50d8d2d182142868508c1d2c56299a850c33709e242848d490ec8d631c443588b1317ce3cee435883715bb3c1428146b18e222da453f8b5916622c6487f85cb06aa1904175882f21421ac496f4ac7958e2b74902820f2ace4f8ca158a648fb316643ec8aa89ab71c5c79d47d98b32356c3ec820f29824f24ad1d3e32c162dda9e4cb9b09e20bac8504d5b960656cc57846598832102c4cd815d25a64b0417282df0dea1964a51835f1ab64f223ecc9c715221f6454b55679946582c65a54c1970256cc5e751a98cd646a2a4ed499293551161ca81bd03763a5a96fcee1211e095c8075205983628845578c0f042a582a8d4d11f1d16365c7f64413872e12c40949525026e104c9e491a925a257928d4c1372ab244ac0cb8d5b83ee0b242a08d5b19f10e5ea5283969ddb2e542788af29b772f444628b9e969300545a4458f8b1e1c12093c135024e009a620ccb729392cbe27884e719652b1e5b389f525f22c6a554cb05178228345e687d98422582a1cbc12906fe0e5a083c295020e0a4a32bc5411b7518162d894990e2e195a1cbc4b102524f243ec8447146a3104563870f072d065e0ee8197033a11921cbc59908721064ad181e10c0a0e5c10780a325be29ceb058bda8fb3150411591d7002e0784539912b0b6a11941ed8d511e8615041158017225611942f187d894e75264aaf8717165d1f666a884470b3244acaab87d908ca1c4426f81ff05be559c5398aa906625352302cabd13964be454e4397965656cc58443959e9e42240dc8ece851303fc6de8605052104a62dc8eed240207ec0fc81f7072a02e4a1382890e2e511409c81290a825304a4785892a3216e438b8d25072e46a44cd92d29c43388486743b58b1648149694395851204dc77642898a8216dc2c485b9291e0a2490081fb07690a26ada8eed044e509c2dc8541017a520c1648d252c221c5c90080b903ee0e541448396ab6b15042db85890b72523c90081fb2a3146a61ca86fb0d3a11048d495829ddb529477655b38b8a3c146624395877a1104218839528313bb62dc8717284e349477654458a7e5532782c2171e093bb62a0822b091616dca41801719623bb432e94450962127c1de4eeda40207dc0fc8eecab63028c5c455af814e2792ad6c4bf090956aea0094a503c1568e5438b912a662e2aad0c66b05e956562718ae8aa3f1bd4a8f558f89de138c5b15129a2520c7aa84c0c526b50e5e1cb83bc9e873d0ca845589a5820b7aac0c94b0305541618d82909c5b07eca8243b5876a11126c7c4ef13c92fb68b181da876b0ed46c74b2f97da11924d4cb1916622d744d48b5894e756041948a73118a2cba1d6c3ad1c59560e23d951b08c924263b380048087074402147f38fe62422ab3d5672b05546ea8d8484a83b50740134827904e01aaac1c9f514d21dd45235581950623145995567aace23144f39523147d2b86376925e958f)) (q (ReplayFast.packedGroup 6 0x22c2a092d3068a16d257dc5410646501257cc41520c12bde03a82b30e924644a3d80af065e1f0257ac049059a338a579ce8522320ecc8a94af1a24e443a3ebc40d01710cee3cd87d706750a96152950b1ebd29aea8c844493c349d48e746db8dea1b6a47fcbed03c123f624d8d428bdf383c1d98fd68aeb4ffc42d87c084ab2e4432f8a8716da17141ab81450c7e121c10b871121fe36ac249882f106a46dc420918110ce27ec2f785c506ae085c9f480c525ee473c071962504e215d46a5853100ea017c07a825487cb0814a294391946a2a1c5c88b8716da1cd44fd42c58b861714607427b84f62dac95c8c7284f7171469993391675080e0f08ea3014106be1b4820282bf29f40af40a1960606bc356827b160a278410c9305106a219c8c0882f236e1c4c0508af10722473c06292f727d215e407085670b5e00ac1f241af84f62c144f08219260a02840d78835230220bc8db8af1072217148e780c525ee15649f280e0835f2c1c13d8b05035e29ac4f08219260a20d443390f915e60b14ab18af0858b53cc57c427b835e29ac4f08219260a20bc3e688fd15ea0d548db871304f6569419182c51a4e0d045798af726b22c0497686390c9e2bfc0a58af10b8a473c0628841060a1cba162c9e104324c1441788fd15ea0d54419881b160e32e431c864f15fe33ac22388ff15ee1a3c16248ffa9c22bec40089e111fe1a3458092a5077e0f549398afc91ff1c4c47f4cb9960e06bc535871913c20864982882f11fa2bd413d87050d120b143e58b01276253243058d14858b06bc53587192b4a087c1aa871306a20b1457f864911ff532c42048fd835e29ac13d8151245623f410f95a50e3229f47778351056e1cb247ec651035e55fc53541af842e2c0c4f09305106a219c8c0882f236e20ec65c92b5160e1c3447f88fd15e217140d74cb996064ad4583870d21fe20cc41788351106219c65c8af506aa0bac32092cd0ce243dc9f48af099732c0c4f090ff014220d48c0882f236e085c1658af1072217148e78559018a4bdc02f94771b4603824c0c5c52a891ec638689811a1d18f638682170a0620cc40d931b11061dac646863f0f62361431e8c7519723a3c02f8533287603bca905271906a07c493852b5a56a519458252b5842e18a44f08683160612f4ab58af9106a019495a54658d5a085c05090ff105e20d48db918116062bc44f092f7239e4f8c06283910ace1f04b12805f07c94cb629986638bd603b433152b5a3020e424c0c1f125691ec60a2936a8e6b03142e28968872345e4578427b960609ec582839115f216f4a9c886b106e55ac4f0427b84f629ac26095dc87230e444c08afd13c2031c10c94ff0f62038213dc27b16061cd44f041af8bc206bc9f4427b9606085c2de94b715f22784ab5883504f646043d8930a9303107c1c8827b13c10e464f08b0516061cd4a328a6a84f70e4410a8af1018a2c0c2de88ff11fa43fc66292f7105e20d42b191b72302473c2ac962501c6028403a857900560124057934f0e8e203438d807b046a09ec9ad439195e203141c888c5a9fe58921c8ca6b15fa2bc40628b030b7a1c0410c94b715f24cb457f942d25ee20cc41788350ac6206c8db91810ab2038c024802b00d64a4c39d8af523320e4432347b1843253fc8c6802b018e1c442de88ff11fa50b440e882f00ee46dc4008429070e012c3d88a6b014202bc3a3880d0e3604fc46282eb0eba4f62462c5bd2a52156457847b1897e1ec40508afa8e6b085c38985bd11fe23f4ab58cc5105e20d441d91b72302219c2f08af1035f14c410b8357018a15648e7962501c601242a88579005601d4032856f1092203438d807b26da051c3bf40a1960606bc53589e129c2086458387171a4e02842718b0115e21a742e294b715f212fc5718180835f1c4487f88330f86220c0d7814305d62314320937527b22bccab28273021a182ca7082c906962c1a0d7caf113c243fc41a9181042e031407180592c4a2bd4433882f100246dc419881b0e224fa42e292f707f2109c1388563046a05743c88aff0e6a06ba050c71111fe058410f89e1043214044178835236e219c581920115e20d041ab80c51a06473c9f485c52ac62bdc4c080a104e252ac57c85510092550c0358aff0e7618fc2278693108153864f084ed0e1a0864280883510ce26b457854cb8b8a2bc2a64c68d0e1a56944f0832304321b2492593caa9831624af654ad8aa20b629b4c0090276320a2c7c2e10bfa14b22bdd3690b1d09262bc82488ab73eec848909d200642041b2855b0a6e15eaa4ec29b29a94b2e37b92caa25b460c06f4d83854e360a6b7cd6f2a0e44b2413c02d104d453e2d293e2a0e347ec20e502da0e240b48a789bf229940be8179150a1a7397486983b321e947f6388949ca2d711d420e50e58b8a53822c9c59304a13e3e8b591fd16c93a8e8728ea31f1d43967b48ee503724392a4ec7131799525637791bea3771b5436885b1224d2d4e5a985a5169d13de27b91ba993b358c64e85a519313f8e5c38bb5172e0ac45d04d6f8a9e156c7f143a99ade0ea2a43c551046951b6a7791c28bff127c2af85ff0cb94366375866e9b0f43ac86c8e551b0e412c84390cb02da3f32887c55d074d397e04784369bbf377c72f4675809238e21fbd21d0ce90096166802487d354fca8883f6811b) (q (ReplayFast.packedGroup 6 0x3e6a144d1591e3a06e47cf41d1840207ec0ed41cb83c202820d2d0251f563fec3d9902882eb021ca144043a9760a2499780cf0102021c0ba8043097a12cc6d281a50e32443a0d2d3cf086e36d2021c289265e021c067803702ea05dc23581a508ea02e41f6807100860aec160808329ae0c64a5d81d107560e5c30b83b905360c941f08e671b2a0dd43f2885f084a128486181cb206d12862f58aff0d7e4e4a212c4a101150f861f08fdb084a022c81d905b0cd6104a212c4250bd61afc2ad866b0959109684e902303970bec0e543e19b2a0dd43ef880b084a0f8433081cb094a0bec7124661a0be42c46bd90ac894b072ca5c82fb1f5d0f861ba87e510be17ac1f0861c884b0dd43f19191011610948368ff920d2419412c86bf0f1510961ba87e510be17a4aa583e18f7a2fb2192cfcf1d82104c5808d9506ea1f7c1929479005e3f241f0854f084a12940459051035e3fca252c225284910967e594b921090f8686b90490ede4352192d0db1fa243d46c48e59209e05b484541d1810e033c0d280b907da020ca6b83190536024c26284871f8e187c30b81d1064a32147e74325a492441c86490d30d7a104c2f48661160226dc2b5929683a30a6c5a383e1084a0c9473384a501160bec86181cb8396074459e44a589420bec4df8779229112868358e3520ea41ec2f48c4c884b2d1c14d83251f5a402c81b902b094a3ff2192c56b064a2fb4330905e864b19ac8e581d115d905d6a5d86830512187c42694bb00860a2416082bb1abe00dc04194d7063202e40868617064a10e421284a1168e2bcc81784ad0e2215ac3358aed02ea299a256d01f17a11286a878e6f19151096212950f1cde318458288f9168910965a38af30d8240b2192c0430576213414482c12976357c221847b088e0eac30f861701720fb401b808329ae0c6414d8093133a0c949a184251cde3f3c2508c1f17a232d413dc27b14d1128630b84a109e22c6c5b389f504f7031413d44a189e20282212c617084a407c5e08a0d01424df45e844258c2e10946d784a10d8640b2250cdaf094236b454d44a1a246096482c902f1f5250cc70e4425a68e42dc12c9006864b185c19283e1084a2fb482f8661167a4ebc1958b1d25f227da212cdaf205a2d6c36182eb16a62e7c1958b3287c3104c80f8b7f179a340c50643259cde104c7e74289826e010a0ebcb3b15d105660ac82de83a3072c36191251d223fbca5c915c83973a2c7f691592972447a021c04325ca146c56f404387c204b4021846b07c2075ca5d94010c2e4b9428e848b012651843fd86f50de64e3c68b8dcb05c2072c0e89085211e422c840908d200238e47dc83690bd221dc2a8942083a3478c6108bd303a24be4a6a41d19a064be46e941cb8c2e072c5f691e318422f4c68186c30a49072e0e581d1218e283a0e8c7d9064a2fe419292f918e1072e5ca8be3146e4be4624404387c204b4a5d8037008602dc0438d1d1b260f840e881d703965004245847b29761a0c102861725ca147424584251b96267464184a11cc2361c2569059227640b2021c3e101620fb4a5d940103ae185c972851d091600dc09680430512372c34184ad9ade0ef4730852f0e3a41646c3902f133a2f4ca488e8723c64be47f143e1a5ca147428c94bb006e32dc99780b9019e47ac040808702ee46b4245958323e2201c5af86fd07c2110a144c1d7006e525c1449583008612b23aac0e10eaa05c2569cad309da5652629c29d0556022a626c02f136d213620b884d09152fb695e908f21121af48464b5398e60bac6264b3b99660bac62946e38dc651da349c69304fe4ca2583c035023a47448d24b059916321c2d28bb28513066c1448318845f08bc69a413b83fe0c4a07ec0fd027519d633a8fb896074e0ca5e4b019c42420257fc53b0c391c0eaee870282f316240bc4255946a09545c64afd8c52405a57cc5c50b4a45da0afc7010df61bd4009801702bd02267c380888e831c6489b4659825a24dc8cf458b9e9a0ab4251c6590fc9106e1ff9502869f06dc05041798a7e103c2db417782f205da045ce370116122c830834f1d9a500483f858b07f641e21a7d07d1c6e411c045848b20c23edca5c83fd20f10c564fd80bb938e0b9c4fe408ba0fa38dc045907f01763b340158531062a3b34829825d2b9241e436181bd0aea02847ff821d1f1d0c5683e90471c6e022c83f80bb1d9a57247db94b920c20a6c13b835906920cf41a5835b20f257240dc80a116a6096c2048fff20ce0c545b2824d29be355c38282052682128c83740bb81760d3c1a482c8869f04dc05dce3701720fb4823907d1f6e105ca5c9060811702ec164808b1d9a0d3c830841b10990d3e71b808b1d9a00e4ac99067069e162e7db9047297241f21a7c3ef20f102ee71b808b1d9a02ec830841b0b720d3c30f40bb81163b349e08277208e05ac0458ecd20f200e414d834f0176419c2c583b320f9162e1f7802d280e2702045c29b01163ffc2c5825720a609dc3a0906120f238dc823816b03720ff400287630fca199c83e47419c6e411c0b580411f6e2be43a0876320f22bee0dc800495f301240b5803115f5162e57c858b04ed2bee03583ab2b21162e1a4858a95f3414c83c81bd014258447db907d1c6e411c2dc83ed29722be22c5c0a1037241e21a2d6110141022e57d90530b16) (ReplayFast.packedGroup 6 0x1c5468c4f619b4a4d8a47bc711138e085c9ea864105d6050c38882170ed61f0c44188f702e24dd433889fb021a09cc30582c906960d2419e8a0f014227fc50589f926ca1a3c41b8cd889c3052c1aa8833105e206c39784e119d53d7e5da8a0f00ca2a6a3abc34b0ead3cd629e86d30b6215742964f2f814e028239cc2c309151ba629d86e90e7246d2792c41519f93bbe0198e7f8a7251a2626c24f189a2d94290852702a2477a73eca71244139ce2dc8cf32731247648e8b91186e16a46244df99ce639fc73e8df91bc215cc72944c389861a0a775c19b067e0772340c64b0d0105ce0328215106620d43b5918102e607c46d54ecd842a028c0c6832b01be05ac0df4ec1864e4cea75bc5a524bd3aae979856101793aa631a848a9d3706e43314e99831a0c223dfc7bf0f813a3e1988e6b822a2d8a733c2730c1604341644e3789e2084c9b291b1038931865d98b4518c2321c52792b91801388614f808a9c3b2a642b58a9680434e9c01094ea9c0328a46188b2318464ae45eb4db59b6a2ec26f9cba101462cd267bccf720e136d60518b429b5b285c0518b0e9b570854964412781a6049a6d1c20f25f9367ea5b856b2929365625f92c69b2712cc32793709b071c5431495728d8f492c3634d7b81da0a7c5834ce385622d9a659c2af07fe1afc6714b6399663d846bd8cb31ec210247b28f6b1eda32cc7b08b631ede360c7924cb3996637ca6c3d46f1b0b46843ef887c9967361c7b68b631ede32cc74c83ff1b0932ce5b18f6f19663db479293131e9d32ce75b8cb29b0f0ecc7b64d83844215447b4847308ce003c16c8f6696c737cc5b184251d312d8e7b68d831ec2150404985b716c636167a794b91e49360e20a8d7bab8e3da236fc6df0d8d35be1768e6a99b30d5caae46e38aa21b8a62cc66b001d2d5e2a38a76969701dc2bb93308a9717ac2a54afb8bd64cc22a5c5830a95216e0b58afa908f1904ab248258a6a4c723e7c2b722c506f615093ee837706ec7b78ea9037a3e6235bc36901de362a357c36300960ebc98c45cd876609aa2b9c3f910b501e629b85eb005a2d5c66f95470d6e1abc3ef80790fc1152e1b3807f266109ae01a8b5680f32094151820f030a360c0c68cd90bd603b4112803506c609ac18585790f0e011468e854b1201011602280790e3509ae3208355028603b4112803506c61f443e987cf0f86220c0fa884718b24b34065854b0baa15cc13585cc90b709742bb8077238e216c5a54d5f84b20bec03f82489a9b199c3f487450fbe20341d9855100925204a3b8e8727ba54240344d4b876657520ddcd4b037606dc78b4d4b9dd606e48774d47812a01640084d439a8606ec0dc8ee89a8754b48764d3581de3a6a68ed5b711124b3268ac41d0872531a671cce30a1e465202bc05712892d5e5ab86e89a1f15042dbc589081616da639c5350bd61b046394ce38a6e1874919887c99731024ae34cb38cc23d921d1c3650745320e3f385a70ccd31ce30e923310ed213e024802f0766213c2d38d9e989b537ca274bc19a021694385925296a7061c8ff43e5811e2d9495694df07ca1c1229fc2571de505e629f817908ce35aa59ec5c504e11b7e37290d8817b14b405e8cb10dbd0ae615c94c496672ccc1f883f507da446c67e83bb22952cee16091ea96672ccc88483fb227d2cce1f68cfd077644e21dac6d7076904ee100813a960b130c2224b018a6a544a300c21f0c01117e291845e8b27164c94d43e58e020f9257cc34125b12ba62cc912295bf0d9c6a649bfa9c61212440c5871101230e3568f34874b0b041d248698036351a22fc51d08bd2136196924c8fe30fec461467d8fe22442247c19d258a4b0c1ea8c890df61bcc37e953103421c3422384591032293463f843704320e1c33e821b091e2b4233ecc7f088e4aec1058241126e02c456881db191a11ac238867d190d20660fd92bb13091fd6268881927891f660f78ef08f7b49c49c84109821210723d9d28119090ea624a83a88f174e542624395a88a0e5476d81b71eb10ed62fe83b48ef308ec195918a8e631c2c57c46b98b6602f4893462d8c5a405a1f7c3ef1b4d156e07594570a0912869f59624863347a4aee8596801f003c7be84a11f420c642ad4661807205d22adcf2f001e3df42508fa11c023e7c275c049005e14e433383b30aa21f7caea8d9f11ca15f440685d7042a530ca3b44ad875e4a7ca2d8868894b15e403d44a18942109475544a19f3e12940078f7d1c02199c2508f2e894b15040078f7d07da0fcc2db85891f110c9620c8444801f003c7004277808209da007c00f1f4201047ca827787765642007cf9f064a3aac2a3804104563e5479780490a6200ac1dd8cfd08ce3e6c2048f8d1f1201dc007876f04ba09da0f9c54703e509de13b8f7089434c4c7af4425a782584430f43e1810e00e405b43258a8e07cc7ca400f9e5e15442bb807707f2003c9b687910f1a1d3487e9191015e563419285ae801f3e6c1fc80770aee003c79780490d723e5403b83671e5e01242a8822108ce3e34a21876f0ffa1fd43a28011204201a403580f50ade03649ad400f9e5e01242a88221075633f47ca84150812105c2338f9b1f423e247558f8d06ce15dc03b802b001e510c3b785e50ffa022c398874f002208d4ae080e705963dc413b8294864b13ac7cd431987f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9e9019022874716cc36986d7081618942e7843703f60d7a177c6cf1f550ace0f08dfb0bb50aae0528f2e8467176cad780a081bb420412b9002815f1c5c1a083e4815b1914ab5407d85560aa400740699c8600ee85a8fbf007601f485b80690f724252034c069007601f485b84251db235d42bf90b280d300ec03e90b707560ecc79290948077429c38e803b0b6e42da01dd0a70076198476c403b80d2036406d803a80d300ac85380af009202b403480dd0e7501f62bb807c807700ac29880491aea429c057803b01ba1cec3ef884900d639fc84a83e7213e265c047943b200e17541b2802b0a621544024822100ea15e4998883f12c20acc63e819128f50376853855123322034a4080dd212a0f9c84f836528fa113c08f40dd86c6113c119403ba14e00ac04985991aea143c01d9095291257542ea80dd04b608ce04790068077429c298804907ce427c01d85d50ada467442485cb282100ee85383e7213e143c04985991aea08cc01d8f7d05dd08ce289850f005601248cc880d28fa4feca439481023e052c12d807b18f902be1d883b3213e0f9c84a40ad8056429c024806908361cec84a9199101a0f9ca40909f28fa047c97780751006206c210407d815a02bc1d183670a62154402482210076425401783b30cce540c2be88e51a961f7c10a85d7101a521ca408143018a4b9c1198ed91046010c03e82d708471d7438d4233a34201dca37844d19fd00ee020803b09163b6412e90871a460ad480c90b8815f02b41d183670a62154402482210e3a1e0c3f38667212a00ec2458ed9005601dc12e872b210e527c15a82d701da40fa056c3a306ce14c42a88049044235d4057883f0f0620f43a487f723221f9c3d285ad0cce521c2ea909500763b640158077046651bca05872b015a563406384290422063c0a38808815f0e8c29884230baa16b442c87e70cce02ba1d1c3f907463b62211cd7501ba02be84a803b1db200ac85980af217217a42f5848b215e40fc23782b5040503762a883b30afa108c06e43a387e200ec84a42ef8a621452119c53104420ec46ba802b00ee0fe411982ef01a2172c1d1844d0a2b21244299473084616ba226c5e500960d948cc91a10e3614549fd958d01ce42bc2438ce8884718ec345860d0e1221046ae43a387f201dc01585310442153c02583b106ca0e8c41f9331107a4cac39e873b0e8e1fdc3d287092882562ca05958d290e08540c4868d120110860259199101a14549fd8ceb290d08ce03b83f905de1084211802b0442153c02583650a624674a4093ab0466175c3c8878d101a1e940a487430e9a43f48c88849107a5104ac5940b2b1a16bca398643089a08540c4868d264a1fd201dc71d082e29dc01d80b90916066455b40af80ee11e416b81b9015e1d1c8d0944308da42ba0e6c1cd03a6082a791c153096a4b8274bc2170e22140c419881b26361dac31f928d076246fa4c0c9f91302282a6f8ca97138e4bdc5424d8d8e2a241a6bbc18d10452d363828311169907560ea8d769a1755542814d09a62a07249ef42b7856e36f2445d1a90da617dc79a47b9882a36342dc8587131e122a3b6c55d07791d7e8e182e08eab066c55b46e1805a0b340b580ed02361d7c2d5c80d030a51649b644eb8f724792185c18d03ea1f4c185437586a245ec354934125390b5e6f885ab1eba0dd474b82d71ea200cc7ad8fd71cfe1fa43a287df101a14e47ac83fd1f5a3c8c06d8d4b009251dca40806b028613ac43a91cf0eda05c22d5cf5b0a8216dc7a98df10b320dd474b82d71ea23d646858fd71e4615fe03b95850fd21d3c0da87df2342203429a803307fa15440248d4b236651dc684857d11ca1c3c06c81430c8217143bd93250afe0f4216bc2d71f6e3c9216bc0410a8e0dd474b8f591a163d742008f5b0a6237c43aa825b04ba08ac7a786e1056a3c8c35e8f410442154402485eb11163d4c1b380770aee1e0c41e878705ae43f43d2885328de563468485ab25d613342e285d70f5e21723aac7551ea6222e65c8f568eab1d5439c888a8eab0dd43aa488b9eba15dc1ba8e971eb2003c44588532342510c7aa84671ead1d561ca81ca86eb3f2c7a88755084a3d741d583748eab0c947e58f511eb63f5c7ae83759eb20fec29c83750fbe1fa440687450eaa37c27ebc3b31be11d5695887549f972d5c7dbc3bb1ead0bbe177947c9f5b46cc7914fab8da61c127d4c2c308211d560498f5b1e460124a40947700d201ac10a80c502861d52775c21d1dd53d862f582a72a8d2d3e1ca85da8d8f3f9c38686c6962318a47b049ed8b6218a42d99376936718a468c48a9a5e63d944544897884a549244ac18d047626ca36fc20f05da4f5a2edcb4f0bb627b2337d3f10141176e05092f91621176638585db11061b7c33788970dde17622edc70b10ca22542ed4d3b9a020ccc8e68d3a9f43478441a88670ad63e7e9fa80a09f370b9c63a4f958de60d6c18e4a799522028c53c4f8fa25a50b27c6c47b0c06560a7c4cb3321e53e1e23c86d89efb42dc85984011db1298e50688f791ee27f24f8c9f109e2139c5314f718a7646927b7c5fd1a46005c9d64f6d8e2612827b5d2f305c93da606f91832ad53d9e06284a087230e445eb8a2925f230c27b2c6d72c5e18d4a004633825a4822171d5fd05c5189e31386330b9d341e10d8d069a33) (ReplayFast.packedGroup 6 0x1c446a680d91a3a4db2075c04901324b7c086839500c61ee403c8d0f22d23d343f487670e521d3c3ef803306c6095c03a8cc3211203ac0da8d4d211506b67d182571f71026603187b900f2343c8b48541293e0b5c01881af037206b404c81b1212e402472290a9217e160c7a687df047a09cc8bf8d4d1f8108f629d836305ae41041168fc0835f018c2a0949f05ae1ee468780790b3208f4138823f035e0a8c18a82a721863f146bf90bf1c960aa485643159aaa389c81e904120863ec4154c3b30afd0a8ea3f909c835f018c3dc8541293e343c11e807904e206ba11fc5410d5a527c8b4823f035f120c30381af22c649a211fc2d7006208fa138c6ad05ae00c48b4829b056a08fe11f827121324274996903a847b01e40318541293e0b5c01887b91a1e45a411e829b056a08fc1388e3b2126400c7dd903b06ce01dc11180490ced09c616b80312bae2c1c00680eb01da35147138fb1208606d46a6423f85ae00c43a5874f0ec61fa408e80ed1a8a022cacf903a847b018c2a0955722561ee4a4f8d0f06b647b42418485092e3422079c54123523ea436b949b06d901e603480631d861ee403c8d0f1db63b8476880f305ae1504972949f1bae4e0c76e829b1d9e31cc76240f39bae3b4476d8ed51d863b844608f4d0fbe468466a8ed700fe160c1e7841f07a2131c8cc80350a76088c079912b2ab20ea47bb8ed31dba153c357859527f103ce6eb8ed11db63b547618ee111823d343ef91a119aa3b5c03f858307a2131c3f2885f0fd233c43568f4701e606bc76287bb054506be15a8cf902ba078a079ced71e9a1f9442f87e90ece1f7c8cc810d0a760e547678729055e3b1430e85091cda33e42868c8d092a4fe476940798f7214f476d85b71daa23040348dd71da23b7433387df234233542348ed680c708fc03c80631da101e611f8dd704e208fc76f853906c63b0c2bc8223005e0ecc03c8f33297651c475885510092213c21184a905525204762823d0bd60b543c393310e7603cc411806a80f309c41d9802f047e3b7c29c83631d86088c91f831500f251c469180171d6201240d78ec501da12a4a40823d0e361f7c22744a9876600bc29c8791101a1f9c227c84906f2169c2b64423876614e4a3b855519061e420d7cf6f2a0245b432f82cb0dc501e611f827107660c547618edf247e0c8c66f87df00f23b140d78eb080f30a9c03c43159dbe48fc191829b05860ad4a3880791d8909c676e823fa47e08fca3887390586348ca5d92a9002e00a416b8eb1281e48f4138900b04b64302138c36300920ecc138880d28ee0b2c8b6831504b6330c076904484e31cec1384315876601241108363201a3fc44278e7f01da025c932423f847e4aa4031c06305eb571c034423f847e0c5472490c105ea3ccc4d582cb089a3ac217ac315201a01d4111837323824304724803306c6337c3ef87e90fc220343a290211d622d44024947705ea099c38d958b01b61d7218ac23f07fe096c709900b0cce1f7c40682a905ae0ffc33387e120421f7c40683b30a7600cc1b18eb10442213c024947705ea036c04b80d908450aa64d582cb28ee3ac211fc53b00660d8c11f83ff04b6384c7f882250bd6402c33387df1d6215446a5859d0f0d08fe82285eb201a088c724853b00660dcc1b190c123823ac45a880490aa208fc3c287870e8a09c63ef958b014e0de20d7c80d0aa251dc0d782cb03c63b5a031d23f09161ce420482b505823ac4a3882d70442018c76f8dd71dba3b547618ec52aa214dc016836700fe03b457d4063844200c4031825b2016384c7f8900501da17ac1b3844e80c7088472490c1201a4114855853301da152a02ec70d042e017446b863b014209c44fc8981141601a42e2856b1eea25bc506883114061c64a308cc910de23c4191806284e30174386863b02c223dc4fe8a0d0e1a017431d871911ae02847ba88330f8601a447884b313fe53e4503405d8e1a0a6c0b082e700ba0c548f08835230236ac0628b6e80bb0174050870d1eea20c443782ed0552085c50689f914161c64a3085c512de23c41918a0326e63324031c9ff0c161a3c36484b308d213945038a09095254c41ea8a0480bb1c347ba8831235e20bc8db82ed05520b9c10b8335022a22dc91a84f111de1dd43be811100c601740f7818b141a22bc45889f9141227fc38c86510e561f2c3c8879d0b7a09c413782350a1647ca154c70d00ca47846a488ef105e20d404980a10f9a46046d581ef03e2031464a810d053e0aa45d593cd16e118ee0b991e08b5f28345ce8a99146a47f48aa41fd979a07f45c845ad8d1e09d419483088afb06349ab41cb821a06e40e54185a42e32142b584128017061440682cd195a002ca4345158e0217fc21b403f8302010c01f4513802a489a01fcc47007d129e01e8180807f129c10f803f06bd093e2218513088900fe10f8183029e060442591ad23b61bdc01f8d13074e1484021803d135625447ca8445049e4a0a01fc9770302398401f8443088a2544289c3d9086d129e03484a70302212ca5d89ab21d6412c87382831f99143e6458b451a5a321a253d4d3043e22b4577850f0306087c1af86f70de607fc102831f011e129a287d1ad043e0d7c37986f5252620a40ff814d063a5344899444f805614c45a5444d98c621da214c7810f5609ba210c2b519dd)) (q (ReplayFast.packedGroup 6 0x282c8f088330f86220c31d8653ab9e2e6a31dc2e905ae57cc9a245c9857e0db223dcbcd06db13040c04361857e0604191821f06c22e441af86f70de6349c5e7804d178656948fe82bf141625244a384bf17624784419881b06da17245d2899b17360e243238bbf070e05ec0ff82051cbe0c7a1b6c323057e482405043618646087c15f9201179e0cd419480a11dd62e9215fc12d026202845c882bf06460cd44568bce857f087c0988b91025a028408682bf06c20db423d8bcf141622045dc84f104324d9441891af126254dc3398bc7174a1aa49a0447b825a028410f8a0b24020d045d2818d1de22ee423d88b7179911ee43493fd2afd0db615f836c86c30afc1b0836da3fa1c344558bce86c3043409680a105b62f1c15f821f02622e441b68bcf06c211c4916893086db282c440877517722e94940844286c3282c0268bc323c220cc40d812d01421c5c22e8907174a06347788bb906c2111c675884b17350d8623d840f29090afe0988b91025a028408684c108d647f416d8bc727a62e943ba8bcf0d3a1c5c5714287ac3a54ba026c04d152e087c4bc404d857e2f341b08a0b009a06ac0b09611179e22bc15f8bcd05d60a1a1b0ca0b057e2f345d88065273e0a1a15fc0bd17620134b088bcf00ba55dc5c8428782ba2e6a0f6d611179d01360268bcf01420afc18a8bcd11a220bc3e6883311061f0c3b5829b0e1a0a1c5cd81ed26ea1904175810d04e619c430582c91162282a143c2871f8d0c56327862f0e3255c215fc0a1009a2f3c5c8952300ba2f345d880bd8c9e1c64a31404d817a2e44026862b062901365e680bd172202848fe804c83db0bac6d1404d841e121c0f68b9b03fa1dac87f882f106a20848c0899b089e2e945e38a0b031a1a5c02684e709a2111c7948bb11a92019407181b724c507f641982bf089e2f1a0f6c63506c20bac3b587c31b464dd4086827306960b2205ec8ef053602840b0836d06460c9c5d2869f0f1202f432d81fc817b282c477871701420db41918327174a1a7c3c491fd0c762ec42588bcd022a083c4c18bc709ce0afc92181ed027a160c90a865324f202f2477c2e705da2e6c5e684b327a10db6505811505360db45e382db1b0647f21b6c16106da11648fe81fd0c763ca45d8428784e60a1c6948ba4916325244a38b91287e22c245bc4bf29e6212c0348b9105d22e6a458c33d174922be54b863d1b7e01a244ad34527764902440c3350fb1160e15580a3177108ce11985830c0d01f603e8f4290ef15048f64803801e05ac748454b9ac6152a3fbc7f7100652e43b1473193b6277c4e389cf0e6227221b6c4b306d921a638c867a90b31564991826e8fb31c343ec937a90a713c4a1f80a30389212609695c489d34d648ba84e8907b04b468345ed84ae09742f647998f3220f241fc4410886105c1de483d9bca53647444829a742487492041ad835a0b92411c42b083920266d7806890073ad475f8e9319a63aba3fbcddb1bd637546e7866b1ec11fd623a8682869f09741a747e781da0b342d547cb88e606023ddc46700d11e9623a80688f1b57f417247639df64e1c77b457d864e15f2005c2a10015072e04981ca8ebb0cd445b474f829e05ea38ec02f1a9516363268684854b1bec38e407d80fa0a92046c58d01191d3600a88688e9718a46c646bb9ede1aea09dc1f70275156e2c8852c80e701cc2ad474984422bd23a3c60321411ae62d886b88aeb096c2ba473d84b22bda393c5d721ed1c8e2c288808e3b1bd447e46af8b6646ea33dc62d12b119e61a893d3276119de16e820a8a1f143c5274655814629542d28a588c872e641748bba8c0f56c451545838b0608ca2cac2ab141a02a44fa4583855602a44fd457f941a0ba44fe454b993a2eea285c9af26ca07bc4ca88308953028c939925b2615125e9cd91b11325113e34e898e884713b49dc43e38e1a53a20f6c83310621dac8d7817103da07021e8c70d23c10a365528a8f051a2b6456a89d31a5a176c2d285c50bda34ccb0d823915960f0c56943a9866e084c27885a51d6e1bb4af1436d8c9e260a18ac7152ae50aa6a7882c8851b274c56a82a915ae1c3c5478aa52c22171406285db266e4ae414642a995fa1112146c59915f22b2a138c33124ed09ae35e90c2847f569451a403b9c6200ec0b58e30847b55646a7828c835f191492241ada43e19546e540eb87ae1112072c71514e21c1206ec71514e2241a055d1b70f9a225204cc6790cf647b203cc5eb04d5018e0318d0f0f7202648d494bb00f23ea407282c30dae03cc00b81c914f6193c1ad91f480f30264a5d82d700c646a43dc80791a1e45a42cc81af047a0e5406e80eb2002088c03a8675015603bc0769085207217ec15e810702ba3542055c36300621c8c393871b0e921d8c3ef80ab022e019448940eb835e095c80280eb035906d60768b0681d7095c6a082a92015026603187b900f2026406e807900c602640d7802b25be1ee468791690a82166407582d725ca4e0c14d8315035a08942f581b4847b0f8c84441b58a760d8c8d287df0fca217c30e86ad0b6a15c43c38551279103ae04c8079035e03ac0d641af9c26095c71c40eb81324b7c086839500c61ee403c8d0f22d23d343f487670e521f9442f874f0fbe203401980eb2002402480286c1055e01dc57f8509000a141447d81b50a1a) (q (ReplayFast.packedGroup 6 0x1a9e47c9365106246bc278932104b63c0234fc63927cd19c62598cf8809f392471d804f1bad18de66380908af73a9474f94ad1d410226044857a88bf18dc22f86f88cd30a3408a85da8cb72ccc8a14653885645aa22bc06508ad18ee23c86828c4f11ac341433b80ea0cec9a7461180ea4a8c12345f3a4e64d7492245f1976a23e45d0454b896e15ac2a545e1a5d22d922e4c3ff264d0106020939c8b07189c44583a287af0f5c21b457d83ea1eb459e454f8b4613b4a5445178d3a4d02285c1ab06a10c76353831c89d7170c27544fd8b8a13ae38785e0809f013c70944d38dc61562088c11110b11326277961e89131904175956488f707b4b04445784323dd49388c94889313b48c2440f8e1a13b49bc44038d3a1d5a0e8c2172a89049e06a812703a10f1e2dc8f6501710f1619a8e6a878318a46d289b3279e0394222433b8b460cec12443b7974e23e45e843adab9a0d421c6d1db22650e162e784d486e30bb4034436f843e56021b4c369075a38d21b4c3af0766418a0f1c1e3114e057499e429d86d20a742f980f71b510d8616685ab23250d0e6208b62864f08449b291b110a509a60f6804483fb087c19e835f0262483c7ca41ed89e2142a0e6ca5119122ed497c8c02838f170c389881c83171c64ab94173984201a2099cee104ba423a071c2cd09d503766dc908681970c7c6e491288137365c1d34067839a0462026c4a72629010668788c0800b151c020822b000a3a9c23a8f0e800b3c3c6f380051d9201341618f1d0bd603b476e829b005a05ac04d83ab076e019c0258efc8137151c020838508ce3c54785811b1a6a1d9426488791e0622342078f1a80cf00b40768dc4809b001408684730591001615a82bd1e3a3c3c6f38ebb0092088476e816b005a3ba414d8f151a861b0400287610eca1c8443c846700ce142478586690d6e03042504045826606ac06e804d1786038c54b8145008a282c2c1809b179a0bb41758b911736266c5d28d7716f9026e09980dd1416038c54b820f1772026c5d880652a5e460441a92fe813704cc0d580dd1416160c5dc84bd035602e42778f0c808b038c54b8133041e03745dc804d178605144a4894709de071c0658bcf26ca1c3441c8833105e20c4089810f0ed61f34437928d01362f340c583530d1e31ec69492d5031a0cbc74e88a527de0114438409b841e4d94419876b251a20c43ff882f1042220c40d8839021e044c38684ef0c7e23ac3068611278a4c6caba804b0762153c0b98457102a204400887e50a2e026c1bd83c7080505ce944890b078a2582065c1c7172204cc06e8bb909de01345e180e3152e083c0a28949128e1ab42278bc7031e05cc5e691fd0c7e20a4920924303fa1da44178113021e1dac40d853310024a3498d84490c3a012c1d887ef10e20f0426980cb091105ce0e38b910c6a04cc06e8bb909de0d2c38b80e3152e083c50586dd09fa0dbc0b98bb0838f04cc06e8bb909de01345e180e3152e051408a9242826702840f680a102662f34abb8b9101c62a5c02e8bb106c202840998bcd2aee2e4438c80e3071a2a5a0d9c34311d904ce05081ed0e22038c54b8217009a2f0c06e8bb9028a17c42768833110635bc5c8834902662e6c17588952486399c414413381c62a5c06e8bb90be201345e187111066220c6b78b9110364c6c1c3882f104213b410b8145133655b45d286f706a604cc5e38ce1252a06545df83bf06e21cba099c04d1786038c54b871101ba2ee42f88833110635bc5c8956d0de6206c9e284471a2d03760e381b3179e0374388804d178618fc0718a97028a0bb41758b911736266c5d28b7d06a604cc05088d109e206344178e9d0f9a4f9c13492d482672adcab68349026606648a241b381ba038c54b81c705da0bac5c88b9b069606cc8d595172401071e06e80e3152e01345e181c71d2e2ec20e3c711042e05149ec8d9b191a043430584471a7103765e681c7179e03745d282bf868241ca06ec1c7179e2f3406e85c9172103765e6847b0142071c5e780dd0ed60afc57e8bb081bb2f3423d80a1064e038c54b81150c761b940e38bcf0eee1f44a9b857d1d322f1c5cd82730c520374170463b838e2f3c5e6847b0142038c54b863b1722194c2738bc70f2a2ec415f876b10663dd215fc0e3152e04540268bc3042e051415f816e8ca7085c27f91b11d8118ee5e681c7179e17261a58b10838f2f3423d80a101c62a5c10b83ed0e1a4d94278882f10621f348d7886f03163b04197868f1a5231ec47c81c525aa22942f5861b10ae468a0c5c04d17864d94419881b0e1a2e940c58b91067a266c5cd8a0b06aa33ac223804d1786038c54b814516fa0314a728bc71b22525a0c5cba5009a2f0c0718a9726ca20c48d7882f236e20cc3b584f10e32085c0a28949128e04543ae833511ae4d9c0b781c7178e044417381ef031600ac3548b9b14fa16f49e78a0b16fa09bc30588590af21b3223dd5771722038c54b9611179e01745d8871906c20e361738b9b0ca2518a1b0c0e3152e01745d884bd00d10afe0328a0a81c70afc23d82bf0ca617245c88a0b1a4e2f3c0268bc30cb60afc1b08b63285a20d48c08833103620bc10c8949128e0d540a586470c762ec41c68b7d018a589439780e3005601ca32dcb91069222c4050463b857e48da2e4c04d178617245e691fd057e) (ReplayFast.packedGroup 6 0x39720dac5a502fd021625d8043010a0fbc0da8cfd2b8e48dc25243ef8cc239441fa8e56836b393404280350a6238e40218b6307f602e40d581b51cba19ac64c86870b1506d60218b6300724e2c8fb829b036a38a2042c0851c2a00d471c804316c60fb420684171cae394472683ef0fbe468466a8e53099a39742348e54810b38e40218b6307f600d40428d9d29ae0fb420c8e4d0356584472b8e5b0a6a35ec71495011cba133633586bd0b150fee0218b6307f612ee2128e5a87f738e480d8e5d0d0607cc726865f1cae1af41fd858a896f51bc7284051859a0144a4344ad86c6483477744a581ba0a321b4c36920ba41541d88e2a891f06543b440f586ae46dc40b925912c654a44cb93c50f221cbc07a872a88971ef487f441b954608ec56443cda3f24b6a1e3c0a7081d0d0e1118260841f12ec8d6417f97620f1c0bf8b43041e32042258a4d1b6a0d0c20d8c5f16220cac1e68c86868705fc1e3844b149a36d44568ad11762083caa98b4318620cc408a83431dcd112e5d8817f1686322419b870d041e32049da8db51499106e31a845c87fb539c45f43c7949a0c8c1078c8102fe2d0c0c795531b6a32fa154cea51db605ac6f2417f888a05fcb088c8882ff293410c8bb1043a0aa409689371dd6317c196817f18620dae1a4812a82ff083c64084e50d1a05fc260919b26a90aa65688217041e3204272868d043a29341b58c31026e0d240b28c5f19820cb441793550f9a182c154436b95a2083c64084e506662b1c643871906d623c462f436b841e32041998a4d0d1a06541b592cf17fd0dae3e988371981083e1fe820f19121c341e38a4d043231dc1f184ed0fb220c45a1886f06d60cfc62f84b70d950ff6221820f191229344cf89a1091e4a045a1847b18bd083e22283fd03fe07dc4c48a4d0886083c1ea8ad1290a05ec23591da87fb1e5c22c8c7f088e49a438b869d1a1e1d2c36c8c8708e211a4646818115a10f1e1e38c891312113c5a18c31066201121e3c323149a0dac1348b4286d729340d5819d116a1fec55b8ad128c21bcc6188c871a3e0bb431e8c7e841f2ec45a1820f1b6a0dac0f6962519121d4c8c0844f0d3a46bc41a8c3121fe0cc408a8c87037e1e240c6834118bd0dae0628bfe86c339947bc905d1fb2045e0b58116864b1aec482916c84ef46cc7e1426b9e5a097474941bd8752504a08bc0ed06c101c613590c080b7178c2c992ad267d00d684590e700b6433c08b81bd16c600d40388ee921da517c3f4876704ee216c72c4277822e016c86781bd16c601c46a18ee9055a43d413b94bf078d09de0de8b6302d63962038c27721da045c02d90cf037a2d8c01a945f0fbe468420690df012614e403890f50a12405466a83c684ef09dc02d90cf022e14e40de8b631cb205ac7e88049088a0eac4724277822e016c86783fb21d9045e87390f3037a2d8c02d90cf006a09dc1f6840b083243b486f8ee91a860c94221841f1cb205ac1b587671212045c15680ef21ea0f1e23490e286d701dc3f487fd0a0e2afa192c277037a2d8c20590df21da016c867803507560ee44e08e5921b61fa40b5836a84ef0c942dc83c704ed0c961928277a1da016c86781bd16c63ba46a181e107fa176a02dc05b083609dc879441b80b639640de8b6308e6119c87a85e721c5016e0de8b631cb205ac016818108361ee48798b5719fa3ba420481e121da350c86f8a7511a623544e2857700b610fc871846d21ea185c35e8a82887f01dc077931f2885106e3f88e59037a06045b1816b06fe0a3420d8ee9080243b220dc1bd16c639640b584cd051906f60de847521cd06f60de90f308362ccc86f8fd100863ba486790e708960ee421f841f1b0d112e867807706ce396402482210056436c00c8eef0fbe46648d0871b0e4a56342258810883739640de90f31fa201240218ee9005636241df841b01b2036c40a90cf06c614e41ff90e7101e3bbc47287df02ce46643b790db095a24442e5811f18fa096c252476f87721dba407c80f102b32e4873441b837a43cc0218ee90836433c2048cb908f21a0c73790ed0802295a20dce59037a43cc7e8804900863ba41b9841b101f0eac00c876f8856110a0dec7b9219e150472c80431dd200ac6878fd1270652ec86f8049209e43d41f98077101e06f4876846b0ede438a408c46b21c506f63058e6f277e06f2407c53b0a6e433c3f8c7b921e5179e845802d01de17a4156816b02361d9443c888d21d90f1e05c83c711524e640944509a9ae00e41f681ab23ee413c6bd908a80e33ba403884cd884a19847c440719dd2010c5b18035007236247a687df0fd21f948d0876710be109433090f321be15dc407800d079e563487686bd0fe226dc26685090b86179c783400d801a01c48d380b4901f0ab484547efa7ce20ba3e8c4b100d11eb679f8ea704b63e723cac21f18991e065af928b019d0ebe29d83af2856203a3bbc19d1b264d0c0fc92ba88530d5c214476986ae0344a9e87ab0f011d860cf89c28aa7154c4a242cf818a21748e987af059e156200fc01f22620ecc87d475d844e250a3abc4191bb9055e00e8157074d1c861ad8cb08dcb28cc8b380448c7728dc2728a3082830db4260863a827f04fc0a0872a83eb06340fa46dd95c24c1a338c4850ce2120a366ce691cca4adc6fa46b7805e0dea354c5a724b9)))) (q (q (ReplayFast.packedGroup 6 0x1ab404283b9020601341f685b1272e4ddcb0883ab146a05cc56f86e506f201e416b800f1e563de46fe8f811e9234840b640798512430c821807921310a261448fd92236417416681b9163d0a26144808b1c6a0ebc831428999a603b41448e2286f328d41f98567087619ac04580ed09560de422987df1fda1f9c74544ab8d9a44347ee80770e9110ee21d9097213a3a6c81d443b8876392c03c8e268877369c3f487670a0a10ec11280ed08a61f745838fc11a8e46ca21dcfb11a9a085c9ee417382e610ec3fb8dd71dc23b1476885eb0b9910ee77b8ec91dba334c78e43ad9bca3ae478a8ef529723b6a0b9c3f31d4d040e1dd8085891652942428515010a10441ad91f50c9e323c36b91a90876040c04d8443225655640268419099a080409383ac8137365c8874085809a14f428a80850e2e16c490081f902e6148c2fd85910956026c1d141738a7a040c02680850b6248040fc90270a2a0834381848b0d9e00fc2cc8f35074639840b98bfb19890216245855b0a8614b437d85f923d202122adc7192371150e081853d1a9e1ea428a803f009a0fb43fd835f03ee14b420f84190816137c2a18e610862465c382942f0c9e007408c8a7a8a872bbc64290dd20263b9c3f990cc8a5b110c28ac04d09160ef421c9315002614548dc87192bb6518a28ac04d087246a429e87170b621db42ad4103a62a005c28a916d0bfa5294245804d0a824dcc08191dc8a2b52942458484899f44ac32b42dd9a9e55640ff82dd22520d6c8f641038b6616c426781f90206580a26bc35906b633244df837522f6076a1f4c56b2a6908166018b73142e34b458741c3838655aa094ce01170d01362dc81290dae01340f1c1fb24010136094804d03c653045354129888a013425e8445025201342dc81e307d2509c69285410b6e11741a59315002e0a5c5358205295d0fa67398cf31efe04a20f1c58509ad01362dc81e3088a1a0c09496110696187c026823300fe28d2026c4450a82523c0f194270d0604a47bf85b71a4a1104026807f07d2153478c8edb055a528475243e9853652144af85e3114e07fc10082df0a2901fe7898ed8809b11142a081e3284e1a0c692852d0ae216dc220841f28461ee42c5806907560bb4026866b0a86446489e9031006614d403f9597079d01361f4804d0519164e85994ed2295162e2ca85db1776028c52b41e3888a16e431485b90c6a1b4c36b853d291e33cc8d48d25290652ec75483bd08fa127ca0c81e31339013625f94f300991426272927c8a0f224c0f7961e899b13541eb853d279d12ee1c2820112bd12de31086cf1e6a0e8a252c5991186299a251c45727e5016e047805a887b1c6434243fba1fe20cc44187c30e220bac0a19375108e399c9ec43f58e1218fc4218d6e87e7316416b43d78a5a173c1eb4307a73e2892140c357018a1dfa0b8d3a9019d03260648889107628fc1838a6921fe277c140817114a212fc03441718ad6299a064ca3f060e29a406489df02e228dc034835b07e612fc52843f394ce367c43f8213149223c44fb4171869227dc51f830714d2084c06489df14ce367ca798a50819329a43b887c7147e0c1c9d1814327664dd410b817100920fcc01680ed13ee1b7c51b833d14920634adb88cf119a288c53380c91b3e4cd21f9c349067e28dc13a8a48860f29a41748a37060e299c1a489f71076084c982430785d228dc19e8a49069227dc0c68a67141e0c8c51187d50f5e08ec1838cf4876b12fc45142efa5963aaa159cd0316d907d65988b691656338c59c41cb86a607d20bec15d120a1312075c521074e03ac21b40efa4f6093a042c53d26de173c17740198032393402887b91cb5014600c8e4d00a200647268e3901de10247288e570b3202146ec803516c607846fd848b0536355c729817d1cba185c335846719ca1af45b5417d810a376400c8e4d01de10247288e5716c6122c14d8d5708da394a077c0851bb2395c20080191c9a0acc028c4751ca900660428dd9003201445b181cb1cad014600c8e39010a376401a94bb1cba19ac0288e5b10fa1f943f1885f2322395c48a861480a338e4a5d8e5d0a824e0c71480ef1ca601441da87de81df05f401a40199c7202146ec80350032385412d8e5b0a82343c72883f31ca603bc5b19383297638a472e817d9c0e19ac01240ef810a376401a817d01de1f7c21e8e5687e702146ec80191c2a096c72d8d0f1ca20fcc71c80350a6a01443ef91a1281a131c1da8b6307ea37ec6bd8e29057a078a1facb6306e6021401a8e5d0cd6334c2c58e290d5a33e40f08e5722e619c40c243b58a8200d423893831cba38a40058e0680a302146ec8d0f1ca20fcc01980350a6a469200cce39010a376470383b51cb60ffc72a801907de361402843ef8772110a028c0851bb2107c21584b6803300d42a880851bb200cc29a83731c9e00641bc88250fbe19ac4068e5d00a254a471482cb167d0ed601a8e070aa20dcc11c80851bb200cc29a8599284609841f687a310c60fbc1da8e4f00320de441287df17ce46642e18910876b38e401a80851bb200cca1183ed1caa15046a786ad07720ed21f7c37328460fb42a08d4f0d5a00d470385511c7202146ec80331af20eac00c83b587de0ed472e8f710cd6128a1dad1a9076a3cd21f7c5411c720a6c98a92e500262d8c68682ad1116) (ReplayFast.packedGroup 6 0x69c06a82b52b11035680b81a70cba1c82069c0d30885024610f8d1b02f6483c0a780910241034e011912b2ab201342a083d701a616d42c480d5128a039c20a8adf03f6048420c84390ae20a6c005920b2b06120c2628cf90e3219fc1e48117190a4ec490b89f10eae37dc1b48e710796027c051811d044a17ac2b4856524ad045e011804d07da166400f83ad02fe0ebcad98dac81cb008c00580a3051102be1ca8063014100a62cc95a30089008e0268117087209840bc86d1022e01340118029098a10d40724029822e26f4011c36104c205e436b8323022e01342d985b100160fb41c285d106b202bcb08845d07420e9ca5091d7262a122c9bb8029098a2c0c0b0802302520c06180800f05ae0a847a28f2127ba37ba180c30101160a7c1518fc527ba392a180c2a7055a0a8c71393dd1f61008e00f8e711bba0da46fb802303720a9c8e2830301422c244f28b2b06024cca1e5c5990bba21ac41b8f0526090e861b08d96870b0d840bc86d10daa01342d985b109aa365c5784361869605e2130c179069602120bcc117009a10e408b804d04c205e404285830b660d8429187172a990d86026811704c205e404285831e4a0c6e005958284c301342d985b1096e4dda0bcc179115a13120bcc04d0872045e08b807929e6110a08bc04d0b6216cc03c811702f209841cb844284c318d403c41798c564dda08bc34b00f1026e2739276813305e404c400b8016026c1308117034f53cc80b8396822f002c04d804d022e0dfc1309559225614f48d485c72b32353c6b5928b03ee069c234847119ce53cc21c91f1019e0af41af899d04071c1c03482031d4650e418d8b67239629fa18dc59916263cec2ef426182f2013208bc11702f310e403c41178c6a1a749b194f3072d026e005804d087201e41a5809a80af0ee402b409b80160134205843900f20d6caac912b0a82089c15a88771f4a0564673865c801701340058d370136113c895955904c2045c01f954102f2171c09895cf2379098638c835f03ee171c3418cc91b4a05e48de862709b9045e005809b089e5564895804d1a6e4b4c2cc84c5022e09842e39599033a1364236847105ba05fc5a381cd075e03740de42ddaa1e386420c853f04050986026800b0136113c2628117268234dc969826106be1bd42a082270eba16d42c4959b271a1e04a0482c905ba11bc6b48283968e39bc6304261822e07dc20584de822f1504aab409b809a026404288ad13da1312005c04d06b6002c36b869d0b6216cc1a59377010a01e426294a7137a026c1c2400b89f20d6c263804d07da556404c829b067a0d2418d85710b0e1624acd8cb12682137c22384610c7207fc10082c329420ad4ace80570aa634c41c383a10bfe107c20a865f04c20b74031828306c20f2c005800f1fba045c73443cba0b6415c7158ec71e8a0f2c573885a801714cc9f788712342002c1e58fd2850713e416e8063009a0fb414185350766533c01991a50fbe4684a1e8e0b1cf2002c71742dd8b3201140508d5b04264f8a141c599050601146ad8df10b8a0742141c36309f20c8c02683ed00c60b741418f3f206e334c7fe42dd8b320b742ee886510c6206c3d1848d04ca290c0518b3685bb12946358c4b17ea31c40628f0509c23f9a141c2230b3208ec14185dd094a2c6423d8c1c85072194431881b0f4612341328b1501462872130c09905860c6c2c485872b36118402693410aa60d6c65884df040207fc02b85ff0cbe10541c394a11a620d24ace82b50c72111c19e829b09f20c8c26383ed0b3205fc10283af00c60a0c16e85dd10ca218c40d87a3091a098411d8c5a85bb36ec74387f70fbe14342a88033234246d47d7940d1fc10a0e031876306c20b7414143af8be2028216ec06305ba05ac53a80a313a10c6e2a085b485e318bc38c8f62850738ac73482831c110b760078f4505063c9a15bc2cd0b561f241784289842616640228289141234f45074289ac364f8c376924f17010726a7b8b6a82e7002415b82890f9e19da093c21f241e05ec94189228133021404c8127279e16e403c85412802529498a848b0b6a004c00b8719031603ac0fd84d706bd049e89595590b7201e42cc812702e605fc2a094a5039208141c284bb0b8a346c642961b214505cea52817285130d6c5a641738b7255640b981c9882a02142418495262a004c4034173824e16e420a93c11ce2147c6ee801f1bee0ab40dc8b2b13ca2c2497c8eec824f01e42dc841527820214895883d098a049c0b98541070905ce0428495294a120a079d5870c26143a065c213257d026629e8099237101e603c8443262a00542a0808507724e040798173019607dc0ff920106be2f842674173a62a005c04294c528aa332422d40f3a62a53ec2a0808501e60d641ad802106360c3c22e82dd041501e603c844282db0bb4031407980f2013404284bf096212f423b91b91eca14f42d89397082205b498a80150832040c1fe851082db0954a4e816d05ad040e03183af23c501e604284bd00f2040c2a09557225602146879315002e529422d81c91b4101e602694a50a8250040429315002a00a468780790b624e5c9bb961102e60a2421dd1e3293a0ebe6108379a5f22f4a144c4bf010905ce2a085b126ee0b5c25f816d00c61174288416d8b3201140508a63022a0844b058a9080f3)) (q (ReplayFast.packedGroup 6 0x1544110853919a221f43ef87e1233220348d09021010a38f428f872512222c049fb929f0c7e170c2eb92eb023e1eac03b85772b1a1bc434884ac810b38ec6eb887d0fbe46846eb806907de107c215946f1c7d013e1168e3b1bae384c12d8579010a391c03a85390b324c5c43e944d2206013c2e487df0fc6175c0db81b103720bdc8c882470f8203143478ab4845b021472594bb05ad02167028dd71c2601d42bc825b1c7600cc29c83630b324c5c17a82470492099c17c835d010a3d348908019009e1f7c35681ab045a0d4415a8e2686bb384c71d8dd710ea01d412d80330a72166498b887d009e1f8c0c6873d0d2a172217ac53928961e7207dcdd70f4a0b5c2a882210a62391417a84091c7e03ec725846d1c820b66a668d5681f739140dc8401006216649f0857305b203ec2ba80191c82389c2108e1286533ee411086751d9e4224200801900560b5c0f083950bb6102484183670aee10fc3dd908486370e342af8684861700ac02c8cfa83131714062835704324c140e192f927c64bdc7b6882f1076016402f91b7239e15642bc8075027e01ee03d8189134d04feadb872f28ee04fc3c84189818a0622181c04905a506260c6818910b10b76ae98cfe85a715e403a802b00d61c7c39d873f05ee1e1c39e869304910ade31484c2854f4b5c98286ef07ed0a762b5870f053a21b4444957d2a710a763ad87711b5607c49b54291877e071a147c63f092607c47b6428989e24914418886f235e20bc3e6883b0e1a0d4c9508d29031a07143478f01012a1b242f588e305021cbc06186108507279459592f916110986314800b1a31093e05187130a0d08f63228500845f0ca427442258e2220a2105c00b22bd080e6d9900683c712cc3bb41d58a76552a0d4c70d0891069e0ea80b8834b12e48d64177825a05da0cbc00b0c2d04e600595c28253058478240ada5f202b2017c02f1a9903fe07f822e822f0d4c18540fb854e198a039c03100e502ae19580aa81cf02a432a40e594f22752071cdf31481035629c884e815f01943d840999f4e163a042c25d196501e60968cca809b080440c4025998e093a011c35705a20b4c2be400b81aa01e42a085b50046021402684191d5a018c04c8025001612cc25a828f16b606146428413242e27c403282eb0e6a379c051815d1615008e042804d082a008c00f80e48047002c04c84b3010a110c026841901aa01e47568063082a009401183ed093a126c24a839f086621dc1ae835b0416038c24181390576067c07283ad015e407c12b83e71c3e0ecc81940e381aa01e40058099093621dc756808506b61254026841900c61054011829b090e0fb415e83ad01ca441c0bc82572052038c7fd40e58016026425a802500f216640bf95b304090216042809881ab026400584b10132002c25980250142084c022859927c62dcc2cc804500f2009405082131a1620d443385dd01aa15ac97840d5808a4f8ca9a856b16fd026607380e5004a013403c8023082a121416185412aae089c00580990886056c3b094d32a1e0352073c0e5004a013403c8ead0046105424282c30a82555c113800b0132110c0ad876105ba2d1a072c0791d5a02640268419082a002c2a085b5051e008c67294d3004a0b1ca5082bb01f60a0c0728ef301ce095c70c40e780f23ab42a085b500460aeca5080fb058e0134005828f19ca00942cc80a12762164c1db409980463394a698099058e52841cb40998016008c113804d082a0ef41cd84390832057467280790a82555ca698ead004a121423e82c30ec2127c1018876804b009401140858962002a03cc023069648040fd804d1cfa349c38b85b3001601e4aa69499072e13541ce844280f318d4011c00b009a01e404c871701ce0e8c005804d00f2026438b80e70b66008c2e784630dfa16c4a8f845d02ba0212011c04d001601e404c871701ce008c35781e309a9039e1ce84310d7102161488608804712c4042400b809a008c005809880532bb41968acc8017002c012c349112d002e01195590052002c026802501ce0b1c3dc8807003a29ea073c7b9004a008c895831a804b00a4011955922561504756800b009a10541dc8807003a119404880250f520af48c4402580520ee40058023012244acaac804d100e00742328419082a3ab42a085b50ae20a6c0d4821f098a197c317872301ca2d1c0738025022e053c0bc8129260505e62f78fe8829f50dc83a412981ee0ada08bd14707664442012ce451cc639ec7458e33004a383a073d3b116b627c4031806501ce095c6f58ddb1ba2379c6ea8de10a76154414e40e79c3638947018e17004a3842072c019015e32145ad80d380ca27c2057d1071f9d024619e835b06b21862014c0d3009a039c1bf83bd058e008c75682c3084a54942a085b50b120244057843908d20af414d800b07da16640728f050052045c90b960b2ab64f8c2788c10822f0eb412b81a481cb034c02680e706fe0b1c0118ead05861094a9285410b6a162404880af07560af411e829b00160fb400c8b631f9205ac4138b5b0e6203941d640e780463ab42a085b50b12034c163842501220b0ca92862f057a08f426280d51e4a398206acead0b322d1c1d7901101ba106a069c0232256034c1a4821d034e549409b86ff032d034e06980230a8216d42c4955922563ab402682270832) (q (ReplayFast.packedGroup 6 0x30ba208c00b1e2e30bc6a493f287ef097c221841f04821c4c1f681090016024c5ab840d076e30bc6a4863327e50ede2d2871304323adca5491412c3e132c88e85bf01825524333425f88860904084800b07aa097c0588283843a013212fc19d084a0782120c2190016090459685a504be2c9c597869901260efc44e844284bf0904596825f25022c846998b0884bf0904596871304322ca49e592f5161109060518d2d048231142738d0317c509061208d2d07aa097c2f18c2c84bf34b495c8be2848334b405183b682130c8c08481ab04820ea412f8a3706a249dc59284e7188a4a042f18c3f077e12a212fc2410212084c1ad800b04be0a0c1fb841114560f542108907290a28d430593051066220c21c8a290d4a1164517441186820fdc5138241021206ac6c7849687ef0a0c0848323048249dc277800b0e9628d434e835b0db2182c12f834103564be40368bd90ad610e4700428386820904389810906460a0c93b84e718524ae45ee42838646289c518818d0d2e341441787cd259e284212fc34104820424191825f07ee0a0c51643f78e260fdc0519277018e4c2c2738751185202ac5ee43f7944e28c45088d0501a202ac417425f86820904084821306b6002c12f8093014602a43038a2d144e10842e18a35142252dcab08a29077e227212fc34102120c8c1fb8a2d144e284406880ab04761e8412f43f784821c4c084821307ee20d497a918126162f6a1fbd56b04810a0e61392b917b509060848bdf146603140d586e5042607b496e8c490ea20d040558c2a821304245198b2b2c223124191833f18561a3c4d88c370e1a1044141835917be090462184e5270a484c3e9404da5861bf40ce929107aa4aec0d0804c82130fdc08489e52c2228da084c3f70e26104414183590646002c0849611067e30b45f185c5018a22f495988bb188a024c61c819d07aa08ce21281da8213042419183f7165a0d0420a410987ee2cb41a08b210e261044084823325662c22084c69d06820a0c1ad835900164a1c1ea8517120e07fc26c846d0212024c997843902f62c8c6a48a6e87ef104414183230d5a169469e83f724fa1064594835125022c9220cc32307ee49f427685a506b21064096883d012614945ec935f02f5106619f832307ee49f427684110b4a34f41418359083234cc5ec8bdd04834b0c1ea819d00b61bf426d81a125762aa4026c04d048210da20cc713184a2acc5ea80c5248e10e461143f793ca0cfc1fb4411843228cc4f29611067e28dc1fbc3f714210f069af93a885070c8c1418a33145a279438985c32c220cfc51b8a271a020d4c347886b10c22f0442088370f9a18ec31c819d260a079410b93cd13960f0413992290c922892141c41108320a0a210c629120d1066b08833f0832108461f8c271a662f6a210c4190842024c220819d06b2002c0ed8291084b136c237841c8843106419f961104322cbc61692b317c5106619f8c2b187a031c20c809326161d448db953d17bd1066191961118920cfc615868f04324a3c61b819d10aa4e34386835b06b2002c94281db157a372c923817f06fe19ec67b93a500c624f40ac8c208823086419184110832584420d8c2b187a310c624868f032a031c38693cb09ca34f4417961f04b64dfa20dc41b187e142461d441b8b862664435841b1a02311220dc5c30e261f4c4358d01276e30b494c825b076d106610c841106462cac20acb29164222f4584441186460cfc1a08b2b1652486459643c193963c8c51742b79eea2b0203dc2b7078101d62ac804900ea00ac03d440b87da11121fec12d2b590fde5138d3313f50fc66648b5487df487c9498f6f24350fae0208b4e859f09149f340238b8a03141ab8023059d0f9e9d2802687af276c51982e714750f3e7de856e87972d9c0518a6487930fcc7c841398e62277c27289d8811b002c10e834d0e2e262409c92f3011a1a6c7c2843907d50236005834d25e64b2c4c48717043a181404681de876f312451b8fdf187d0ebe4f985a513ed0e8e1cd80a3073d0e868f18c21014616941cf82f505da2cb21cfca830b4a29fa1cdc9df0b4a276a0dac1b503990e5e009801b12a10e560498062870b0c8c0df437d883a0d8e1ea844286c3208c222430386062cf209fc7131a0a20d44339181105e1f348db883b031e139c10c83570b8a268c0628281167a473cb1389a527d252ac023855100ea0274298813f05a50d7649e83d908390bde60f92f919690bd65e88d5914d10406245810085b301145ba8a03127206241464287877a47bca0c426787da49b4535424992520b7a116cf191e1226ec76d41b988f21fd20dbd03704b645720d8c4ef050d047e14d923a821714c42aa40fb85b23a22042c3bd1cc205fa03bc019006a42248788b630a524382027c29b22d900360068e3b009e1ee4724404f801a38ec0278dd703e601a2027c093001a38ec72380fb1c090036006800b1c9100361b98e051c8e15441108e3b0a720d8c027804300724ac43308e3f07e215dc1be87df0fd20bdc3c387670bca01dc72585eb0bd2389c720810b001a006415a8d5102ba0a52006c3f106fa1fa43b387df234215dc16b82af001a56341e784c7083e33e48b9844280ef010c16b80392ad24e2c8fb80190536389c0768d5f023a384c0d58792809f38ec7238e051bae013c11c8599262e) (ReplayFast.packedGroup 6 0x20c4437883311061f0c3b5882f0e260bac9ba93a3288e122496685eb01da017c2b394810f221e3c3b2885f0f6e047430e82850e4e4a82018c0f5006e01ec54381e1006228d40ee8b8305d6511c0a189fb02120164922883b043224944938b6d056601cc14041dd806e01ec018815d04a9042601b80f513f607844d28b6c806300dc4fd80f503c2086449289270e26042413080310646337411e8b6c8063098401b8b950472247408480a10cbe01ec54389fb01ea07849228831235e20bc3e68219124a249c0ee8b8f04362e14694867301da07140188288843700dc4fd80f52502178c1488b8a83bb168c2cd859f248a20c443791af105e20844009537199a1a34a9592890062043c04a91e70b0217a443891a110161e1c38d918f08aa0e3c67f4109806e27ec0f081ab03ba2db203dc0370436130403d92c7014101ee01b807b172a086c1078b8d2ade2e0c0a595a5064627ec07a81e1248a20d4433882f236e20ec10c8925124e1c4c3ec8b6d056617144d291cf02124fa203dc07b043700dc10d8b8f146a08e40b089fb01ea0784922883510ce20bc3e691b7124a249c5b682b30b8a26948e7855909fa558c04985510092159c88582ab05a5086e51a803713f603d40f09245106a219c4928927043602845b69563027d08e601b89fb01ea0784922883510ce1c4c9f48b6c846b168c2cd81750e261e143c1874521fa08d49be961f0182463a11ad245106a4604417880104320274a1e8cdb19fe51048c6421b806e58445ca868d025a28d410f89fb01ea078492288370e2648c45c6863f19b22db20f0c03704360784b088dd283c3078410d803713f603d44c488b522162e5404984ed1eda2e2405f83c083c300dc543821b006e249449389fb01ea58445ca84ed03c1086e01b80a11dda13bc2738b8f006e2e240058717084228d4483860b0a2e27ec07a821b00da087c01b80f50ad62e1c25f8930843700dc492892713f603d454381e183122db2011d1c9105e46dc41b883b0b8a497c65387131a0626948e7855900560cec17e82ff0502336401181670cca0bcc3da947683bb03d42e28219248a340c4d2882f106a52ac92f88670a6203d42e291b70ab201248e7857904461f34015803703ba1c6438980a1124e2e544d6934f00ea1fec9f3832304890776588834d01410336137826d019a08d20bac5630b8252c2084c2810af201d207ac0370089014605284c8806f00dc5198bdf02ea28d40288381186d014601b8a33021203d455e88ad189218cc02841a984324c3c87f40f582ea28d4388803714662f7c062821912fa25fc084800b248e43fc0bf882f106a46dc400918122f2038402f8059012e10e461e92ab25d603d412d825705d642320bac03714660424588871918921fec028c1ed165500de0288a11021200dc5888a35035201444e590ff106a219c4178801236e085c0ba85a714560d5c2e2953903ba28b495592eb24b20344a9e8239132e1cbc5a98a2680a306a497c8a9d25f201440ba85a700ca2f640f081dd17b507860848037162228d497c81750b4e2f64ab5883510ce460400581c7261613ac1df8093113a097a0eec1a9021200dc5888439072101460288109006e2c4451a81a9139643fc419881b0e2e0c1c005815d145e4c6c30b86250c620e1c1774051821200dc5888a3502ea3e3c12e805083ab09742458051219600d45a88fcc83530424456803782ea00dc0848a3729ba09043198a3704321c4c15b92f517c505d601b8175146e4be45f14175821205d400592f3259606a44568a1124a2272a0d4d2f92c224bb458484e717b905d601b8713021206a410c924525ea05d45888be282eb05d40d482190e26491497a8a3507d22f5a0bac1a9248a086438992f502ea2f640d4924504321c4c97a961b0b8610e45ed41a9821200dc51b8b11146a0fa4514817514562f2c2e18439145905d601b80f90435023604692d081f31c4c10c92452c3652a40539185106620bc418883b25ea1bbc37685c30b8216fcb0f87cd10421e8c3ff81ef03e203040618007080a101c1b383b30a6a05d40d484d107a63bfc3fe90fd02d21e0c13f869301f217d20d4c98717260f4a0bac22304c503e629a83b306ce05d40b4826304460bec00881a907a61fe48d0885f0fbe075466f80f8835313441c9887103a905d63fe887b07a6075426841698f3e092c13140378e2616940f0823f043200dc922927d2c3652a436e883125ea0cb42df85330f461ffc5ec80a703520f1c20380c1000e0ecc1318169049500de3568109164a30d410e819d116607741af80370de605d43c0423f83c228ac27685a504372f2c2e28a1083c3086c1d486ad021207844f28a2907ee272c20a83f713961694a9a856b047d105645a863a87ef169410b93e31421086e2d28439043628b4a998414843710e42d286ad0212086412083f7043604b40ee819b033a106c196960b184d10561d486ad021228b44f289cb0b86086c0968d0103ba218c0cd819d10de289c31d848088233a1c86843f783c2090421c85a50212104493e841507ee518451a44158432042455c93f3165e024c45944118b4a08640849461146a0fdc55c8a9d0bda2cba1fbc713043243fc97a8a7284bf28d42b592f917ad078612f85a504821c4c084800b07ee0784086812d0822105493e8257206a286cadf44158946))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3c6b08320810702e438c81dd067a0cfcab7821f098232dc28991e901061e4c05a8321034645b434040b9808602e410f81e303ba0cf419f8039045614743eb85e3030207cc0bd8153196e4d4205cc0b903e6079c0f181dd067e0cf465b87d7007208ac28e81e98bc6368205cc1e303ba0cfc05c41e783ba078c19f80b903e607740f1833f2b3a0d643c58ac2817302e420b848483c755a40ee41e180220bb465a41db96b6076a0eec1dd00863baa0eec043196e535c01c94970f52020c8fb831f25c61bec37986fd0d460d7c0fc82e5052a08242b081dd08fe11941ce83990885077665b949712b607cc24141db84e202a207ac0a911a6235407a41c9963a071697c8b68837f07245b3411b933600c2014c0a90022046c0498fdf0051046e089828d0016584410e80110152286c0d08ab1023616940ce81db084a0efc1ea8699154d06860088165a5f202a2014c113051a5844054821d0022024c058840d082e00a408ed2f9156100a60058113051a004405485a5076e1494014804d154d038607080a8823702a410c8aa115622aac196921881ef0ecc7b440e195624acc5674029815214942728aaa8023044c02280e115ca004453f80a9043203dc576870d0d1a13949e5882f10621f34437811b00521b2408e946115d619ac01a402995da0ccc01481398eaa00c208ec04501c22b94089801114fe03dc576870d09ca02a410c93cb105e1f34418886f2112046e3468323067e0d243648acd0062182c309891b15d6332456240f7822601140708ae5002229fc1a6804502260384572801114fe2c4408d80930415004600580a90146063c273801115b6031c9be897b023a2bb2008c00b083e02a405184e7031e086447988f503da2bb408e8af9199a25ec3ac9255159a1dcc06080c3000e1f4c34b87eb2532208445c941709a21ff407b801081c3044c14680a90432002c022813902ca06841bf8439113a4e9456d83bf018e071453f80a303da038457687510ea6100c08e8af90f9a20048d78031159a47ec213818d00c61bb4184829f037d07160ce8a1b1312087455b893d269a00c479c8159244906860898045027205945758711051a002c054844323c24a041ea882f159a068420e8383130a2ab402d80c501561d341418a7e82cb0a3400580a90e961c6457681ed14fe06749c6821d03b619ec1b184248273044c146800b008a02a409c874b0e322bb40f68a7f271a02c410e867b009a110a09cc093023702a410c8aeb285a20d48c092dd1559044e046811b15da044c27784e314fe26245724113811a046c5769611011a046c57680a90016011405383ed14fe02e408e8ee7011a0114054811b15da029c1a08acd031a044c4bd411d86620cac0188acd0c6a263208dc0a9011a086402280a7081e044e0628aac821f21cc01840f99c3a2a32046c0a9011a029c46c88db01f208643898a850b8a25bc54d834d13122a54271889b047a2a2a046c0a9011a169c29280f9021e5844558410f8152169c29288e111be08641f184ed29ee0f1c75b86dd10621aa493e8031018217042df85330f460cb4abb8169155e18343c2408d815208640468a9b121a2a12046c0f901520fb4222808d152a138c6818a8481f302a407c85a70142268c54240f987da02a405c82ab088a0eac005852501f20284277899310621ffc203840506e60efc32d8ddf0a6a1adc3ef880d29023af207cc0a9021e13bc6969277066203e2087c0a90a4a29b2054c9c70212271405489d9031e276c00587131a0a0ea441789df0f9a2be44e7869706564b3c4e440a993b61c4c08489c50426002c4e3810f13be02a44ea8503105e46dc57c89cf2a7a2722054c10f13be02a4005874b13ba04244e2821313b610e44e894b70b8a2722054c00b138e04244e289db051a02e405485a709de3c5a087c9c7021227141d489da8213044c38c810f021202344e389df13b627244788d33139d0426089810913be0d3458841098d5a04241cd89c682132764089811b0c161c64ab989d90236182c089810f097a1a343a089cd06aa1c644ed871313ae192408e810906fe3e32084c11b0c16044c0878109006212f43a089cd0e32276c146822f11e2273a08ec5bd0ef5046e272868d13b61c4cb11411393b61c4c084803113ba58444ef861302260a342d184ed0236276434696210d89046eb0889df02260a3427689db0b46042401889dd0c26002ca4591d922b5044eb0889df13ba043c4ed87130226275c31f811b13b2067421c89c713aa0e6c2e1960b1a02079c0f5886510c2210440d86890922111c26e411b93ba0424018961113be184c4ed868d09ca271c1998c6c82270874b0889df021e002c258811313b213944e3839b2299044e0ce92bb2685043e087961113bd043e08989d1021200c44ed88651106046c4ee86130ad619b4375810e823721ac3ed8837023607a410e89d113b61c4c005945d09f60a3427289d9033a078c4eb926713aa01341ea80b10465046e7f3883510ce044e4ed89c711222722087d3ed138d0426439821d026e2adc0b2819d027103d60568a6c80f70ba4423407380e6043c3be4037a48a20c443791af105e1f3410c87130d1e071495086731e0234a419788a523ce0274076824704fa1e743cd876510be046c30d80370f8901ce9228831235e086414481130ce500de3208355248a) (ReplayFast.packedGroup 6 0x45b41928db706224dcc2ae916e819f006c00e82c3006255a4079800b010e02ba00dc04d003a1c6433f864b03163694341835901e6006c01880cd054a50bc71680550276458c0b88063001602440078f7b05423a5412d8f3081230ab4710401b809a007438c867f0c9a062c9e780f300160cf4abb82291ec6006c1d380252b3a09346db401b809a55dc00e833d06b21e9c0c58da5279e1c64079800b0036033c1268db70b2e02441ef8aba819b069c28f401d809a2c4407987192b4a51841af81f703f60334245854703720c541788ce50c5e07cc23393cf00fa034c083801d01d6110a069c5470a421a84971808f01a603ec084807704ba08b46f2410996b627c490b80650b4a37ec0e440fb80162d8c007826b04ba08842bd800481a7002c0dd80f501f63e640698dfe81f706ec0848df91cee03ec6f4410982d601945f689f681eb03d400840cd809a1c641af81f9120a51840668043016a32dc08493cf16aa01f2084c04d20360332076cf3d02d6387a068c011015216946818ab0819b03cc0058087247102fe317803080fb01f40cf40af9bee147c14f8368812f327c2d28ca2810f0d84221404d81e6079402680871442232446389f5075229a404b80bf03de034452d80af24020c8c1a583410062291c11d80cd0152180451e827529b5033611d82130b8a1c4c7ba81d1105e4f8c6e394db0aca15a48db859d019a09e4a3a40af8b8a25d452b83a914d2084c389800b03ee087c94380a914c23dd4273883127c646bc9118115013f54ec0184097875229a42e28713012e07dc10f835901523dd441791b7015609bc9888a46812f0ea4534821324020d0452380ab105e4c12043c0f3009a021c97c81e4810f07940058b1b0e260ea40518d49183e2abc38b88ad043e0c8c93b84ef09ce302460b869d120e145c4988469094213641ea9352809b03cc0f29611012e027c0268207183e2abc3858d48809b0794b08809f043a04b4775808717ee307c196868f0b4a086498484231a7a303c6048c17107a02c4026409f944229a40848d33025a3bac5234097812658440d580f303ca0814084809f012e081c60f896b12da2abc38585a504320f4422b80af248e20bc662810d03de030c3e686ed17562fdc196830901da0a7c6c5420781e6042406280290e26491a084ca2114d204242d2925083cb299460d80c503ca5844aaa924700221284102c0931079079653280c500160f2c5b3962503da1d4465a80ab15f231ba079c0f304c201e2079c07901e658440f2800b168a11442778c790a2e56741be41e5801654ec24540f3949e08640bf8713248a4bd4600408ba9761cec3a2880d10a251dcad082cb059a26ac04540db856a00c203cc443039a05fc03c844503ca03cc1028c851a6e036a079c1e500f211140e6821d0ff61bcc96182071dd6139407942078016010c01e813704a6122c41141e580f211140da81e502fe08140e680db016a06d40bf800b21de3c5c2f68d8083cb0fb40f5848b16ae5492071d4b922a101e6222835b039a05fc03c956d067a081406dc17f1a660ea459a407980f20c8c0e681b502fe036c19f80e301e64e242728d3d0d1a223c93e81e50f9a285c9678a4083d7002c7f59157217a4474a5c8e8881e705fc5fe8d3318b9038e8be8aa906b2013206dc031039a05fc102835101e617143d98d3a80f30c8c0da81cd02fe01e410288911a66218c3d1886f04ca038c52583a927124a045a040798cbe0d6c19181cd02fe0d2419f917d040e01e401681b502fe0734385800b03d63c6c74680db0e661772103c00b0d065774342858d1a46151432780130166359421780ea83d700c410c817f0e1607ac418850283d705fc38587a310de0d0c399817f0e16177c9f888910b8216fc299860f12ba4caa0f3c27b183d06de0db8f1c83c7332415e8c3283bb3a3c0ed801081670c640014027816602c401341cf897e00420cfc2c90061041e38c93cf07e1041602281051eda0114503881313f104165069555094101e650b8d33148101c6089828c805b041c0e79611043a00c40f98043016a500401c9569045614bc28e835b00f2197c664867f0526041416b800d054600b41b684830c5a067c15283ed0a3e46940e687e120420f3c03890ba820b00e4083956900f233240c58105160a3e4a082c0b5007208ac28e81072ad201e4664829306b619fc0e7821d006207cc021809307da332431682a5034e05fc18082e717ca28e4043c0c51ed901e6083835b007255a405a961103e6010c6288087090601e408241a7a20237da082c039033e02c41f6822b0a5e55a47c59401035600c40f98093020a4ea405f81a305ae003401682a3234a1fa43f08767204207740f18f6d034d078e7b68a6283bb078c394904303ba3ec20f1d0c31f8a07761d9856c834f003406485a5238209da0d1c43b006104161f6803904561474a00803103e616ec08284c508ca0eac263840d08760b5c006802d05460ddc3ef87e90fca46843b3882b03461ca48208ff509e5068e807940d2159067e7c98499034d01e60f9807907fa02c42224087843a07cc0218fc704920b8404080870df61c0494587ed0905041e10e8031008602d43fd86f50de600e4115938b0a3a01f41038de3020e02044ab40b583ba0cfc06780b50072067a05ac1dd067a0cfc65b80b929ae078c38c8cc91b4a)) (q (ReplayFast.packedGroup 6 0x324c63a80708067005403e8021016a00540318317006600c4a46828b011e07a2019c0b500c600cc0058098806702d4047800b001a0b5c8b282af211a00d47678fb92102035438e92f916a1005625884bd004202d4016833d06820054019830d011200c4245800b012202c404091571f324adc8ad408181020fb41d6825b01da0e8a058c00b26c23b6a048c4831aa20efc03180311e0a002c048800f0f5a19ac69784391a1620bc41a880110ce02c45b384f103c102c616280b71a0229a2048c03100160ab404882ed022a200c09d85a516cd02461d580a90022044c0388a81038e10e40728108811300cc01694a280670054010833d00620d041ac8323097a02d401683ab011211d45a4811908d64f4c048803d1976035c21c8071006602c2048c00b01210226010833d002a12f41a0835906b612c401680b5011102c6aaa926102762b1c0df8f82811300c4245800b090613dc044809188262d6c37c82ed1a2a018a044c0310916002c83b808905520342044c03101121c043a384390102039c02085da8113096c17080890742402200ac021067a00c41a0835b096212f405a802d001611cc91d8469283e4f4c8b885451a4600542e9889f0872117c44280710bb60eb405180f0804312f405880c70e2e00b40058907004207cc0218cb70906368467686028043031c005953b0016031c01084bf01621c5c08381030122486c676916105c1024601880b1020e45f4048848b18a1041e8be8062816312fc01080c70c5218d4318938b22fa08ac00b94c501620b84031810386f2478a058c0c7097e12c4314863522fa4e2c018863108e611dc010802d001602c421c807102064be4a1a806317a60aa4176946d0a99040e0388f0501e21cdc02082ed144103c63348a53068e295a058c0c7097e18a431a917d271600c423980210e2600b40058add00c620bc2208801083a0efc05882ed016e296c5109561148d02de97c9273181d02c605880a909524be45534021897e031c005809f096212f4063802d0016008430b80110c1611dc7478b5d192e2d9a010c29b097a02dc063871700160d6401080f100b6241c23486310f2e475c0ff806305be4752078c323097a00440168f05016e12c4078810316722d745ac8b1916c20514247410385da1c4408a926109ce4f6c65240f196ce0f2c6378c1b0ef232ba05bc4bd016e004407882130962040c08b8ca914ca31bc0a280c50656063411d8106822f045c522838102c9045e388821306560634935823b0872295464880c5028a041e08b86ed0851040e60d8bf50e2249ac21c8c0681e300b458c84bd005a27cc0838b66818f00b425f84bd1e0a555406380f1020605b45b389f31632041e1c0810682db0cdc9b284f1105e20c43e691af02b6028c3ec926f02cb10e4632415b948a4f1c50f4103820607b4092c6a71489040e59c89f316b2478441791b72a7a2c62078c0c7005a12fc78285a501e234b4aad80c701e234b497c802d161a213408340f1805a031c2d284bd2aaa12c41d489e913ea27bc4f1868f0205031e01684bf1e0a12c40ad80c714be02a45248145031a03c452e8769144503c625e9555149249ac21c8a58818f12f401684b1097e5554078815b2ad64be4051882f1eda46dc0638c1117f255549358439024903c65b48a67195600446388353031a49ac64d843901e232820adc02d027707244fb413393d24be4586412598ce302c52c934b193504260058ebf1e3e37ac574804911ca3dca081c63f0b8a0d5c3bd40b782c2073a058ca6d0073059453f402d805a00e4a928056813304cc8624057807200b44c58039005a0874a3087fb0dea077c00581ff0332066c172824d034648fa01cc349067e45f401c8349006200b4b08800b0916015c00d806305da01e46db883d00e200442b581b7055a1eb441183a48123002c048800f05423a54798825b1e9500ce17380810065015e1a48039067e0d6c016821d00ae026401080b10e0210b41728ccf258102c6245916118a1026602b82cb005a20f425e83ab00720d2424580312c220b7c688803d25820efc0318033010210e401482ed012e02642d28a65183655546b9409985ee29a2040c07105da3272019c00b28d63f6c040803306f61f84810809922ba3fbc2268e908133002c1508fb52b4241ea040cecb05423c7a02bc02d107a12f41a4810280730d241ad802d2c22348c00a8039097a12fc2a2941f247602640814039891600c4b08800b0036197c8ec9171107a56a444f841d02da01c2016c0570756006c32f8043043a00e40168349010202c43198db1088613140ad892a81030eac222405780ae00e41f0802d2ada02dc37b808114d5015e021821d2c2200b41a48079016236c4afe812500ad041e21c85da81f7004493b80a8809709cc90f40478e3e011c025849281e7002c3558ee6819f0d2c0184067806a42341d9908108ea07cc194404d859a0bcc3da8230803b147c73882a106d1006e00e804d01e6002c38c83590036010c06789b9293e52ec9e7851b0cfe1a0c6d2818b00ce36dc012825080cf50bc02a8e2d0982019a075c4430ca61112069c33d0061033e00d81b90099006e00e8359009a1c64005801b0282122c2a38739279e1a0c18a833d1ec63694664927f1972165a00dc01b003a013438c80f3001655a42a282c31a46005c06784f50572) (q (ReplayFast.packedGroup 6 0x2c87f883510ce01b46cf82a700d2112c2b3802d00b2017c5b98057276e0eec1dc909b2862429202bc06d00d200b41a48057043201cc36186bf044a05745bc406d81aa43fc41783490e1a036407285a50d7e015c036899b0baa19949f38b7081cb43fc41a8867106221bc10c870d276e17742ef856b0cd61bb436294b509ca2adc0ce8c0d180a10e45fe40d981aa43fc41a8867106221bc38680730bba177c335957880e7035487f882f0f9a08741a4835f0dea06ac2d185a51242247c02b899b16e201cc9e68273026e0b8a06acaad01aa00c41a48045005a01a41758beb036626745fa832d057a39ba06ac2ed008a00b403440b981722c6c58c80d5161e0364050832306660cb40188b0d29e623b453683fb1615036607380d901ca00c2073d56b163103963098b19106220d443788670cdd036658c80d5161e086438694f314da43fc417883510ce0364072866b0cca0bac585899b161a1a3c9f385d50d8d03960348015014103667cf8b1881ab1c347d040b981aa00c405c81ed01ca13c40228921248a05d441788310f9a21bc06c8b71067a53cc0028b7281b313c4386868f065e38dc78088f91a521b249a488a08173035401880b901b234b45428921123e2dc4197803281b325944b3832717e902e619e899b01720364072cc1b1a5a2dfa06cc0571a5a028c19b8eb3155a2fac76782cd2bdd015e02b8a8481ab03541348d2d16fe34b410c84f1066a0f3437694b716e61a2c9de859f2a462dd4490891f046a17cc21c8b7681af00f442540d583da0114044c70d01124dec00380c3018202949be84f10a0e220410c83e310621ffc419881b0b46153cb0d86dd080e101407b86ed0b7e337c3ef87e90dd246648d0880b0e8a183441683d300d64c6c957930c811f55dc01840878432085c0544077843227e2037cb9f15360fec5e8405787f62dba020ca8b065e2a6a01ec041007a00740bb8475025e02dc005916b009b110c1ec842f011d0106222803d897e007600e801508ea010c25e8477001651ac1d58031007a01041f6916b08720efc0228087008a0bb44a7894d141a06245bf404180625274165800b008a01c489a82ed0f3248145068b7f0dc655ac2e28d6c807b12f4258804308ea00540868041007a10e40388bbb27b62eda01ec00b008604348fe803d077e45ac0388c75176d00f6022803d18ea021a01ec045140e071c5de401d88ea015c235847709663694005806f007a080426e865f00363694018810d0e32332433f8e2d0c9636f400e8bb5151a2e5c5d782e709ca511a01ec05708ee12cc06a8119199201341ac803d26d1013602b80d5023212cc23b8719009a332432f801b0016010c23a8045006226ac00e807714022a34499893503122dca06ac05728c24b9428c813508d6015c23b8da51a2e002c03784b308ea074c07e913303a64f3c32f801b00621c6466488f101ae00745da8a8d172e2e845d793c31759015e262847508d611dc06a92fb00ae03649808e1d1be1015e005803100ae2d2401e89ab0b760074257921b00f10366022803125f64c04a4e85af053a298a06bc35b103e05ca068c93b05b1023e091941c810f2a440e380a881070ee404340779dc6314c020404d9b4a443a012c2c70061001603e81310009003e0228bd1141e232c5c0400580fa087c3a7835f0dee0eac00280250241001610f817b029a1d3c39683ab007e002c1af86f30e0e22b48b78523128a0134a8082991dd6020ca3385e312b6120c002800f011e01dc8ad834f1e310016005800501ae0342002c185276227c401a800501461b0409d40d780ee035c33583f3217a0d3c76d40d7a28e455c7cb8d3f1e29034600d8a0d129a253c5bf80d1047a0112026c3ab043e48c43a7822702f605344a2803f22de152468d829b06be1bdc37988ad03fa0b242f0860b08e611a40958d71011e03bc9818d1b02c2252c04982670099023e209818513e201b490b404da20e05e402681eb04b23fec70f86e11e79013688380451cea041480e8d53029e0ecc062806d009901f610f835f0dee1bcc1d5803f115a035c0bd872d029a0364047916f0a4648ec14a807c811f483c68d8031075610dc222808f08120c7ca2a80ae81b30eac22140d78756110c1d580d7043e0d7c37b812f024626f4012941c81af0eac01f80d58086002c07540d184322832063c3dd084902de005808681630d5432488448123002c1be4089843206c2040c0d90e5e058c0748d9880e707bc0c881931eda0c2c0e14033831a1c2c278877500e500864f0956a802b12fc01080b5005a002c25e80150066020423b846908e62be49e980990376077405b80311336075c27380910112097415440818066005425e8021016a00b4005898d010211d423593d3013202dc05889f1242e139c97c8c188163002c4c6810d013202c4aaa8f0509fe20c48d780c703ae063c0e080a305ea0bac51f40c7933605548f540b780160cdc27890ef1dce03cc68a80e6816302a40088b5b049d026607a809905d60bb4018899b1662279c97c8b0a81332c6c4fa8919122e02b45b3409181520474008408980322d8c0b580fa8103008400a807d09620eec2418cf900b6525a019c3bb002a008405a802d006611dc23493d3001648fc68a83ea8067005425884bd004202d4005898d2aaa00cc086846b27a648fc0208bed1a2a) (ReplayFast.packedGroup 6 0x52c3248493070e13c40a084c1222500de01b803300060cfc1918a8514da2ab495380a8806f000c019833d00620cfc003871900da518c25e865100d20b9c5b78b0b17d634b450940338066015c487803700661ab4001805700b200c438c946106be26d40fb807301122ab40ed8a84811300c4001805700da0f1433d84bd01fe0c72039cb1901422c5c27294f713c501b602b865f003601745b940638cf618b444e85210a4e4844971405985f200cc02b829b006e197c386946100b2339c00d8b73150a01144fc806508ae352404483390031016602b865f0142339c00d40378066569402b40338006001c32f8719011a0afca3095a506be1c4c5c08b1d156207e400d8905002a2fbc6728dc70061000e001803300b2018c542821f000e1c64107956f2b4a2de45b78323008a01dc5c089f90d1e108c5ba8037014221245b9838916ee0f9455484c1126100de3ba84f1006d001e031800700e5018e00589b300d9016602c8063013601b2053c151035a05ea036c00700d9026e32f809a80c7002c4d9806280b300cc053802d258e0162053c033014e02a45568ab11a5a29b2053c0a70036373403940a78cbe001a046c65f183a18a4022801b002a1a0a019c16100c6002c019808d13660584031865f00362e02031c00700c601ca046c00b136600cc046868326e601a45f782e7017d023600a8b808067058400183530d5a1a3c005808d0e1600cc2d2832d00ae085c211865f0e32006c1d580bd002a1a0c9b991e92bba1a1430586390a562264447867b19ca20dc42085c30b82029c1bf80b906a2104401a40b9843a49fc917938d1a7a3032053d56b143100ce001808d00661a3c02b82170e3255dca308031064601742118b7316ea02f425e867b26e62de49c68b6f27862dea019c0a1000602341978921123e00cc4fc408d808a015c32f801b002a1a0c9b9860b17d631ec0348b1905ce023a001c003000e2fda001c08d00062fe204dcdcd00350236005871508420234b088b0c811b2c441918a1501362dc2001ca1500062c340f68b708007023c50a8bf50432197c38c808d014e2c345b8801b0b4a005493e8d3d0d0616342768bf317e24e3400140a7814e1ab414d850a814f2fd450a94612b4a2c345b88aa109e20454127408d86460cd4a308b0c80e7015c60f406d9836018c053800b00da087c4568b1b06462dfc93b801b002a13bc27391db03020e5c6048c170086031c4a04063814e01cc0189611000e306c5578b1b16fe045400d80a3049e13bc6048f6d08724d4a017c031022a0bb40314007814e015c0178c1d0e222e040468b1d0146001c55890ff1a923db44198831106a07340f8876b235e460400a86df006201a41758ecd17de266c5fc4007843e00bc02b8b81014e023458e80a3183a25c44b982192ad63db47c78833106220d40f781f10182030c003881b110646bc4338979182618fc1478491017212fc0e6856b296e1a94002838b0bba16fc29b94b3070902e603494d3109600c41748bee811b015c0178b81005a02349638ab0811b00bc02b8b81005a02340178057170200b405c81372ada0fec37a878d17dd02e61a4808d86e200c203dc3490061012e1a5920103f2002c7b5402f805e01cc018402f814e0a6c01782ed2c22012c08a806380d200f416b404b85da028458c829d161e0054034402f814e00bc025805914d9012e38b9611115a221c58c8323161a55ac419882f11061f340258b170016241c1f7860b00f62c2a025c1950d2e4d64184804b161500be14d8711014e00bc10f88ad110e1e54191808d00c62dc45bd82db11ba04349188b7880c722b419187110146018c9da8c1480c7221c45683230136002c93b84e707de2fa4174887f00c62ff4021923681372fd404d8bf2811b1a7438b821f0016241c312808d01723e1c3e540b9843e25e422284bf072e212c143408d8a2e24c401e8469241e1e5a017c1ab05361c5c053821900162ab4038808d150a0cc457c92771542139c0c68aab0d3a016c48395f70a2e49e405c8bd3153e018c13a94fd208640ec713802f1f6102e69cb83db0ebd029e4fc8a2100ae288c053800b2c22278c05c8831235e20cc3b580310662032c06a88ad21d202a40ea82ed1b850356005806905da0ba405483ef1425032e51080571446029c005961113c6084c0188a1f002a285c6cf82ed05d202a450983ef115902e650f870f2af5029e02b8a2300e7002ca9d40578016015c50f89f90b4a01cc053802d069243a419687551429029e50f83a913c501ce02b8a2113f2287c2d2800b0062184c19980730196278a039c02d0062288450f915100d215ac1768a171b2a02a202bc057183608645bf801b0b4a029c0398c08814f006c1d585a5043213b42a7896f1322029c1e3927d0dba16fc2e0883101820cb4299856f0f4605a44284073983610e41628cc480db2dfc01692c680af02e402b812d1dd601b40228bf5005a1a3c19689b10cb2301a036c12d02c2086403680732ad6582c41988351036460443385dd0ad620f4049962501be030c003806b240e060439d8153005a46645b78b7928fa191a039c06d025a3bac2d28b7116de0ac41b5803080db04b4ae740578172086406a80570062184c02c90ff05da325c41888351b3e21bc43393f116f21f445b940578172015c02cc0291509015e06a82190e1a)))) (q (q (ReplayFast.packedGroup 6 0xb3a047c0450b8a13140ae8a6300ca2a3454c8087296d019602280611266023a030c21500ca030a018c4c1006201140308a8d12662804047c40b126a0622030c08f0142084c13080450b8a0d5c04e81130152236c46c8a9b018a1c4c982802127c613c40e18f6d105e15e40308095236e1f342ac80751d3a04f40be8a8905aa051c6948858813b098402285c5016a01947af870b1eea20cc41788351036031c43380b113fa461c03283b10c8e027450340b5811e02841098261008a17141ab800d0182283c3898f7527c620cc417876b018e00640588d530d6a27f405a884102860b440b7810d1bd9031e38c806d01a619fc34f89fe818701142e280c1296e2832060c045018a070a01cc0a9001200e205fc0651c3902e64b781888167228c059402f853600ba03ec29b00f900c66738030814f0a6c053401d8536007201ec29b0079012e025803080b30a6c02c406f80de00c205bc29b07ad02c60f18030815b0fec01840ab85365452051c29b0cf1027618a803081370a6c47f408d85365412045c90300610226ab6803081030a6c8bd407f8536531203bcd27006101ce15e803080e30aec018406d858600c2035c2c10061018e1138030809b04bc05b804d0839016e3f7850280af0584014803e808f480436d95168013016c023801501460844031800900064b7402b80b50ea2200441f8387255607b4634400980c6011c00a805b014606ac000800302c23fdca5d94a30d0601fc03583591676506c004406b80b6011c00a80a303563b9419b901f196a569c2098d0280c7011c05180630872016c00a81ab00da52ec341806b00fe34ba035c047002a028c031843900da0434127806a80db3fdc0c0807080d7011c0d5940300b6011c051800b087207b464d84ef1bca07b40518439193601ac00a8003000206a477c95d91ac501ae00a8f1080c7011c0d5940280b7016c02380150356018c1a5802902c20402031c19700b7011c00a80a3001606aca5d80291fee535cab4820300d2037412c8dc080af028c10880c525ba02ac3a840478146000c06288c5003500ae7b38002805300a40008d27091600a410f84bf246e010c00088ad1b9a221c3ca812f06de349c1cb81a525ca14641da40298002000c03180a90022574c46d88d900e21c5c00583ab2c22028409f8a950872241c1bf8a9105ba49cc1c383bf290a1074234883e8003002c1d58003000201c40548113002200a40318a9b11b2236c54c80870056028410e804709ca2a541bf934d2916067402d92bb156e0f0c018829715160ac45448159004e0f9a023c5c52c36015c681402b89e2011c197802a80c702a40088041a5f2000a014c003000202f40208063002a4dcc00880a900e2000c043871325ea4914673802906ea2d6a031c3230e32197c00880a900e20eac5498a9b11b2236c043804701420cfc545868f00c6139454a938d0cf5018e38985c52c3626949228ca70b3e20bc41b91b70162134a023c713018a0d5c278936500562694031961e80831c640088003015203141d5835706be1fec106804701422a6c46c88db0e2613c40d791c900562694b0f804100c720bc0c6809d012a02043be40478e320d7c0fb87fb0006004405480710016011c1cf8a830a4a06f40498062808f1c641af81f9120a08343fd80110152028c0018d031a5a2d6c0708ce7136900066e681a500060004022801503024b1c42580432976011c03594f300620d44198806d018a028c0398ecf1afa32d2035d4f303e9011e0008045002a06048ed884b258e087c0238b67166201a41748031067a0232023c001008a00540c094bb008601ac65a804714cd01ae022801503020434963833700d60f2c91a406b808a005442581ed147601a41748076808f028c03f4001808e000c0448001011500ae2e280c52c36269468192450b3600ac41791b7167a09bc02491f31e6e01aa045c2f900060eac04580c5043255ac7b6802103864f8c417857923e600ac8db879d167a1d0ca24408b897e212c034857f00ed000600583ab002a16940c092f900d23f94741800101164542044c21f011200540c0884b23b64be4064808d86be26ac7ca408985f2254c4aa8a0f018a086405692f71eda00849f1833f0a6215e48f982ab0f7d011e00185c5034a0eac1ab87130112023404d8bc512a62f444aa8a0f0c7e031410c956b1eda00840e1882f048600ac4208047060a0524397409b8006023400a8181258e212ca5d81e725f204ec064832b1cdd02365d492f91491022600187130b8a06941d58357011202344968ba3125e27fc5d3956b018a08647b6863f105e25bc9f188410d66015a046c089002a4b1c1d481328113000c69980891b2a0282044c71309e20cbc0c684bf030204343be4077a9e600c2039c21300e631bc6548c55031a16b40a581cb0fa501ce27882130c2601cc6358c4b05d20892039c61318f501b65328a3b14ce0ac45224059843e035c3964057818a171492294ab134a20bc2988563236e1f3418191ce806f13c411e403381521714062859b26ca13c43ba882f1062340c4d288e711d246dc8d78095013a0442003cce50061000e0198003000e0cfc1a0833d0cbe00c401b808d163a2e04389809b0036005455880bd26e604546098f9b17dd00de00380370136000c0198dcd16e6083c5bc956f16de0cfc050804500ee) (ReplayFast.packedGroup 6 0x1c00bca0d0c26000c0228a0121ca204c2bf815d140d001e006800b000e003e4d98a0e800f12f4002800d14020174003400d800a00340018029001e533410a80c5008a17141d58069012a55149f181c31eda0bb417383ff0b421b8c7ea400f801e00340018029042a058406280450b8a0eac00b800500424f8c0e18f6d2ad653342bc805f2a9e20bc04a91b705560fe41dc85592c22071c3588bd105960bb433e9090801f00340148017000a003c9b988ab173e00661738068801f12f4006c0170032003400e88ad001d007600c802b0005003600e800d0032000c062800b002e0114002800f00d2584405091fd1eda0144a6681810126212c0268642803b00341ac80190006031402285c506ae005c002803d043255ac0e180211eda331441782230af205ec8db813d0e5e003cb08834101420aac0c6892f00e9003e00781cc801b006400180c5002e0114002956b038647f441a8f5f10ce58441a0800d014231840178a8c8033000c0628017008a006458895a50039006600f87190006005c1ac843d0c9e006418d81410d0618a473081cc803f000c00b84c10033031402280190c5200767af81c2803303140058045038634647af4017802e1ab400f8002802f000c00c8017000a007403e80590069007601280448033005c00c946101425694356800500020f1400e95d88033001400b946101420cd4ad28003299a009ca878018804f0014a668003002e002ca3080a1066a1c641af820d2b4a0114385803d00320f1492488db11b200dc01940178006005c356801f8002085402285c512de025200bc01706b20014a66802700b200d400f8e610302129c8ed8183235a110c218927b00aa010ca28944f0c6d007e002801706b2009c02c803500060314a6686ad007a1d3c0bd920f096a00c465e811f01564a141d380a3003d00d65d99115172d00c609e8005007a0d5c1ac94cd008a1c2c00580cd1a2645bc28c9415088a0d7404880a10426155ca728bc8804f005c0228003004b006497b80611c39005e00b8dcd000a0d6c00b8053299a0d6400580250d061a141de858d1a46057caf48013062602ca012c4bd002f005c2608683094e348a00bc005299a0d6c001802523d21a0caee93730d0a348ca5d85f70c9e004c00b8d67221e02bc00c402580060014a66835b06b21ab4005803d0032009465e8d230026005c013804f010602ba013c03d220a0574234862300fe0c3c188910f0136007c26e93b0803301142e28018804b0d6c002867f0c9a55cc9e7803d299a0d6435680cd2266055c04089be804705840004019926624d454680870171003602280bf1f65001e26080a8800b002c04f8005001a001c02480a8800f002c0028023001a000c0038069042e0094175803b075600c41d7807b0272009c00c8a67065a2912013c07b0e6e169452c8027147d00c603482eb0062011c2d280351475011e51f811b133a2924038832b01b900ee005800500460034001800700d20bac01282170cbe06d42ab8a3b14ce16a452a803500ae009c4f940358062267419b805a806301a403680db00d600ea003c003003600a410b800714d2453c5324025804a01a2006c023000a000c006803100520024005806925f200d408780cf16ce0bac0238b30806b002401492f900d20eac005805700c604e400c803505d60e04032832d1936009c62b40658272312c0138c64806b32d41968c6e803300d487480191f9a042c03480dd1f9a01c4166904a80c701a40b0813b16ce02641758b3916620cb44ce805b80e2037202bc06900f601b406d806b16ce00ee1e4816b00763a0470682371d09009e04486f5011626741728d2b00e2009c66b4025901200946e040318046006c00180c5000a4be4388817f248e01240084023800a000c0058031005205840118007141a298c08d815d140e18fc02b8a0f019e011e02380731339015e4ff8029042e011438985c500b5008e022800d000600c40148215018a00141ab80692ad63db49f181c3105e024c0b3872f030e025405282ab08020874087807b03b2008c6b194bb1cdd00c600180450b8a00140188a01001a2834a5b80870093015c03581808063000c00680490057011497b806501f100360038005800600c400a802d0036197c015800d00ee01e400280db01a6487c0648063024a27ca031c063042634cc4f4400d802a006c32f802d0016131401c815d0252018c51d82eb001a299c06780ac801b003401689f3002a05fc19b936500ce20bc06987cd02b5018e00d800b0b8a52dc04f8078805700c400a801b0cbe00b403180030012012c01c80770e2201e400280db01a601ac3ca921f1a62054c97c8381005626a42ed8093024d012e062801b25f21c44923817e8063000c02285c50062023c014816100de28345318713010e057408d804b140e27fc507863f00b501be01481610062011406282151eda4f8c04980950b460aac044810f00f61bd4037899d05ca01c466b4095808a55ac41788010042088c0b080d103120d9467f8439127d023e00180450b8a023c0248a0d14020014a5b807b04260282024c07702c2000c02285c5018a1c4c10c956b25ee00840e193e31eda20bc11185790a62152c8db87cd07da15642a88049012a24d41694095800601142e291b70ab201243e6822300ee00142b5800f0646034c4a78ba700ea)) (q (ReplayFast.packedGroup 5 0x6c000800500260dc4034800f0151004e003801b001a197c0018001000a00f401689f3005e02a410f80132926299c45688870f2a29140538d1b147602340114013800a001c00680010036003e1748059147500360079611001a004c034400f801a01a400680070036000400282ed01524b1c003801b0006000400781cd209a27da007c001000e006c00282ed01520ba400680030c26003c02c801e801f00fc000802113d50036003802d000a00f400d865f00060004006800f0026005c054821f115a221c3ca80a70032346c046801f004641345204023800e1b9c002401fa09a28e200cc007005a006c00289eb026621fc4f34017800e00b4000800d001e004c00d8005025200bc6cf89ea8027001c00d80030002001417682e90152087c44380a7147241344f3400f800e00b400d8003039a413409d400d800e006c00286ad0666184c2d2800d0bb215ac03c400d800e00b400d8001000a0bb417480a900b20ea44f3400985da00a2000c007001e005400280130002001c0078015000a00640144001801a001c0048001001e005400b9611196a4dcc62b401d802a0014009c371005100460b0802880031ab400780010022008c003801500390046356800f0046000c0008011042a001c004800f002a031400983c70015004e00380110d5a16a40028007002a5334042838700d20b9c00b80131932342c21c882f2bbe025a009c7190b1a518405e868326e6348c627801323e1005e5b393731661000600180070b4a1c2c356800f002a03142e28001042a22ec005c00b000a01a47f294cd1d06038c88b400f801e001c00d80050012005c006801f043e0094b088887014e01a41748b30804b00249638b68803f003400780070036007600e8004802f001c007801b000a184c00b803f003e05fc010c005299a129c6918af2803f001400386ad001e002c2d294cd225e01e200bc00f000e006c0028017003b0dc400840178d5a001c00181a1000e000c2e280c5003625a403c400f800e00b400d865f000603140028009009600e410f800f038a22b44438795014e010459888c505d20e52007c007005a000c02580390012006c002800d043243e402c8b30801b0104003c00d008a00140018007001e28341b880291402005c2ab8a0f04260d1200bc005001a005c007c007001a002c002801f003a003a00fc02902c24dcc05d8068803b001c38c858d001a0014500805d0152087c1078141071a3982003c003001a01140028007141a007450796110142084c01785570052280200ec00d000e2834002803d008a000c2e28357003a00a401780a11dd627fc258868f07ea281a00ec005001a) (q (ReplayFast.packedGroup 2 0x2dc0344003800e003400e80028013003400480048007001c006801500d200340088007001a0054000800501520b9c0018713010e1cdc00585a50026584400794cd077a0e1cabd8835100a22ac9558a570872296a009c007001a00540008a6926e628fa007c007001a005400089e726e627d2006c007001a) (ReplayFast.packedGroup 1 0x70002003400a8003000a29940048068800b000c003800d002a0004002801126e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35415 : (runProg 6 (evenMask 217) (s35415,get4 s35415 0) p35415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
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
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h48 h82 h84 h86 h88 h96 h104 h106 h110
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7423 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z4789 u72 72) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R Z5471 u87 87),Z1944,Z1944⟩,⟨(R u113 Z2953 113),(R Z6747 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,(R Z7633 u92 92),(R u65 Z221 65)⟩,⟨Z1257,Z4919,Z1257,Z1257⟩,⟨(R u106 Z2186 106),(R Z5780 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3120 u92 92),(R (R (R Z6875 u44 44) u68 68) u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4128 u86 86),Z7740,(R u65 Z441 65)⟩,⟨Z1464,(R Z5083 u86 86),Z1464,Z1464⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6096,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3257 127),(R Z7012 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4424,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u106 Z1755 106),(R (R Z5326 u86 86) u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2718 49),(R Z6492 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3463,(R Z7142 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7451,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4811 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R Z5518 u120 120),Z1989,Z1989⟩,⟨Z2992,(R (R Z6790 u68 68) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z260,Z3883,(R (R Z7656 u92 92) u110 110),Z260⟩,⟨Z1292,(R Z4954 u87 87),Z1292,Z1292⟩,⟨Z2230,(R Z5836 u120 120),Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z6895,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z488,(R (R Z4255 u86 86) u87 87),(R Z7766 u116 116),Z488⟩,⟨(R Z1499 u95 95),Z5103,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z6157 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7055 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),(R Z4579 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,(R Z5353 u86 86),Z1812,Z1812⟩,⟨Z2765,(R Z6592 u116 116),Z2765,Z2765⟩,⟨Z3527,Z7172,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3769,(R (R Z7574 u92 92) u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1032,(R Z4839 u72 72),Z1032,Z1032⟩,⟨(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120),(R Z5574 u120 120),(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120)⟩,⟨(R u63 Z3025 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4028 u72 72),(R (R Z7685 u92 92) u116 116),(R u15 Z302 15)⟩,⟨(R u82 Z1331 82),Z4978,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u106 Z2284 106),(R Z5934 u44 44),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3196,Z6933,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),(R Z4284 u86 86),(R Z7813 u110 110),(R u15 Z517 15)⟩,⟨(R u96 Z1530 96),Z5152,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6301 u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3355,(R Z7095 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z693,(R Z4728 u120 120),Z693,Z693⟩,⟨Z1873,(R Z5395 u86 86),Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R Z6688 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3572,(R (R (R Z7339 u83 83) u92 92) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z154,Z3826,Z7596,Z154⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4896 u72 72),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2116 106),Z5670,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3073,(R (R Z6843 u44 44) u68 68),Z3073,Z3073⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4063 u87 87),(R Z7719 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R Z5044 u120 120),(R (R (R Z1389 u83 83) u92 92) u95 95),(R (R (R Z1389 u83 83) u92 92) u95 95)⟩,⟨Z2347,(R (R Z6013 u68 68) u110 110),Z2347,Z2347⟩,⟨(R Z3228 u110 110),(R Z6981 u92 92),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z565,(R Z4348 u87 87),Z565,Z565⟩,⟨Z1659,(R Z5184 u120 120),Z1659,Z1659⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6432 u44 44),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3413,Z7118,Z3413,Z3413⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4752 u72 72) u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1912,(R Z5429 u87 87),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6725 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3633,(R Z7376 u83 83),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R (R Z7430 u92 92) u110 110),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R (R Z4794 u72 72) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1951 104),(R Z5479 u87 87),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2961,(R (R Z6769 u68 68) u83 83),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R (R Z7639 u92 92) u110 110),(R u65 Z232 65)⟩,⟨Z1264,(R Z4939 u86 86),Z1264,Z1264⟩,⟨Z2203,(R Z5787 u120 120),Z2203,Z2203⟩,⟨Z3124,(R (R Z6879 u68 68) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4144,(R Z7745 u116 116),(R u65 Z450 65)⟩,⟨Z1470,(R Z5088 u87 87),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z7023 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4452,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1770,(R Z5331 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2732 113),(R Z6521 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3745,(R Z7475 u110 110),Z35⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z4816 u72 72),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5527,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u106 Z3003 106),(R Z6807 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z267,Z3970,(R (R Z7663 u92 92) u110 110),Z267⟩,⟨Z1300,(R Z4960 u87 87),Z1300,Z1300⟩,⟨Z2237,(R Z5860 u120 120),Z2237,Z2237⟩,⟨(R u127 Z3166 127),Z6899,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4260 u86 86),(R Z7782 u44 44),(R u106 Z495 106)⟩,⟨Z1507,Z5110,Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z6236 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z7063 u44 44) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z669,Z4617,Z669,Z669⟩,⟨Z1817,(R Z5362 u86 86),Z1817,Z1817⟩,⟨Z2773,(R Z6616 u110 110),Z2773,Z2773⟩,⟨Z3538,(R (R Z7302 u44 44) u83 83),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7579,(R u1 Z91 1)⟩,⟨Z1048,(R Z4848 u72 72),Z1048,Z1048⟩,⟨Z2095,(R Z5585 u120 120),Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4043 u72 72),Z7691,(R u15 Z314 15)⟩,⟨(R Z1337 u92 92),Z4992,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2300,(R Z5956 u68 68),Z2300,Z2300⟩,⟨Z3200,(R Z6968 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4303 u86 86) u120 120),(R Z7840 u116 116),(R u15 Z525 15)⟩,⟨(R u96 Z1538 96),Z5157,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨Z3375,(R Z7104 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z697,(R (R Z4736 u72 72) u87 87),Z697,Z697⟩,⟨Z1885,(R Z5410 u86 86),Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R Z6704 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3581,(R Z7344 u83 83),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z7619 u110 110),(R Z164 u20 20)⟩,⟨Z1145,(R Z4903 u72 72),Z1145,Z1145⟩,⟨(R u106 Z2165 106),Z5686,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3084,(R Z6847 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z408 1),Z4075,(R Z7725 u44 44),(R u1 Z408 1)⟩,⟨Z1398,Z5050,Z1398,Z1398⟩,⟨Z2356,(R Z6028 u68 68),Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R Z6989 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z576,(R (R Z4360 u87 87) u120 120),Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,Z6448,Z2659,Z2659⟩,⟨Z3432,(R Z7123 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z728 15),(R Z4756 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,(R Z5438 u87 87),Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z6729 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3641,(R (R (R Z7392 u83 83) u110 110) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z7439 u44 44),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z4799 u72 72) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1957,(R Z5487 u87 87),Z1957,Z1957⟩,⟨Z2976,(R Z6780 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z244,Z3874,(R Z7643 u92 92),Z244⟩,⟨(R Z1282 u81 81),(R Z4944 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5804 u120 120),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3136 63),(R Z6883 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z465,Z4169,(R Z7755 u110 110),Z465⟩,⟨Z1480,(R Z5093 u87 87),Z1480,Z1480⟩,⟨(R u49 Z2520 49),Z6128,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7029 u44 44),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4484,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,(R (R Z5337 u86 86) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2743 113),(R Z6552 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,(R (R Z7164 u44 44) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7482 u44 44),(R u1 Z40 1)⟩,⟨(R Z939 u20 20),(R Z4821 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2009 104),(R Z5548 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3008 106),(R (R Z6813 u44 44) u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z282,(R (R Z3987 u72 72) u86 86),(R Z7677 u92 92),Z282⟩,⟨(R Z1310 u18 18),(R Z4965 u87 87),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2270 106),(R Z5867 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3183,(R (R Z6920 u83 83) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u106 Z501 106),(R Z4268 u86 86),(R (R Z7791 u110 110) u116 116),(R u106 Z501 106)⟩,⟨Z1517,(R Z5124 u120 120),Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R Z6260 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7069,Z3328,Z3328⟩⟩,⟨⟨Z682,Z4676,Z682,Z682⟩,⟨Z1828,(R (R Z5379 u86 86) u120 120),Z1828,Z1828⟩,⟨Z2787,(R Z6656 u44 44),Z2787,Z2787⟩,⟨Z3553,(R (R Z7320 u83 83) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,Z7586,(R u1 Z104 1)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u87 87),(R Z4867 u72 72),(R (R (R Z1072 u81 81) u86 86) u87 87),(R (R (R Z1072 u81 81) u86 86) u87 87)⟩,⟨(R Z2104 u42 42),(R Z5640 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6831 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4048 u72 72),Z7695,(R u15 Z320 15)⟩,⟨Z1350,(R Z5018 u120 120),Z1350,Z1350⟩,⟨(R Z2318 u47 47),(R (R Z5981 u68 68) u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3212,(R Z6972 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z544 79),(R Z4308 u86 86),(R (R Z7846 u44 44) u116 116),(R u79 Z544 79)⟩,⟨(R Z1551 u86 86),Z5163,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2598 49),Z6344,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z7108 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z4741 u72 72),Z708,Z708⟩,⟨Z1896,(R Z5417 u86 86),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R (R Z6715 u68 68) u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3593,(R (R Z7350 u83 83) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3842,(R (R Z7623 u44 44) u110 110),Z194⟩,⟨(R Z1154 u24 24),Z4908,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2172 106),(R Z5706 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3094 u44 44),(R Z6855 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4104,(R Z7729 u110 110),(R u1 Z421 1)⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5073 u86 86) u87 87),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u48 Z2364 48),(R Z6053 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6993,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4365 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5315 u86 86) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6464 u92 92),Z2700,Z2700⟩,⟨Z3439,Z7127,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z735 15),(R Z4763 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,(R Z5445 u87 87),Z1930,Z1930⟩,⟨(R u49 Z2930 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3649,(R Z7411 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z7445,(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4804 u72 72) u87 87),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z1966 104),(R Z5502 u87 87),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2988 u42 42),(R Z6784 u68 68),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z255,Z3878,(R (R Z7649 u92 92) u116 116),Z255⟩,⟨(R Z1287 u81 81),(R Z4950 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2219,(R Z5814 u120 120),Z2219,Z2219⟩,⟨(R u127 Z3151 127),Z6890,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4183,(R Z7762 u44 44),(R Z482 u42 42)⟩,⟨(R Z1494 u95 95),(R (R Z5099 u87 87) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7033 u110 110),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,(R Z5343 u86 86),Z1799,Z1799⟩,⟨Z2753,Z6568,Z2753,Z2753⟩,⟨Z3521,(R Z7168 u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3763,(R Z7567 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1023,(R Z4828 u72 72),Z1023,Z1023⟩,⟨(R u104 Z2057 104),Z5558,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3018,(R (R Z6818 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4000 u72 72),(R (R Z7681 u44 44) u92 92),(R (R Z297 u72 72) u86 86)⟩,⟨Z1321,Z4971,Z1321,Z1321⟩,⟨Z2277,(R Z5890 u83 83),Z2277,Z2277⟩,⟨Z3189,(R (R Z6928 u83 83) u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u106 Z505 106),(R Z4277 u86 86),(R (R Z7809 u44 44) u116 116),(R u106 Z505 106)⟩,⟨(R Z1521 u32 32),(R Z5135 u120 120),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2547 49),(R (R Z6280 u83 83) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3341,Z7073,Z3341,Z3341⟩⟩,⟨⟨Z689,Z4701,Z689,Z689⟩,⟨(R u104 Z1849 104),(R (R Z5387 u86 86) u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6672,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3560,(R (R Z7332 u83 83) u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3816,(R Z7592 u44 44),Z146⟩,⟨Z1085,(R Z4875 u72 72),Z1085,Z1085⟩,⟨(R u106 Z2110 106),Z5652,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R Z4057 u86 86),(R Z7700 u44 44),Z354⟩,⟨Z1364,Z5028,Z1364,Z1364⟩,⟨(R Z2342 u110 110),(R Z5996 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),(R (R Z6977 u44 44) u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4320 u87 87),(R (R Z7850 u110 110) u116 116),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5169 u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2609 49),Z6408,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R (R Z7114 u92 92) u110 110),Z3397,Z3397⟩⟩,⟨⟨Z718,(R Z4746 u72 72),Z718,Z718⟩,⟨Z1901,(R Z5422 u87 87),Z1901,Z1901⟩,⟨(R Z2880 u40 40),(R Z6720 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3603,(R (R Z7359 u83 83) u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3848,(R Z7629 u110 110),(R u1 Z206 1)⟩,⟨Z1242,Z4913,Z1242,Z1242⟩,⟨(R u106 Z2182 106),Z5759,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3100,(R Z6862 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z429,Z4116,(R Z7736 u44 44),Z429⟩,⟨Z1447,(R Z5078 u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6080,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6999,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z604,Z4384,Z604,Z604⟩,⟨Z1735,(R (R Z5321 u86 86) u87 87),Z1735,Z1735⟩,⟨(R u49 Z2707 49),(R (R Z6480 u92 92) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,(R Z7134 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R Z5453 u87 87),Z1934,Z1934⟩,⟨(R u113 Z2943 113),(R Z6742 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3666,Z7417,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R Z7424 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R (R Z4790 u72 72) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1946 u40 40),(R Z5472 u87 87),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6764 u68 68) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R Z7635 u92 92),(R u65 Z225 65)⟩,⟨Z1259,Z4920,Z1259,Z1259⟩,⟨(R (R u106 Z2187 106) u110 110),Z5781,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6876 u44 44) u68 68),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4132 u87 87),Z7742,(R u65 Z446 65)⟩,⟨Z1465,(R (R Z5085 u86 86) u120 120),Z1465,Z1465⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6100,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3258 127),(R Z7013 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4432,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u106 Z1756 106),(R Z5327 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),Z6496,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,Z7143,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7452,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4812 u72 72) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z5522,Z1990,Z1990⟩,⟨(R u106 Z2994 106),(R Z6791 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z261,Z3884,(R (R Z7657 u92 92) u116 116),Z261⟩,⟨Z1294,(R Z4956 u87 87),Z1294,Z1294⟩,⟨Z2231,Z5837,Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R Z6896 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4256 u86 86) u87 87),(R Z7767 u116 116),(R u106 Z489 106)⟩,⟨Z1500,Z5105,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z6160 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R (R Z7056 u83 83) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z658 79),(R Z4580 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,(R Z5357 u86 86),Z1813,Z1813⟩,⟨Z2767,Z6596,Z2767,Z2767⟩,⟨Z3528,(R (R Z7295 u83 83) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R (R Z7575 u92 92) u116 116),Z88⟩,⟨Z1037,(R Z4843 u72 72),Z1037,Z1037⟩,⟨(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),(R Z5578 u120 120),(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120)⟩,⟨(R u63 Z3030 63),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4032 u72 72),(R (R Z7686 u92 92) u116 116),(R u15 Z305 15)⟩,⟨(R u82 Z1332 82),Z4986,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2288,(R Z5938 u110 110),Z2288,Z2288⟩,⟨Z3197,(R Z6934 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4292 u86 86),(R Z7815 u116 116),(R u15 Z518 15)⟩,⟨Z1532,(R Z5154 u120 120),Z1532,Z1532⟩,⟨(R u113 Z2575 113),(R Z6304 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨Z694,Z4732,Z694,Z694⟩,⟨Z1874,(R (R Z5405 u86 86) u120 120),Z1874,Z1874⟩,⟨(R u63 Z2814 63),(R (R Z6692 u110 110) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R (R Z7341 u83 83) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z156,Z3827,(R Z7602 u116 116),Z156⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4897 u72 72),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2125,Z5671,Z2125,Z2125⟩,⟨Z3075,(R (R Z6844 u68 68) u110 110),Z3075,Z3075⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4064 u87 87),(R Z7720 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5046,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u48 Z2350 48),(R (R Z6016 u68 68) u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3229 u110 110),Z6982,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z567,(R Z4352 u87 87),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5185,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R Z6436 u110 110),Z2652,Z2652⟩,⟨Z3417,Z7119,Z3417,Z3417⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4753 u72 72) u87 87),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1918,(R Z5430 u87 87),Z1918,Z1918⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6726 u44 44) u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3635,(R (R (R Z7389 u44 44) u83 83) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R (R Z7431 u92 92) u116 116),(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4796 u72 72) u86 86) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z1953 104),(R Z5480 u87 87),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2965,(R (R Z6771 u68 68) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R (R Z7640 u92 92) u116 116),(R u65 Z237 65)⟩,⟨Z1267,(R Z4940 u86 86),Z1267,Z1267⟩,⟨Z2204,Z5788,Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R (R Z6880 u68 68) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4152,Z7746,(R u65 Z452 65)⟩,⟨Z1471,(R Z5089 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z6121 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7024 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4460 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1773,(R Z5332 u86 86),Z1773,Z1773⟩,⟨(R u113 Z2733 113),(R Z6524 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z7159 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R Z7476 u116 116),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4817 u72 72),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u104 Z2004 104),(R Z5529 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3004,(R Z6808 u68 68),Z3004,Z3004⟩⟩,⟨⟨Z269,(R Z3976 u72 72),(R Z7665 u92 92),Z269⟩,⟨Z1301,(R Z4961 u87 87),Z1301,Z1301⟩,⟨Z2238,(R Z5861 u120 120),Z2238,Z2238⟩,⟨Z3175,Z6900,Z3175,Z3175⟩⟩,⟨⟨Z497,(R Z4264 u86 86),(R (R Z7787 u44 44) u110 110),Z497⟩,⟨Z1508,(R Z5112 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R Z6244 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R (R Z7065 u83 83) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨Z1818,(R Z5373 u86 86),Z1818,Z1818⟩,⟨Z2774,(R Z6620 u116 116),Z2774,Z2774⟩,⟨Z3540,(R (R Z7303 u83 83) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R Z7583 u44 44),(R u1 Z92 1)⟩,⟨Z1049,(R Z4859 u72 72),Z1049,Z1049⟩,⟨Z2096,(R Z5595 u120 120),Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4044 u72 72),(R Z7692 u44 44),(R u15 Z315 15)⟩,⟨Z1341,Z4993,Z1341,Z1341⟩,⟨Z2302,(R Z5960 u68 68),Z2302,Z2302⟩,⟨Z3201,Z6969,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4304 u86 86) u120 120),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u15 Z531 15)⟩,⟨(R u96 Z1539 96),Z5159,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2595 49),(R Z6332 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,Z7105,Z3376,Z3376⟩⟩,⟨⟨Z702,(R Z4737 u72 72),Z702,Z702⟩,⟨Z1892,(R Z5411 u86 86),Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R Z6708 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3582,(R Z7347 u83 83),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3831,(R Z7620 u116 116),(R Z165 u20 20)⟩,⟨Z1148,(R Z4905 u86 86),Z1148,Z1148⟩,⟨(R u106 Z2166 106),(R Z5695 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3086,(R (R Z6851 u44 44) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),Z4076,(R Z7726 u44 44),(R u1 Z411 1)⟩,⟨Z1404,(R Z5054 u120 120),Z1404,Z1404⟩,⟨Z2358,Z6032,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6990,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,(R Z4361 u87 87),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R Z6452 u92 92),Z2664,Z2664⟩,⟨Z3434,(R Z7124 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z729 15),(R Z4758 u72 72),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1923,(R (R Z5440 u87 87) u120 120),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6730 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3642,(R (R Z7393 u83 83) u110 110),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7440 u110 110),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z4800 u72 72) u87 87),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1960,(R Z5498 u87 87),Z1960,Z1960⟩,⟨Z2978,(R (R Z6781 u68 68) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z247,Z3875,(R Z7644 u92 92),Z247⟩,⟨(R Z1283 u81 81),(R Z4946 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5806,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3137 63),(R Z6885 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z470,Z4172,(R (R Z7759 u44 44) u110 110),Z470⟩,⟨Z1481,(R Z5094 u87 87),Z1481,Z1481⟩,⟨(R u49 Z2521 49),Z6132,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7030 u44 44),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4492,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1789,(R Z5338 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2744 113),(R Z6556 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,(R Z7165 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R (R Z7483 u110 110) u116 116),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z4823 u72 72) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),Z5550,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3009,(R (R Z6814 u68 68) u110 110),Z3009,Z3009⟩⟩,⟨⟨Z291,(R (R Z3988 u72 72) u86 86),(R (R (R Z7678 u44 44) u92 92) u110 110),Z291⟩,⟨(R Z1314 u18 18),Z4967,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2271 106),Z5868,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3185,(R Z6921 u83 83),Z3185,Z3185⟩⟩,⟨⟨Z502,(R Z4273 u86 86),(R Z7794 u116 116),Z502⟩,⟨Z1518,Z5126,Z1518,Z1518⟩,⟨(R u49 Z2543 49),(R Z6264 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3331,(R Z7070 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z684,(R Z4684 u120 120),Z684,Z684⟩,⟨Z1834,(R Z5380 u86 86),Z1834,Z1834⟩,⟨Z2796,(R Z6660 u110 110),Z2796,Z2796⟩,⟨Z3555,(R Z7322 u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7587,(R u65 Z127 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4870 u72 72),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2105 u42 42),Z5646,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6833 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4049,Z7696,(R u79 Z341 79)⟩,⟨Z1351,Z5024,Z1351,Z1351⟩,⟨(R Z2319 u47 47),(R (R Z5984 u68 68) u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3214,(R Z6973 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z545 79),(R Z4309 u86 86),(R (R Z7847 u44 44) u116 116),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5164,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z6348,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3393,(R Z7110 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z709,(R Z4742 u72 72),Z709,Z709⟩,⟨Z1897,(R Z5418 u87 87),Z1897,Z1897⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6716 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3595,(R Z7354 u83 83),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3843,(R (R Z7624 u44 44) u116 116),(R u1 Z199 1)⟩,⟨Z1235,Z4909,Z1235,Z1235⟩,⟨(R u106 Z2176 106),Z5707,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3095 u44 44),(R Z6857 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4109 u120 120),(R Z7730 u116 116),(R u1 Z423 1)⟩,⟨(R Z1418 u20 20),(R Z5074 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2373 u42 42),(R Z6056 u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3248 127),(R Z6996 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4367 u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1712,(R (R Z5317 u86 86) u87 87),Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R Z6472 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3451,Z7128,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4765 u72 72) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1931,(R Z5449 u87 87),Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R Z6737 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,Z7412,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7448 u44 44),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R Z4805 u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1969,(R (R Z5506 u87 87) u120 120),Z1969,Z1969⟩,⟨(R Z2989 u42 42),(R Z6787 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z256,Z3880,(R Z7650 u92 92),Z256⟩,⟨Z1288,(R Z4951 u86 86),Z1288,Z1288⟩,⟨Z2223,(R Z5815 u120 120),Z2223,Z2223⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4184,(R (R Z7763 u110 110) u116 116),(R Z483 u42 42)⟩,⟨(R Z1495 u95 95),(R Z5100 u87 87),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),(R Z6152 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7034 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4556,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,(R (R Z5349 u86 86) u120 120),Z1800,Z1800⟩,⟨Z2755,Z6572,Z2755,Z2755⟩,⟨Z3522,(R Z7169 u110 110),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7568 u92 92),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z4835 u72 72) u120 120),Z1025,Z1025⟩,⟨(R (R (R u104 Z2077 104) u112 112) u120 120),Z5561,(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R (R u104 Z2077 104) u112 112) u120 120)⟩,⟨(R u63 Z3019 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4004 u72 72),(R (R (R Z7682 u92 92) u110 110) u116 116),(R Z298 u86 86)⟩,⟨(R u82 Z1322 82),Z4974,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2278,Z5914,Z2278,Z2278⟩,⟨Z3191,(R (R Z6929 u83 83) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z506,(R Z4279 u86 86),(R Z7810 u44 44),Z506⟩,⟨Z1525,Z5136,Z1525,Z1525⟩,⟨(R u49 Z2549 49),(R (R Z6284 u83 83) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R Z7077 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z690,Z4704,Z690,Z690⟩,⟨(R u104 Z1855 104),(R Z5388 u86 86),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6676 u44 44) u110 110),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3561,(R (R Z7333 u83 83) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z148,Z3817,(R Z7593 u110 110),Z148⟩,⟨Z1086,(R Z4881 u72 72),Z1086,Z1086⟩,⟨(R u106 Z2112 106),Z5666,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3063 127),(R Z6837 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,(R Z4059 u86 86),(R Z7702 u116 116),Z364⟩,⟨Z1366,(R Z5033 u120 120),Z1366,Z1366⟩,⟨(R Z2343 u110 110),(R Z6000 u68 68),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3225,(R (R Z6978 u92 92) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z556 79),(R Z4324 u87 87),(R Z7851 u110 110),(R u79 Z556 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5178,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2610 49),Z6412,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R (R Z7115 u92 92) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4748 u72 72) u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1905,(R Z5423 u87 87),Z1905,Z1905⟩,⟨(R Z2881 u24 24),(R Z6721 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3613,(R Z7360 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3849,(R Z7630 u116 116),(R u1 Z211 1)⟩,⟨Z1247,Z4915,Z1247,Z1247⟩,⟨(R (R u106 Z2183 106) u110 110),Z5760,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3109,(R (R Z6870 u68 68) u110 110),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R Z7737 u110 110),(R u65 Z434 65)⟩,⟨Z1452,(R Z5079 u86 86),Z1452,Z1452⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6084 u44 44),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3253 127),Z7000,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4404,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1736 u42 42),(R (R Z5322 u86 86) u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2712 49),(R (R Z6484 u92 92) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3456,Z7135,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4785 u72 72) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1941,(R Z5465 u87 87),Z1941,Z1941⟩,⟨(R u113 Z2946 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3668,(R Z7419 u110 110),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R Z7426 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R Z4791 u72 72) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1948 u40 40),(R Z5476 u87 87),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R Z7637 u92 92),(R u65 Z226 65)⟩,⟨Z1260,(R (R Z4937 u86 86) u87 87),Z1260,Z1260⟩,⟨(R (R u106 Z2188 106) u110 110),Z5782,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6877 u44 44) u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R Z7743 u44 44),(R u65 Z447 65)⟩,⟨Z1467,(R Z5086 u86 86),Z1467,Z1467⟩,⟨(R u49 Z2509 49),(R Z6108 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7014,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4440,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1761,(R Z5328 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2727 113),Z6512,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7147 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7457 u110 110),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1996,Z5523,Z1996,Z1996⟩,⟨(R u106 Z2997 106),(R Z6792 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z262,Z3885,(R Z7658 u92 92),Z262⟩,⟨Z1295,(R Z4957 u87 87),Z1295,Z1295⟩,⟨Z2235,(R Z5854 u120 120),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6897 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z491,(R Z4257 u86 86),Z7768,Z491⟩,⟨Z1505,Z5106,Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z6164,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R Z7057 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z659 79),Z4588,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,(R (R Z5360 u86 86) u120 120),Z1814,Z1814⟩,⟨Z2768,Z6608,Z2768,Z2768⟩,⟨Z3531,(R Z7297 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R Z7576 u92 92),(R u1 Z89 1)⟩,⟨Z1038,(R (R Z4846 u72 72) u120 120),Z1038,Z1038⟩,⟨(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),Z5580,(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120)⟩,⟨(R u63 Z3031 63),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4040 u72 72) u120 120),(R Z7687 u92 92),(R u15 Z308 15)⟩,⟨Z1333,(R Z4988 u120 120),Z1333,Z1333⟩,⟨(R Z2293 u112 112),(R Z5942 u116 116),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3198,(R Z6959 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R Z4296 u86 86),(R (R Z7834 u44 44) u116 116),(R u15 Z519 15)⟩,⟨Z1533,Z5155,Z1533,Z1533⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6312,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3359,Z7097,Z3359,Z3359⟩⟩,⟨⟨Z695,(R Z4733 u72 72),Z695,Z695⟩,⟨Z1879,(R Z5407 u86 86),Z1879,Z1879⟩,⟨(R u63 Z2815 63),(R Z6696 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R (R Z7342 u83 83) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z159,Z3828,Z7606,Z159⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4901 u72 72) u120 120),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2135,(R Z5677 u120 120),Z2135,Z2135⟩,⟨Z3080,(R (R Z6845 u68 68) u116 116),Z3080,Z3080⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4072,(R (R Z7723 u44 44) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),(R Z5048 u120 120),(R (R (R Z1392 u83 83) u92 92) u95 95),(R (R (R Z1392 u83 83) u92 92) u95 95)⟩,⟨(R u48 Z2351 48),(R (R Z6020 u68 68) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3232 63),(R Z6987 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z568,(R (R Z4357 u87 87) u120 120),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2653,(R Z6440 u116 116),Z2653,Z2653⟩,⟨Z3418,Z7120,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R Z4754 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1919,(R Z5433 u87 87),Z1919,Z1919⟩,⟨Z2912,(R (R Z6727 u68 68) u110 110),Z2912,Z2912⟩,⟨Z3637,(R (R Z7390 u44 44) u83 83),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R Z7432 u92 92),(R u1 Z12 1)⟩,⟨Z758,(R (R Z4797 u72 72) u86 86),Z758,Z758⟩,⟨(R u104 Z1954 104),(R Z5483 u87 87),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2966,(R (R (R Z6774 u44 44) u68 68) u83 83),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R Z7641 u92 92),(R u65 Z238 65)⟩,⟨Z1268,(R Z4942 u86 86),Z1268,Z1268⟩,⟨(R (R Z2210 u44 44) u47 47),Z5791,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3127 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4160,Z7747,Z459⟩,⟨Z1478,(R Z5090 u87 87),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z6124 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7027 u44 44) u110 110),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4468,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1774,(R Z5334 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2738 113),Z6540,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3501,Z7162,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7479 u44 44) u110 110),(R u1 Z37 1)⟩,⟨Z937,(R Z4818 u72 72),Z937,Z937⟩,⟨(R u104 Z2006 104),Z5531,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3005 106),(R Z6809 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z270,(R Z3980 u72 72),(R Z7666 u92 92),Z270⟩,⟨Z1304,(R (R Z4963 u87 87) u120 120),Z1304,Z1304⟩,⟨Z2240,Z5862,Z2240,Z2240⟩,⟨Z3177,(R Z6917 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z498 106),(R Z4265 u86 86),(R (R Z7788 u44 44) u116 116),(R u106 Z498 106)⟩,⟨Z1509,Z5114,Z1509,Z1509⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6248 u83 83) u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3326,(R Z7066 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨Z1821,(R Z5376 u86 86),Z1821,Z1821⟩,⟨Z2776,Z6624,Z2776,Z2776⟩,⟨Z3542,(R (R Z7304 u83 83) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R Z7584 u110 110),(R u1 Z100 1)⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R Z4865 u72 72) u120 120),(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨Z2099,Z5597,Z2099,Z2099⟩,⟨(R u127 Z3049 127),(R Z6829 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4045 u72 72),(R Z7693 u110 110),(R u15 Z317 15)⟩,⟨Z1343,(R Z4999 u120 120),Z1343,Z1343⟩,⟨Z2303,(R (R Z5968 u68 68) u83 83),Z2303,Z2303⟩,⟨Z3203,Z6970,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z539 79),(R Z4305 u86 86),(R (R Z7844 u44 44) u110 110),(R u79 Z539 79)⟩,⟨(R u96 Z1542 96),Z5160,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2596 49),(R Z6336 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z7106,Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z4738 u72 72),Z703,Z703⟩,⟨Z1893,(R (R Z5415 u86 86) u120 120),Z1893,Z1893⟩,⟨Z2829,Z6712,Z2829,Z2829⟩,⟨Z3589,(R (R Z7348 u44 44) u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3832,Z7621,(R Z166 u20 20)⟩,⟨(R Z1151 u24 24),(R Z4906 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2170 106),Z5701,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3092 u44 44),(R (R Z6852 u68 68) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4084,(R (R Z7727 u110 110) u116 116),(R u1 Z414 1)⟩,⟨Z1410,(R Z5055 u120 120),Z1410,Z1410⟩,⟨(R u48 Z2362 48),(R Z6040 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3238 63),Z6991,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z582,(R Z4363 u87 87),Z582,Z582⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5313 u86 86) u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u20 20),(R Z6456 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3436,(R Z7125 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z731 15),(R Z4759 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1924,(R Z5441 u87 87),Z1924,Z1924⟩,⟨(R u49 Z2927 49),(R (R Z6732 u68 68) u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3644,(R (R Z7394 u83 83) u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7441 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z4801 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1962 104),(R (R Z5500 u87 87) u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2986 u42 42),(R Z6782 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z249,Z3876,(R (R Z7647 u44 44) u92 92),Z249⟩,⟨(R Z1285 u81 81),(R Z4947 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨(R u63 Z3138 63),Z6888,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z471,(R Z4180 u120 120),(R (R Z7760 u44 44) u116 116),Z471⟩,⟨Z1482,(R Z5096 u87 87),Z1482,Z1482⟩,⟨(R u49 Z2522 49),Z6136,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),(R (R Z7031 u110 110) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,(R Z5339 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2745 113),(R Z6560 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3517,(R Z7166 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7484 u110 110),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4824 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2013 104),Z5554,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z3010 106),(R (R Z6815 u68 68) u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z3992 u72 72) u87 87),(R (R (R Z7679 u44 44) u92 92) u116 116),(R (R Z294 u72 72) u86 86)⟩,⟨(R u82 Z1319 82),Z4969,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u106 Z2272 106),(R Z5872 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3186,(R Z6922 u83 83),Z3186,Z3186⟩⟩,⟨⟨(R u106 Z503 106),(R Z4275 u86 86),(R Z7795 u116 116),(R u106 Z503 106)⟩,⟨Z1519,Z5128,Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R Z6272 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3333,Z7071,Z3333,Z3333⟩⟩,⟨⟨Z686,Z4692,Z686,Z686⟩,⟨(R u104 Z1845 104),(R Z5381 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6664 u116 116),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3557,(R Z7330 u83 83),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7588,(R u65 Z129 65)⟩,⟨(R (R Z1075 u81 81) u87 87),(R (R Z4873 u72 72) u120 120),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R Z2107 u42 42),(R Z5650 u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),(R (R Z6834 u44 44) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4051,Z7697,(R u79 Z344 79)⟩,⟨Z1355,(R Z5026 u120 120),Z1355,Z1355⟩,⟨Z2339,(R Z5988 u68 68),Z2339,Z2339⟩,⟨Z3218,(R Z6974 u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z550 79),(R Z4311 u86 86),(R Z7848 u44 44),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6401 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3394,(R Z7112 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z711,(R Z4743 u72 72),Z711,Z711⟩,⟨Z1899,(R Z5419 u87 87),Z1899,Z1899⟩,⟨Z2860,(R Z6718 u68 68),Z2860,Z2860⟩,⟨Z3596,(R (R Z7357 u44 44) u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3845,(R (R Z7627 u110 110) u116 116),(R u1 Z200 1)⟩,⟨Z1236,Z4911,Z1236,Z1236⟩,⟨(R u106 Z2177 106),Z5756,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3096 u44 44),(R (R Z6859 u68 68) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4111 u120 120),(R Z7731 u116 116),(R u1 Z424 1)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5075 u86 86),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6064,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6997 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4368 u87 87),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1733 u42 42),(R (R Z5318 u86 86) u87 87),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2705 49),(R (R Z6473 u44 44) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3452,Z7129,Z3452,Z3452⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4766 u72 72),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1932,(R (R Z5451 u87 87) u120 120),Z1932,Z1932⟩,⟨Z2935,(R Z6738 u68 68),Z2935,Z2935⟩,⟨Z3663,Z7413,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7449 u110 110),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4807 u72 72) u87 87),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1975 u110 110),(R (R Z5507 u87 87) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2990 u42 42),(R (R Z6788 u44 44) u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z258,Z3881,(R Z7651 u92 92),Z258⟩,⟨Z1289,(R Z4952 u87 87),Z1289,Z1289⟩,⟨Z2224,Z5816,Z2224,Z2224⟩,⟨(R u127 Z3153 127),Z6892,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4188,(R Z7764 u110 110),(R Z484 u42 42)⟩,⟨(R Z1496 u95 95),(R Z5101 u87 87),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6153 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z7035 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4572,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R Z5350 u86 86),Z1808,Z1808⟩,⟨Z2757,Z6580,Z2757,Z2757⟩,⟨Z3524,(R Z7170 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3765,(R Z7570 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1026,(R Z4836 u72 72),Z1026,Z1026⟩,⟨(R (R u104 (R Z2078 u72 72) 104) u112 112),(R Z5563 u120 120),(R (R u104 (R Z2078 u72 72) 104) u112 112),(R (R u104 (R Z2078 u72 72) 104) u112 112)⟩,⟨(R u63 Z3023 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4012 u72 72),(R (R Z7683 u92 92) u110 110),(R (R Z299 u72 72) u86 86)⟩,⟨(R u82 Z1323 82),(R Z4976 u120 120),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2282 106),Z5922,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3194,(R Z6930 u83 83),Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4280 u86 86),(R Z7811 u44 44),Z512⟩,⟨(R u96 Z1527 96),Z5137,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2572 113),(R Z6288 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R Z7078 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z691,Z4708,Z691,Z691⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5391 u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2806,(R (R Z6680 u44 44) u116 116),Z2806,Z2806⟩,⟨Z3563,(R (R Z7334 u83 83) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z150,Z3820,(R Z7594 u116 116),Z150⟩,⟨Z1096,(R Z4882 u72 72),Z1096,Z1096⟩,⟨(R u106 Z2113 106),Z5667,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3068,(R Z6838 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),(R Z4060 u86 86),(R Z7708 u110 110),(R Z375 u40 40)⟩,⟨Z1383,Z5034,Z1383,Z1383⟩,⟨(R Z2344 u110 110),(R Z6008 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z6979 u92 92) u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4331 u87 87),(R Z7852 u116 116),(R u79 Z557 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5180 u120 120),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2632 113),Z6420,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3410,(R Z7116 u92 92),Z3410,Z3410⟩⟩,⟨⟨(R Z720 u110 110),(R Z4749 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1906,(R Z5426 u87 87),Z1906,Z1906⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6722 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3620,(R Z7361 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3854,(R Z7631 u116 116),(R u1 Z212 1)⟩,⟨Z1248,Z4916,Z1248,Z1248⟩,⟨(R (R u106 Z2184 106) u110 110),Z5763,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3118 u116 116),(R Z6872 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4125 u86 86),(R Z7738 u116 116),(R u65 Z437 65)⟩,⟨Z1455,(R Z5080 u86 86),Z1455,Z1455⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6088 u110 110),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),(R Z7006 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4409 u120 120),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1737 u42 42),(R (R (R Z5324 u86 86) u87 87) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2713 49),(R Z6488 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4786 u72 72) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1942,(R Z5468 u87 87),Z1942,Z1942⟩,⟨(R u113 Z2947 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3670,(R Z7420 u116 116),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R (R Z7429 u44 44) u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R (R Z4793 u72 72) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1950 u40 40),(R (R Z5478 u87 87) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6768 u68 68) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R (R Z7638 u44 44) u92 92),(R u65 Z227 65)⟩,⟨Z1262,(R Z4938 u86 86),Z1262,Z1262⟩,⟨Z2189,(R Z5786 u120 120),Z2189,Z2189⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R (R Z6878 u68 68) u110 110) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R Z7744 u110 110),(R u65 Z449 65)⟩,⟨Z1468,(R Z5087 u86 86),Z1468,Z1468⟩,⟨(R u49 Z2510 49),Z6112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,Z7015,Z3264,Z3264⟩⟩,⟨⟨Z618,Z4448,Z618,Z618⟩,⟨Z1765,(R Z5330 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6513 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R Z7148 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3741,(R Z7458 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 (R u82 Z904 82) 84),(R Z4814 u72 72),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5524,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2998,(R (R Z6806 u68 68) u92 92),Z2998,Z2998⟩⟩,⟨⟨Z263,Z3886,(R (R Z7662 u44 44) u92 92),Z263⟩,⟨Z1298,(R Z4958 u87 87),Z1298,Z1298⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R Z6898 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4259 u86 86),(R Z7771 u44 44),(R u106 Z492 106)⟩,⟨Z1506,Z5107,Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z7058 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R Z5361 u86 86),Z1815,Z1815⟩,⟨Z2769,(R Z6612 u44 44),Z2769,Z2769⟩,⟨Z3536,(R Z7298 u83 83),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R Z7577 u92 92),(R u1 Z90 1)⟩,⟨Z1046,(R Z4847 u72 72),Z1046,Z1046⟩,⟨Z2083,(R Z5584 u120 120),Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4041 u72 72),Z7688,(R u15 Z309 15)⟩,⟨(R u82 Z1334 82),Z4990,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2295,Z5946,Z2295,Z2295⟩,⟨Z3199,Z6961,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4301 u86 86) u120 120),(R (R Z7837 u110 110) u116 116),(R u15 Z524 15)⟩,⟨Z1536,Z5156,Z1536,Z1536⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6316,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3372,(R Z7103 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z696,(R (R Z4735 u72 72) u86 86),Z696,Z696⟩,⟨Z1881,(R (R Z5409 u86 86) u120 120),Z1881,Z1881⟩,⟨(R u63 Z2820 63),(R Z6700 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3579,(R Z7343 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,Z7611,(R Z162 u20 20)⟩,⟨Z1141,(R (R Z4902 u72 72) u120 120),Z1141,Z1141⟩,⟨(R u106 Z2164 106),Z5679,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3082,(R Z6846 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z406,Z4073,(R (R Z7724 u44 44) u116 116),Z406⟩,⟨Z1397,Z5049,Z1397,Z1397⟩,⟨(R u48 Z2352 48),(R Z6024 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3233 63),(R Z6988 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z573,(R (R Z4359 u87 87) u120 120),Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z6444,Z2658,Z2658⟩,⟨Z3420,Z7122,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R Z4755 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1920,(R Z5437 u87 87),Z1920,Z1920⟩,⟨(R u49 Z2914 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3639,(R (R Z7391 u44 44) u83 83),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R Z7433 u92 92),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R (R Z4798 u72 72) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1956,(R Z5486 u87 87),Z1956,Z1956⟩,⟨Z2972,(R (R (R Z6775 u68 68) u83 83) u110 110),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R Z7642 u92 92),(R u65 Z239 65)⟩,⟨Z1273,(R Z4943 u86 86),Z1273,Z1273⟩,⟨(R (R Z2211 u44 44) u47 47),Z5802,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3128 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z460,Z4168,(R Z7754 u44 44),Z460⟩,⟨Z1479,(R Z5092 u87 87),Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z6125,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R Z7028 u44 44) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4476,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1785,(R Z5335 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3503,(R (R Z7163 u44 44) u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R Z7480 u44 44) u116 116),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4820 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2007 104),Z5546,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3007 106),(R Z6810 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z272,(R (R Z3985 u72 72) u86 86),(R (R Z7673 u44 44) u92 92),Z272⟩,⟨Z1307,(R Z4964 u87 87),Z1307,Z1307⟩,⟨Z2241,(R Z5866 u120 120),Z2241,Z2241⟩,⟨Z3182,(R Z6919 u83 83),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z500 106),(R Z4267 u86 86),(R Z7789 u44 44),(R u106 Z500 106)⟩,⟨Z1510,Z5115,Z1510,Z1510⟩,⟨Z2541,(R Z6256 u83 83),Z2541,Z2541⟩,⟨Z3327,(R Z7067 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z677,Z4648,Z677,Z677⟩,⟨Z1822,(R Z5377 u86 86),Z1822,Z1822⟩,⟨Z2778,Z6628,Z2778,Z2778⟩,⟨Z3543,(R Z7306 u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R Z7585 u116 116),(R u1 Z103 1)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u87 87),(R Z4866 u72 72),(R (R (R Z1071 u81 81) u86 86) u87 87),(R (R (R Z1071 u81 81) u86 86) u87 87)⟩,⟨Z2102,(R Z5622 u120 120),Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z6830 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4047 u72 72),(R Z7694 u116 116),(R u15 Z318 15)⟩,⟨Z1349,Z5001,Z1349,Z1349⟩,⟨Z2304,(R Z5980 u68 68),Z2304,Z2304⟩,⟨Z3208,(R Z6971 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z543 79),(R Z4307 u86 86),(R (R Z7845 u44 44) u110 110),(R u79 Z543 79)⟩,⟨Z1545,(R Z5162 u120 120),Z1545,Z1545⟩,⟨(R u49 Z2597 49),(R Z6340 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7107 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4739 u72 72),Z705,Z705⟩,⟨Z1894,(R (R Z5416 u86 86) u120 120),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6713 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,(R (R Z7349 u83 83) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3837,Z7622,(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),Z4907,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),(R Z5705 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,(R Z6854 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z415 1),Z4100,(R Z7728 u110 110),(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5056,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u48 Z2363 48),Z6052,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3241 63),Z6992,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4364 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5314 u86 86) u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u20 20),(R Z6460 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3437,Z7126,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),(R Z4762 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R Z5442 u87 87),Z1929,Z1929⟩,⟨(R u49 Z2929 49),(R Z6735 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3647,(R Z7397 u83 83),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7444,(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z4803 u72 72) u87 87),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z1963 104),(R Z5501 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2987,(R Z6783 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z250,Z3877,(R (R Z7648 u92 92) u110 110),Z250⟩,⟨(R Z1286 u81 81),(R (R Z4949 u86 86) u120 120),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2218,Z5810,Z2218,Z2218⟩,⟨(R u63 Z3140 63),(R Z6889 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4181,(R Z7761 u44 44),(R Z481 u42 42)⟩,⟨Z1490,(R Z5097 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7032 u110 110),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4504 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,(R Z5342 u86 86),Z1798,Z1798⟩,⟨Z2750,Z6564,Z2750,Z2750⟩,⟨Z3519,(R (R Z7167 u110 110) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7487 u116 116),(R u65 Z66 65)⟩,⟨Z943,(R Z4825 u72 72),Z943,Z943⟩,⟨Z2029,(R Z5556 u120 120),Z2029,Z2029⟩,⟨Z3013,(R Z6817 u68 68),Z3013,Z3013⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z3996 u72 72),(R (R Z7680 u44 44) u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨Z1320,Z4970,Z1320,Z1320⟩,⟨Z2276,Z5882,Z2276,Z2276⟩,⟨Z3188,(R Z6924 u83 83),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z504 106),(R Z4276 u86 86),(R (R Z7808 u44 44) u110 110),(R u106 Z504 106)⟩,⟨Z1520,Z5132,Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R (R Z6276 u44 44) u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3335,Z7072,Z3335,Z3335⟩⟩,⟨⟨Z688,(R Z4700 u120 120),Z688,Z688⟩,⟨Z1846,(R Z5384 u86 86),Z1846,Z1846⟩,⟨(R (R Z2802 u86 86) u120 120),Z6668,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3559,(R Z7331 u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3814,Z7589,(R (R Z139 u68 68) u83 83)⟩,⟨Z1084,(R Z4874 u72 72),Z1084,Z1084⟩,⟨(R Z2108 u42 42),(R Z5651 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z6835 u68 68) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4052,Z7699,(R (R Z349 u72 72) u87 87)⟩,⟨Z1356,Z5027,Z1356,Z1356⟩,⟨Z2341,(R Z5992 u68 68),Z2341,Z2341⟩,⟨Z3221,(R Z6976 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z551 79),(R Z4316 u87 87),(R (R Z7849 u110 110) u116 116),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5167,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6404 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R (R Z7113 u44 44) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z714,(R Z4745 u72 72),Z714,Z714⟩,⟨Z1900,(R Z5421 u87 87),Z1900,Z1900⟩,⟨Z2870,(R (R Z6719 u68 68) u92 92),Z2870,Z2870⟩,⟨Z3602,(R (R Z7358 u83 83) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,(R Z7628 u110 110),(R u1 Z201 1)⟩,⟨Z1239,Z4912,Z1239,Z1239⟩,⟨(R u106 Z2178 106),(R Z5758 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3097 u44 44),(R Z6861 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4112 u120 120),Z7733,(R u1 Z426 1)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5076 u86 86),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6998 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z595,Z4376,Z595,Z595⟩,⟨(R Z1734 u42 42),(R (R Z5319 u86 86) u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,(R Z7133 u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z742 79),(R Z4767 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R Z5452 u87 87),Z1933,Z1933⟩,⟨(R u113 Z2940 113),(R Z6739 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3665,Z7414,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7450 u116 116),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1977,(R Z5508 u87 87),Z1977,Z1977⟩,⟨(R Z2991 u42 42),(R (R Z6789 u68 68) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z259,Z3882,(R (R Z7655 u44 44) u92 92),Z259⟩,⟨Z1291,(R Z4953 u87 87),Z1291,Z1291⟩,⟨Z2229,(R Z5835 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6893,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4253 u86 86) u87 87),(R Z7765 u110 110),(R Z485 u42 42)⟩,⟨(R Z1497 u95 95),Z5102,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2528 113),(R Z6156 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),(R Z4577 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,(R Z5351 u86 86),Z1809,Z1809⟩,⟨Z2764,(R Z6584 u44 44),Z2764,Z2764⟩,⟨Z3525,(R Z7171 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R (R Z7573 u44 44) u92 92),(R u65 Z70 65)⟩,⟨Z1027,(R Z4837 u72 72),Z1027,Z1027⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z5565,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u63 Z3024 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,(R Z4020 u72 72),(R (R Z7684 u92 92) u110 110),Z300⟩,⟨Z1324,Z4977,Z1324,Z1324⟩,⟨(R u106 Z2283 106),Z5930,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3195,(R Z6931 u83 83),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R Z4283 u86 86),(R (R Z7812 u110 110) u116 116),(R u15 Z513 15)⟩,⟨(R u96 Z1529 96),Z5148,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2573 113),(R Z6292 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,(R Z7079 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z692,(R Z4724 u120 120),Z692,Z692⟩,⟨Z1871,(R (R Z5394 u86 86) u120 120),Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6684 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3566,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z7595,Z152⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4893 u72 72),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2115 106),(R Z5669 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3071,(R Z6840 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4061 u87 87),(R Z7709 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),Z5042,(R (R (R Z1388 u83 83) u92 92) u95 95),(R (R (R Z1388 u83 83) u92 92) u95 95)⟩,⟨(R Z2345 u110 110),(R (R Z6012 u44 44) u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3227 u110 110),(R Z6980 u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z562,(R Z4332 u87 87),Z562,Z562⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z5182,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2634 113),Z6428,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z7117 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z721 u110 110),(R Z4750 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1911,(R (R Z5428 u87 87) u120 120),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6723 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3632,(R (R Z7365 u44 44) u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3858,Z7632,(R u1 Z213 1)⟩,⟨Z1254,(R Z4918 u120 120),Z1254,Z1254⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5776 u120 120),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6873 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4127 u86 86),Z7739,(R u65 Z440 65)⟩,⟨Z1456,(R Z5082 u86 86),Z1456,Z1456⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6092 u116 116),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R Z7011 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4411 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u106 Z1749 106),(R (R Z5325 u86 86) u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2717 49),(R Z6489 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,(R Z7141 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4787 u72 72) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,(R (R Z5470 u87 87) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R Z6746 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3672,Z7422,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35415 ok35415)
