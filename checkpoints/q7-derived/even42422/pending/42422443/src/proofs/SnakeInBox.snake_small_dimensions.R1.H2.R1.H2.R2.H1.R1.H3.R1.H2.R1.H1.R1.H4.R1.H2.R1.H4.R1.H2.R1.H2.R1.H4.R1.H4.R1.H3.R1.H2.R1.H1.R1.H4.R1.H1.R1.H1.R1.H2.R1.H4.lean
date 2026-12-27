import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 97867675353126) (lf 57349)) (node (lf 86322065875085) (lf 1135026965952036954) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638077577) (lf 819747495453573160) (lf 15638077577) (lf 15638077577)) (node (lf 136904835899561) (lf 1004393985764278284) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268778631) (lf 3260741) (lf 129756465823826) (lf 10268778631)) (node (lf 100617059377319) (lf 131951059927056) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605092909203) (lf 981879282807078956) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 1004423674591936554) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971407) (lf 100065759117336) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033349713947) (lf 9298113876334496874550) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298276040563618513108) (lf 1004417079266902084) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295474325) (lf 878301994438541356) (lf 14295474325) (lf 14295474325)) (node (lf 33539064438813) (lf 783712101364776988) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 138553095848026) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 747672308961034248) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3522841) (lf 115460130095146) (lf 1597579)) (node (lf 221199) (lf 702640711002193936) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 954855485616947240) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 1044912086343999500) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3457359) (lf 8117477227315245695044) (lf 2885804043)) (node (lf 7046766631) (lf 1134986279256850448) (lf 7046766631) (lf 7046766631)) (node (lf 64327135043605) (lf 1080958476085887020) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 13288333382) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817677) (lf 3219847) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308920467) (lf 954846689523925016) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029609626) (lf 131953878499386) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 1004418178912763974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 107214598045750) (lf 12282159251) (lf 12282159251)) (node (lf 8657575997) (lf 7600896313666168111132) (lf 8657575997) (lf 8657575997)) (node (lf 7852630117) (lf 1135020364117311566) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 1044909887320457224) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13959299132) (lf 13221601413)) (node (lf 1826959) (lf 9150341744470226436112) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125297862) (lf 9150539916047970631720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 936830092729516052) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3490135) (lf 9002956978249003581520) (lf 24740957921293)) (node (lf 129204361732267) (lf 6420223625954293252120) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443416725) (lf 116559910174766) (lf 16443416725) (lf 16443416725)) (node (lf 16577880275) (lf 15570108511) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9150512885654113337368) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861148) (lf 16643981376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284712) (lf 1099000918181838922) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268876937) (lf 1080971125435793466) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 117658213859356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 9298276037806919712880) (lf 7047274535) (lf 7047274535)) (node (lf 1958111) (lf 114358605185036) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 115462009143366) (lf 13355835527)) (node (lf 88521156264080) (lf 100065222246416) (lf 88521156264080) (lf 88521156264080)) (node (lf 16174948497) (lf 7822239236948668891180) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907278172292) (lf 3195235) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59927477723149) (lf 7600833261072361553944) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430036119) (lf 954863182198341686) (lf 14430036119) (lf 14430036119)) (node (lf 13724936101522781798484) (lf 990889780932476978) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83418980732527781374738436) (lf 1135014318951071772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405158271735889944) (lf 9298275989428408090648) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 1827035) (lf 1135043453861691456) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 1062970465587028060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 16644595832) (lf 14698111115) (lf 14698111115)) (node (lf 15503777927) (lf 9298239962830412316700) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 1004410478170505224) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050865) (lf 114359142055956) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 114360350015526) (lf 155655)) (node (lf 121506840682645) (lf 5756068777307456864272) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 819747497601056808) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145129) (lf 14966423564) (lf 16175145129) (lf 16175145129))) (node (node (lf 92919001325701) (lf 3211591) (lf 134155183489116) (lf 92919001325701)) (node (lf 127005875314855) (lf 7896134284241535614992) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206032956583854226) (lf 1135001672419377196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323242088) (lf 1099000916034355242) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 3539313) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 8855256894083166552088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 9150666024534118629430) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 963877534184423468) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311917) (lf 9150368772665060474908) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 136355548954736) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 9127297032) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 872488965) (lf 3359007) (lf 134151828045866) (lf 872488965)) (node (lf 1319063) (lf 702640713149677584) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 1134999473396121640) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 860280997248581652) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3211601) (lf 8560235113882099269700) (lf 9597722763)) (node (lf 15637749927) (lf 6346382606463792283672) (lf 15637749927) (lf 15637749927)) (node (lf 16443416787) (lf 9298276000423524368428) (lf 16443416787) (lf 16443416787)) (node (lf 1990771) (lf 14966931530) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466517) (lf 1116976278525181976) (lf 1466517) (lf 1466517)) (node (lf 68725987057755) (lf 9150539925943575281722) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147497) (lf 1044943978019749958) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 9150422815860589019164) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 981901273442500692) (lf 16443580645) (lf 16443580645)) (node (lf 2105595) (lf 8117504215927661133832) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3359023) (lf 15838576700) (lf 1105927)) (node (lf 2214830097) (lf 6862963493724590800912) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 9150666016837537234984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 990873288258060308) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 9003056058540317540434) (lf 9887652997285959254020)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470204565) (lf 138550143057966) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 15839518828) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 13087473688) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 9150539907251877609496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103053717661) (lf 1135020364117164096) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255332411) (lf 990906280049344592) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378259) (lf 548928) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 136349911810076) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 129755190755423) (lf 16577798375) (lf 16577798375)) (node (lf 2105473) (lf 129751768203276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3178813) (lf 134153707094086) (lf 1122313)) (node (lf 1417385) (lf 102264245534736) (lf 1417385) (lf 1417385)) (node (lf 63227757764691) (lf 837764092986343468) (lf 63227757764691) (lf 63227757764691)) (node (lf 7449731119) (lf 1004423674323501094) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3211625) (lf 1140973575) (lf 1140973575)) (node (lf 15906218155) (lf 8855211858086892765208) (lf 15906218155) (lf 15906218155)) (node (lf 1761493) (lf 1135007169977516086) (lf 1761493) (lf 1761493)) (node (lf 139104664576213) (lf 122608700391484) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046451145187332) (lf 878304193193394216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 756690503600504860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695248) (lf 131955220676686) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926889492573) (lf 1099005865245966440) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 963883583041880142) (lf 33537051025429) (lf 33537051025429)) (node (lf 1712327) (lf 774711499179786280) (lf 1712327) (lf 1712327)) (node (lf 13282196226605860044840) (lf 936823495659749384) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 134151559610406) (lf 1106053)) (node (lf 8117288054694580748428) (lf 684626312492679184) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 837761893963087912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 1004410478438940684) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268844169) (lf 3342663) (lf 7748515314347014651954) (lf 10268844169)) (node (lf 127005875298439) (lf 9298086833846011674640) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327672045651) (lf 11543511084) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132188991568) (lf 1564732) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289668611578869858322) (lf 102264782405656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733373595) (lf 954865381221597242) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 1062972120760156228) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 1135014320024813612) (lf 3691175955) (lf 3691175955)) (node (lf 532543) (lf 100066027552796) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 8043735292514105196622) (lf 1990891) (lf 1990891)) (node (lf 1153060609204256988) (lf 114358336749576) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 115460666966066) (lf 4630618117)) (node (lf 1269911) (lf 6715371526736136437776) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929432590) (lf 131952670539816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 1004400583371014164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3195219) (lf 9003056050843736145988) (lf 11476787339)) (node (lf 1400875) (lf 702645109048705048) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 9297978763947629002798) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896947) (lf 14966980688) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 1597475) (lf 1543675923) (lf 1543675923)) (node (lf 16376021140) (lf 117657945423896) (lf 16376021140) (lf 16376021140)) (node (lf 68725718605853) (lf 9298239979323086733370) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515496) (lf 1099000917913403462) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677893641) (lf 1116999922186387510) (lf 1677893641) (lf 1677893641)) (node (lf 1630403) (lf 954848888547180572) (lf 1630403) (lf 1630403)) (node (lf 1941733) (lf 1135023662652194900) (lf 1941733) (lf 1941733)) (node (lf 2105535) (lf 81373255860236) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 114362363281476) (lf 4764803079)) (node (lf 4362346521) (lf 7822194185559232315408) (lf 4362346521) (lf 4362346521)) (node (lf 62127843434513) (lf 783720897457799212) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 1062930883168428052) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064430763) (lf 8855193843688383250456) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 47834326425623) (lf 837769590544482358) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306159701) (lf 122607492366386) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 14161436819) (lf 14161436819)) (node (lf 8120705079) (lf 8855419023669752184856) (lf 8120705079) (lf 8120705079)) (node (lf 138553297944732) (lf 1135023662652096576) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599019) (lf 1099000918584492112) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 131954482479168) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 8043735265026314502172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1004384089891045384) (lf 16040911015) (lf 16040911015)) (node (lf 8658067521) (lf 9002947933666353479692) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 134153975529546) (lf 9739988966106397196292)) (node (lf 1876137) (lf 954842291477413904) (lf 1876137) (lf 1876137)) (node (lf 102157552558725185994768402) (lf 837764095133827116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 12819185706) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3342697) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 6862972505321892069400) (lf 1433647) (lf 1433647)) (node (lf 2040021) (lf 12214599734) (lf 2040021) (lf 2040021)) (node (lf 139104933028053) (lf 122610311200828) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 9150341751067296202780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450596896) (lf 14227865684) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68726792364093) (lf 7231754255613330292744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 1080977173353726030) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630345) (lf 9297933724652820332584) (lf 1630345) (lf 1630345)) (node (lf 132506789404841) (lf 990866691188293640) (lf 132506789404841) (lf 132506789404841)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 107763548586026) (lf 1138823)) (node (lf 990879889489035404) (lf 9150269686876188377104) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410416439435) (lf 9150422822457658785832) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 945832893937762316) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3260747) (lf 1098992666072973372) (lf 1138699)) (node (lf 1035927981128999046) (lf 9150539902853831098384) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158293) (lf 927836087681400876) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057856721) (lf 13154902084) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 9150422813661565763608) (lf 12282388627) (lf 12282388627)) (node (lf 138003407790235) (lf 1135009369000771642) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880247) (lf 936857580520210502) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 927848737299611694) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 9150404801462079504412) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 963883576398102606) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 129751499767816) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1122437) (lf 3309863) (lf 134152364916786) (lf 1122437)) (node (lf 1237135) (lf 7600815242275805528080) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 8855364989270316662824) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144620) (lf 891794096455729172) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3359063) (lf 8117513259410799607882) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 8855139800492854706200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443482325) (lf 95663954591790) (lf 16443482325) (lf 16443482325)) (node (lf 16577896691) (lf 14765514844) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 878304191582781456) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 136349643374616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 14362001472) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 1004418179181199434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893333) (lf 13087752250) (lf 10268893333) (lf 10268893333)) (node (lf 1459221260487139394) (lf 1116978477548437532) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 1117012562409160794) (lf 1892455) (lf 1892455)) (node (lf 2056383) (lf 97865930522636) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 129755526299716) (lf 10134560903)) (node (lf 6510092321) (lf 9297933711458680799248) (lf 6510092321) (lf 6510092321)) (node (lf 1513271052884099088) (lf 6863008545114027376684) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135039063399366828) (lf 12819152934) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 6715389545532692463640) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 9150422830154240180278) (lf 14430134471) (lf 14430134471)) (node (lf 112434676557187077582389332) (lf 1004413779524010034) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362412057) (lf 1116976278525444120) (lf 4362412057) (lf 4362412057)) (node (lf 794719) (lf 136347495694400) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 1062964968028889170) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 15503843527) (lf 9298113862040845713436) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 9127583752) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969249) (lf 93468420816916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740061028098951421956) (lf 3547567) (lf 129756331606096) (lf 9740061028098951421956)) (node (lf 1368103) (lf 1134986279256588304) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 11543248940) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 1004410480452206634) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3309933) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 9150368770466037219352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136353804877976) (lf 9150512902146787754038) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104664461525) (lf 891820484734795844) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268876933) (lf 981891932425502760) (lf 10268876933) (lf 10268876933)) (node (lf 9224227823600260169882) (lf 7822194192156302082076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 119861129461846) (lf 876647) (lf 876647)) (node (lf 139105067245805) (lf 7748299118475156291592) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127537679366701088780) (lf 1080981571400237142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1908933) (lf 7600842277067709333544) (lf 1908933) (lf 1908933)) (node (lf 136905372803301) (lf 1062924286098661384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 9002956945263654748180) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 11140562982) (lf 90117)) (node (lf 121506572230805) (lf 131954482479200) (lf 121506572230805) (lf 121506572230805)) (node (lf 1908873) (lf 100066832859176) (lf 1908873) (lf 1908873)) (node (lf 15638241449) (lf 1004396184787566604) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520455) (lf 3293509) (lf 134154512400466) (lf 11342520455)) (node (lf 96218610196615) (lf 136349106503696) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056162730178) (lf 94564442964012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926084186217) (lf 1044940128319766570) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3457393) (lf 13892968591) (lf 13892968591)) (node (lf 855780147877691534) (lf 7600878297068635340824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104575551798932480008470554) (lf 981884780768084022) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 878304193461829676) (lf 14295408773) (lf 14295408773)) (node (lf 68723570860077) (lf 95667980976156) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 16107044960) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 93467615510536) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3391773) (lf 120957688315946) (lf 1597587)) (node (lf 188431) (lf 85771570872336) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 92365419708456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 1062926485121916940) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3490127) (lf 9002920942854914785348) (lf 2885902347)) (node (lf 57727112241161) (lf 9150666003643397701648) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308438262509879316) (lf 1116987273641721900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837136) (lf 14966898758) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 720655664502898824) (lf 3375485) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 981868287690801176) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 136351925076026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 990900782491205702) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 13087719478) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 7822257242551085383708) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 9150666037728258162766) (lf 7315693637) (lf 7315693637)) (node (lf 909407) (lf 7748515291257270468616) (lf 909407) (lf 909407)))) (node (node (node (lf 1220741) (lf 3375405) (lf 14093533244) (lf 1220741)) (node (lf 8191210140627507527822) (lf 9297915697060171284496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8191291231262545068174) (lf 9298113868637915480104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 1004417076045676564) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 80999653353768227677749252) (lf 3539287) (lf 8560280156475442823248) (lf 80999653353768227677749252)) (node (lf 102815948431499) (lf 6715371531134182948888) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007206597) (lf 11677728814) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 15571083368) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 107212584779800) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 9298086838244058185752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766869) (lf 16912449600) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 945870283775557712) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 1116999922454822970) (lf 10805780617) (lf 10805780617)) (node (lf 15369674949) (lf 119857237147676) (lf 15369674949) (lf 15369674949)) (node (lf 7449927751) (lf 122605479125012) (lf 7449927751) (lf 7449927751)) (node (lf 1958079) (lf 115458116829196) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 120959567364166) (lf 11208417415)) (node (lf 319523) (lf 7822239221555506102288) (lf 319523) (lf 319523)) (node (lf 131955422773392) (lf 819749696624312364) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523460) (lf 3228003) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11068532865973856059404) (lf 7822194189957278826520) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116164807) (lf 100062001102902) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250566740) (lf 1044940128856637490) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187346) (lf 878296496611885096) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1405189058061467672) (lf 6346436651858344083484) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1827031) (lf 116562057658446) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 1099000919389798492) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 16913031292) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 891787499385962504) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018097) (lf 115458653700116) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 115459861659686) (lf 155659)) (node (lf 121506840682637) (lf 6198790635077291409424) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979607051) (lf 8855256902879259574312) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712016041) (lf 1004400582834143244) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268778629) (lf 3227975) (lf 129757942218856) (lf 10268778629)) (node (lf 127004935774343) (lf 8043708236831480463376) (lf 127004935774343) (lf 127004935774343)) (node (lf 8929206034056095482002) (lf 113261241024556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577312605488510992464) (lf 12819251250) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143082815497) (lf 3178869) (lf 18143082815497) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 9150404799263056248856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 9298276005921082507318) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986896951) (lf 1044942878508122180) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910023) (lf 981891932693938220) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311901) (lf 9297942725255005323292) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 138554572243056) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975708) (lf 107761266884616) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 11945869362) (lf 1409359877)) (node (lf 1319055) (lf 9150287701274697891856) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 113260972589096) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 12819005460) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3244369) (lf 9002956971651933814852) (lf 10403029131)) (node (lf 128104447402121) (lf 6420169582758764707864) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916693) (lf 6863008546213539004462) (lf 14295916693) (lf 14295916693)) (node (lf 7986913395) (lf 13959299135) (lf 7986913395) (lf 7986913395))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2007219) (lf 1134990677303099416) (lf 2007219) (lf 2007219)) (node (lf 53332555816989) (lf 9298113878533520130106) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122665) (lf 1044943972181205062) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7896026202252887867526) (lf 981891933365026870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 9297996768450533867548) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 8855419056655101018196) (lf 1908965) (lf 1908965)) (node (lf 2105591) (lf 8117513223126915891208) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 16375513148) (lf 1006706695)) (node (lf 4362346525) (lf 774698305040252944) (lf 4362346525) (lf 4362346525)) (node (lf 1712209) (lf 9298275998224501112872) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1004423673115541524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720907) (lf 3244381) (lf 9003074085033454960744) (lf 86321394720907)) (node (lf 129204361715851) (lf 7600815246673852039192) (lf 129204361715851) (lf 129204361715851)) (node (lf 9003002017000365523092) (lf 1080959575597514798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 16376127604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 927848735823216664) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9298113859841822457880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944788) (lf 981901273039798336) (lf 138553297944788) (lf 138553297944788)) (node (lf 8255266875) (lf 990906273606893648) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378251) (lf 1597504) (lf 1946378251) (lf 1946378251)) (node (lf 56630687948871) (lf 138548935098396) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 630578720997998600) (lf 15638257863) (lf 15638257863)) (node (lf 8658067577) (lf 134149814779916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 114362765934666) (lf 13745036271623)) (node (lf 11611218053) (lf 9297996761853464100880) (lf 11611218053) (lf 11611218053)) (node (lf 47834460741651) (lf 102266124582956) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194347) (lf 1044957720237375526) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3228009) (lf 3154255887) (lf 3154255887)) (node (lf 130303739125901) (lf 9150359763266782461976) (lf 130303739125901) (lf 130303739125901)) (node (lf 2040023) (lf 113261912113206) (lf 2040023) (lf 2040023)) (node (lf 16980549875) (lf 108858027065404) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 107213658521640) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 92369446043676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600452128) (lf 136353267253326) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727329366109) (lf 1099008066416705644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 981897981551394894) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638077639) (lf 94569274638376) (lf 15638077639) (lf 15638077639)) (node (lf 13282196226605860028456) (lf 1004417075240370184) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1044926379994873894) (lf 1138821)) (node (lf 990879889489084564) (lf 83572547584016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328519691862294538) (lf 102265856147496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 891789698409218060) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342585993) (lf 3162443) (lf 936859778536783932) (lf 11342585993)) (node (lf 819750800968704134) (lf 8043735258429244735504) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132995624981) (lf 131952938975276) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 778300) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512728588) (lf 3309941) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289920813158002606098) (lf 7822257240352062128152) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855819) (lf 102261024358458) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130775) (lf 1099000917779185732) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 878301994572759086) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 7822239228152575868956) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 954876377143345230) (lf 1925315) (lf 1925315)) (node (lf 1056891) (lf 115457848393736) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 120958225186866) (lf 4630683653)) (node (lf 1269903) (lf 6862945479326081286160) (lf 1269903) (lf 1269903)) (node (lf 114912858300615) (lf 136350717116456) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 122605479100436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3277139) (lf 9003074065242245660740) (lf 13624270987)) (node (lf 32438747504683) (lf 85772107743256) (lf 32438747504683) (lf 32438747504683)) (node (lf 117112149942421) (lf 102266258800686) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255332435) (lf 14094426194) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812111379) (lf 878294295977984016) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 119856968712216) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 9298276008120105762874) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 936859779543466058) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2214797321) (lf 1135014320695902262) (lf 2214797321) (lf 2214797321)) (node (lf 1663171) (lf 963856087936139292) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 981902372954128470) (lf 16443547845) (lf 16443547845)) (node (lf 2056439) (lf 91268860657676) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3227955) (lf 115461874925636) (lf 4764917767)) (node (lf 6509830169) (lf 774698307187736592) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192721) (lf 7600842279266732589100) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152620) (lf 1062972117538930708) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743109) (lf 3408225) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 9150341748868272947224) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12618104422856248672326) (lf 102266795671606) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867109) (lf 882803389875388466) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691323417) (lf 9150566928849641881624) (lf 3691323417) (lf 3691323417)) (node (lf 1135028616763703452) (lf 117654187327552) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 136352529055808) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 954848889352650780) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1004393985495842824) (lf 16577781959) (lf 16577781959)) (node (lf 8658034801) (lf 8117513225325939146764) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740061023700435124228) (lf 3473729) (lf 115462680232016) (lf 9740061023700435124228)) (node (lf 1417349) (lf 79171280175120) (lf 1417349) (lf 1417349)) (node (lf 102158438020455122562727954) (lf 8855274919476792344620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 14966669354) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3178861) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 783709902341521432) (lf 25841409253391) (lf 25841409253391)) (node (lf 1745049) (lf 131953610063926) (lf 1745049) (lf 1745049)) (node (lf 16980582645) (lf 127556167467068) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295408787) (lf 927848736896958504) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078634) (lf 9297915703657241051164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 131955623329876) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 8559919828922833928200) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 15637995657) (lf 6715398561528040243240) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 1004423672310235144) (lf 16712016103) (lf 16712016103)) (node (lf 3293443) (lf 9002893894868871446548) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 108863060230186) (lf 1204359)) (node (lf 270359) (lf 6198808649475800924176) (lf 270359) (lf 270359)) (node (lf 129206509461643) (lf 9297996775047603634216) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040960235) (lf 1004418175020449804) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 3293515) (lf 990907372917112892) (lf 1812045835)) (node (lf 1035927981531652230) (lf 8855401004873196158992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672045637) (lf 8855364991469339918380) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347153) (lf 13154115652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 3449251) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 9297996766251510611992) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 113262180548666) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 1004417079401119814) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 107214061436974) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 9297978754052024352796) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 981897974907617358) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 134149546344456) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13153894460) (lf 13221568645)) (node (lf 1564823) (lf 7822176171160722800656) (lf 1564823) (lf 1564823)) (node (lf 113813078204559) (lf 9150512894450206359592) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 1004411578487455764) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 9002956974950468698186) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 9150287705672744402968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832803989) (lf 1080959575597252654) (lf 14832803989) (lf 14832803989)) (node (lf 16846332147) (lf 14764728412) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 13087408144) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 138548666662936) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861204) (lf 14630469696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249018101) (lf 990902975072010314) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893321) (lf 927848738104918074) (lf 10268893321) (lf 10268893321)) (node (lf 1459212463387459588) (lf 1134992876326354972) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449944167) (lf 1135026961187078234) (lf 7449944167) (lf 7449944167)) (node (lf 2023663) (lf 9395732492) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 134153572876356) (lf 11208302727)) (node (lf 10805813401) (lf 95667175669776) (lf 10805813401) (lf 10805813401)) (node (lf 16174948559) (lf 819749694476828716) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 14966636582) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124898317) (lf 6862963498122637312024) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650899) (lf 9297996782744185028662) (lf 16577650899) (lf 16577650899)) (node (lf 13724936103172250681444) (lf 936846585403932722) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705065) (lf 1134990677303361560) (lf 8120705065) (lf 8120705065)) (node (lf 778331) (lf 138546787385408) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 1062972121699680338) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 14631329882) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 981870487116922908) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 14966390792) (lf 1908841) (lf 1908841)) (node (lf 8657969217) (lf 97866467393556) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 84122371432583) (lf 3178821) (lf 134154378182736) (lf 84122371432583)) (node (lf 30239724216359) (lf 113259361976336) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 927836086473326636) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 936842187357421610) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3342701) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 9297942723055982067736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 9298086854736732602422) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 1004411581708681284) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295441557) (lf 107213658783784) (lf 14295441557) (lf 14295441557)) (node (lf 35738222026797) (lf 774704904257503260) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 14362083414) (lf 942183) (lf 942183)) (node (lf 139105067245789) (lf 9002677715489687502856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613961) (lf 9150368779262130241576) (lf 1613961) (lf 1613961)) (node (lf 16175145189) (lf 1099000913752653832) (lf 16175145189) (lf 16175145189)) (node (lf 3178761) (lf 9003001981259928535060) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 107763280150566) (lf 155653)) (node (lf 121506572230797) (lf 138551552344160) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044949476048404616) (lf 7600878305864728363048) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712081641) (lf 12818939916) (lf 16712081641) (lf 16712081641))) (node (node (lf 84122371432581) (lf 3342661) (lf 127558113624156) (lf 84122371432581)) (node (lf 127005338443943) (lf 138548129792016) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043744303020015894674) (lf 1080958476085624876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695761) (lf 1044928579018416170) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 7822239225953552613400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 1080963973644025910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147507) (lf 1004418178778546244) (lf 8121147507) (lf 8121147507))) (node (node (lf 7822122132367603810436) (lf 13087637548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570860061) (lf 7822203199355556839452) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 16643981408) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 8560054936911655288840) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 873778601320824964) (lf 3490077) (lf 127554758180906) (lf 873778601320824964)) (node (lf 86441664369572614215221262) (lf 7822122127965194256400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1080956277062369320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1099000914021089292) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3539279) (lf 9002947964452679057476) (lf 5033385995)) (node (lf 7046766601) (lf 9298239956233342550032) (lf 7046766601) (lf 7046766601)) (node (lf 14832804051) (lf 1135001672419639340) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731804368) (lf 13557555274) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 83569326686232) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 138550948364346) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 990900776048754758) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 837755299040804892) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 9298239990318203011150) (lf 7852564549) (lf 7852564549)) (node (lf 909375) (lf 9002893888271801679880) (lf 909375) (lf 909375)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 14764703804) (lf 13221666949)) (node (lf 1318945) (lf 6420241635954756255760) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297806) (lf 1080956277062631464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 945837291984273428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 9003002014245277368400) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 6862945483724127797272) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330671253) (lf 131953073193006) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 15839256684) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 10200834072) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 954846690329395224) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733455517) (lf 113256140750912) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 945870277333106768) (lf 8389615707) (lf 8389615707))) (node (node (lf 720660063086346376) (lf 1135014320964337722) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295801989) (lf 10469769244) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 122606687084582) (lf 6912794663) (lf 6912794663)) (node (lf 1827007) (lf 120955675049996) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 127556637229126) (lf 13356032135)) (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 9150404810258172526636) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 1004417077253636134) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 1351139265865949196) (lf 8043555118842196099096) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 118211661586583) (lf 1080963973643763766) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 1062972119552196658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 878297596123529256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 6715371533333206204444) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 119860592590926) (lf 1827023) (lf 1827023)) (node (lf 68727732019293) (lf 1062977068226936936) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 954876376337989667) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 6715389554328785485864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1004411577682149384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 141304157634800) (lf 120956211920916) (lf 141304157634800) (lf 141304157634800))))) (node (node (node (node (lf 286739) (lf 3375377) (lf 127554489745446) (lf 286739)) (node (lf 121506572181645) (lf 6346364587667236257808) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694914) (lf 9150404808059149271080) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9150666052579048063144) (lf 122604942229516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342520453) (lf 3260743) (lf 134155988795496) (lf 11342520453)) (node (lf 100617059360903) (lf 927820694518611984) (lf 100617059360903) (lf 100617059360903)) (node (lf 1744981) (lf 116559775957036) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242064) (lf 14966734898) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 3195253) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 9297978751853001097240) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 12482773050) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986667575) (lf 1044942872669577284) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 107213927219244) (lf 3691192343) (lf 3691192343)) (node (lf 68723570745373) (lf 6863008536317934354460) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 138555109113976) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910172) (lf 108860778528776) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 107764085456946) (lf 4630585349)) (node (lf 1564833) (lf 9297861653864642740240) (lf 1564833) (lf 1564833)) (node (lf 43435743043599) (lf 116559507521576) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 9932890132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3260753) (lf 9003002007648207601732) (lf 11476770955)) (node (lf 15637749897) (lf 6715317487938654404632) (lf 15637749897) (lf 15637749897)) (node (lf 121510330785989) (lf 819750793988456494) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679251) (lf 13960208464) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 3441023) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16443138197) (lf 113259898847256) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605909) (lf 1080966172667281466) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131113) (lf 1062958370959122502) (lf 8121131113) (lf 8121131113))) (node (node (lf 1253401) (lf 107214598307894) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 10469507100) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1080980466318442580) (lf 16443613413) (lf 16443613413)) (node (lf 2105583) (lf 9002956938666584981512) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 108864805060676) (lf 1543577607)) (node (lf 6509830173) (lf 94567664025616) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192783) (lf 6715398563727063498796) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 1044940126843371540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 3277149) (lf 95117487743115) (lf 95117487743115)) (node (lf 129205167022219) (lf 7822176175558769311768) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 9298239972726016966702) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 16375513183) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 12013756563) (lf 12013756563)) (node (lf 4362526761) (lf 963853889584152600) (lf 4362526761) (lf 4362526761)) (node (lf 121510666338460) (lf 116554675683392) (lf 121510666338460) (lf 121510666338460)) (node (lf 8255135803) (lf 1044949469739343952) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 117660831105088) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 7822347314543632957468) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1004379691844468744) (lf 15638257831) (lf 15638257831)) (node (lf 8658067569) (lf 936825693676208140) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 120959835799626) (lf 13745036271621)) (node (lf 15369347241) (lf 9664200720) (lf 15369347241) (lf 15369347241)) (node (lf 63228026216531) (lf 7600896322462261133356) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194343) (lf 1062972118746890278) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3260777) (lf 5301739535) (lf 5301739535)) (node (lf 15906218125) (lf 9297933715856727310360) (lf 15906218125) (lf 15906218125)) (node (lf 1761433) (lf 116560447045686) (lf 1761433) (lf 1761433)) (node (lf 16443662549) (lf 122608834625596) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876947) (lf 11274616867) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 7822176177757792567324) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 117661971955796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 6124949611188743929864) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477269) (lf 113262784675918) (lf 33537319477269) (lf 33537319477269)) (node (lf 14027382921) (lf 774711501327269928) (lf 14027382921) (lf 14027382921)) (node (lf 136905372803303) (lf 945830694914506760) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 936830091722719252) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 97867943788586) (lf 1204357)) (node (lf 990879889489084556) (lf 7822104113566684741648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 7822257249148155150376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1004411577950584844) (lf 7449960523) (lf 7449960523))) (node (node (lf 11342651529) (lf 3195211) (lf 945870276460675132) (lf 11342651529)) (node (lf 1035927981531660455) (lf 954842292282884112) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327135158341) (lf 136350985551916) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 1826876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389081661512728584) (lf 3252619) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289920815357025861650) (lf 8043618169236979400728) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410684874907) (lf 1080966172667019322) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 909835982755938374) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659591) (lf 878304193596047406) (lf 5838659591) (lf 5838659591)) (node (lf 516151) (lf 819740900531290140) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 8855392031758801862734) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 120955406614536) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 127555295051826) (lf 9463472261)) (node (lf 1564827) (lf 756683906530738192) (lf 1564827) (lf 1564827)) (node (lf 131405666967755) (lf 138549740404776) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 882786897200971796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3293523) (lf 8117513257211776352326) (lf 11476885643)) (node (lf 25841543503883) (lf 7822122132363240767512) (lf 25841543503883) (lf 25841543503883)) (node (lf 134704470319253) (lf 9150422825756193669166) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255332403) (lf 14093639762) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 878296495001272336) (lf 3422724115) (lf 3422724115)) (node (lf 3691405351) (lf 10201333784) (lf 3691405351) (lf 3691405351)) (node (lf 53332555767837) (lf 13825065024) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130805) (lf 1004417079669555274) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330320810210796666888) (lf 12482723875) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728707) (lf 85768349941788) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 1117010363385905238) (lf 2007269) (lf 2007269)) (node (lf 2056431) (lf 8560036924712169029644) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 120959433146436) (lf 4765048839)) (node (lf 4362346513) (lf 8855211853688846254096) (lf 4362346513) (lf 4362346513)) (node (lf 1513271053890756686) (lf 9150368781461153497132) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135039063399415980) (lf 1099000914557960212) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944578930204810) (lf 9297915701458217795608) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12618104422856248672278) (lf 837769592691966006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 1004410480989077554) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 10469269532) (lf 1220629) (lf 1220629)) (node (lf 8120623145) (lf 9298140881439586730008) (lf 8120623145) (lf 8120623145)) (node (lf 138553297895580) (lf 119853210615872) (lf 138553297895580) (lf 138553297895580)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 13826023502) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 8855392004271011168284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 860280996443275272) (lf 16577781927) (lf 16577781927)) (node (lf 8658034785) (lf 9002956940865608237068) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740061028098481635332) (lf 3506497) (lf 120960238452816) (lf 9740061028098481635332)) (node (lf 1876141) (lf 1080943082922835984) (lf 1876141) (lf 1876141)) (node (lf 102158438020456222074355730) (lf 9150422824656682041388) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 105014769451050) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 95667712540696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711852185) (lf 136351656640566) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 129757338239036) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657349) (lf 954870334661230632) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126004372998078618) (lf 94568469331996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 136353669906516) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 81372987424776) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 116561319559252) (lf 51131384569877) (lf 51131384569877)) (node (lf 1712325) (lf 783718698434543656) (lf 1712325) (lf 1712325)) (node (lf 136904835915945) (lf 1044940126038065160) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 8117504222524730900500) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 111062083518506) (lf 1597575)) (node (lf 270351) (lf 6715317483540607893520) (lf 270351) (lf 270351)) (node (lf 1053962173398212802) (lf 11274813480) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 990868890211549196) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3342667) (lf 7453376426261984362564) (lf 2885787659)) (node (lf 1384489) (lf 8855419019271705673744) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 9150512896649229615148) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014928) (lf 14966882372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88520417976457) (lf 3539321) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824083) (lf 10201071640) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 116560715481146) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 945864786217418822) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 1080971124630487086) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 837755296893321244) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1080977167783559246) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 7748434226463977652232) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 13288128572) (lf 10000375941)) (node (lf 1826967) (lf 756683908678221840) (lf 1826967) (lf 1826967)) (node (lf 131405532717199) (lf 954855486422417448) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590572) (lf 909808494965243924) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 3424599) (lf 9003002010946742485066) (lf 1155085)) (node (lf 102816082665643) (lf 9297861658262689251352) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416773) (lf 1116988373153087534) (lf 16443416773) (lf 16443416773)) (node (lf 16443662547) (lf 14967079004) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 954870333050617872) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 7822347312344609701912) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406669852) (lf 786496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114409) (lf 1044946171204460618) (lf 16712114409) (lf 16712114409))) (node (node (lf 88520954912905) (lf 963877535123947578) (lf 88520954912905) (lf 88520954912905)) (node (lf 1459221259480481796) (lf 113260167282716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986815079) (lf 1117024657037197408) (lf 7986815079) (lf 7986815079)) (node (lf 2023647) (lf 107761535320076) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 111063962566726) (lf 13355786375)) (node (lf 10805813393) (lf 6863008529720864587792) (lf 10805813393) (lf 10805813393)) (node (lf 14027448465) (lf 100067101294636) (lf 14027448465) (lf 14027448465)) (node (lf 7584211051) (lf 1004400584578973734) (lf 7584211051) (lf 7584211051))) (node (node (lf 774698310208405636) (lf 3539297) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477723179) (lf 774702703086764056) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134423) (lf 12214337590) (lf 14430134423) (lf 14430134423)) (node (lf 13724936103172250681428) (lf 1004417078058942514) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190509573) (lf 981891931620196380) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120705049) (lf 9150666008041444212760) (lf 8120705049) (lf 8120705049)) (node (lf 778327) (lf 1117024657037197376) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 1099000918718709842) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 1597536) (lf 14698111123) (lf 14698111123)) (node (lf 15503909063) (lf 1134992876326617116) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 122604673794056) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657838145) (lf 9932603412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9731907719) (lf 3195205) (lf 120960372670546) (lf 9731907719)) (node (lf 88859811084653856798556166) (lf 116557896908816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 954857684640202796) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 945860936517435434) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 6863008534118911098904) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 954863183003811894) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549845) (lf 909834883244310596) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312389) (lf 1116999921246863400) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 8855211860285916020764) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 14630518874) (lf 942187) (lf 942187)) (node (lf 139105067180253) (lf 6272640657369000624136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 119859854442586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908945) (lf 9297942731852075089960) (lf 1908945) (lf 1908945)) (node (lf 132506789388457) (lf 666609717040283660) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211529) (lf 93469628776486) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 108862791794726) (lf 90119)) (node (lf 88521223348365) (lf 1135039060579942512) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 7822239234749645635624) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 9396019212) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731907717) (lf 3162439) (lf 129757136912476) (lf 9731907717)) (node (lf 100616656707719) (lf 7822347307946563190800) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 1116987273641459756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184976) (lf 1062972119015325738) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 819738701508034584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 1116992771199860790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 990899676537126980) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 954870334929666092) (lf 1237015) (lf 1237015)) (node (lf 35738221912093) (lf 8855220867485170778140) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 16912449632) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 97865662087176) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3522845) (lf 129753781469226) (lf 1089541)) (node (lf 1319067) (lf 8043483056850111528976) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 1116985074618204200) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 1004393986301149204) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3178833) (lf 8117513256112264724548) (lf 5033517067)) (node (lf 11342766217) (lf 6198808653873847435288) (lf 11342766217) (lf 11342766217)) (node (lf 14295916741) (lf 9150666019036560490540) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011597586640) (lf 13556768842) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089973376620322962) (lf 1080947480969347096) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555817045) (lf 9298086856935755857978) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147509) (lf 1004423676470984774) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642887) (lf 954870335600754742) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 8855274910680699322396) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 963886874932985940) (lf 15906709733) (lf 15906709733)) (node (lf 115457138689183988937637950) (lf 9002902895471056437256) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1613957) (lf 3457325) (lf 15570108476) (lf 1613957)) (node (lf 2214830105) (lf 6715389541134645952528) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125265038) (lf 1116985074618466344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 1004418175557320724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9003002015344788996178) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 756688304577249304) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206549) (lf 136351119769646) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 15838576735) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 10201096216) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 8855392002071987912728) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 1117005965339246656) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 1004418179583852624) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 524323) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 131951865233436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 120959097626716) (lf 16040927463) (lf 16040927463)) (node (lf 9445859000902036996286) (lf 127552744914956) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 129755660517446) (lf 7305658333200028598407)) (node (lf 417827) (lf 837748699823554576) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 9297978762848117375020) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 1004418176765280294) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973579) (lf 3178857) (lf 1140973579) (lf 1140973579)) (node (lf 11611234445) (lf 774702705234247704) (lf 11611234445) (lf 11611234445)) (node (lf 9076798001593970114710) (lf 1116992771199598646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114419) (lf 1099000916571226162) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 878301994170105896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 6862945485923151052828) (lf 33539064487979) (lf 33539064487979)) (node (lf 70925010313249) (lf 13825212494) (lf 70925010313249) (lf 70925010313249)) (node (lf 68727732019261) (lf 1062977062656868447) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 954876383787122766) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 6862963506918730334248) (lf 1630405) (lf 1630405)) (node (lf 13282196222757368004648) (lf 909801897895477256) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162371) (lf 127553281785876) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 129753513033766) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 6715299469142098378768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175256455500754599946) (lf 9297978760649094119464) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 882782499154460684) (lf 1925227) (lf 1925227))) (node (node (lf 92919001391241) (lf 3293511) (lf 134156257230956) (lf 92919001391241)) (node (lf 127005875364007) (lf 9150512881256066826256) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995625029) (lf 117659287601196) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323209296) (lf 516156) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035172900632860393480) (lf 3228021) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 837753097870065688) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 927843783054721082) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 1062957271447494724) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1116999921515298860) (lf 5838675991) (lf 5838675991)) (node (lf 11658630518499585654812) (lf 819740898383806492) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1892547) (lf 7896161339924160348238) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 111059801817096) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 114361155321906) (lf 1409392645)) (node (lf 1826977) (lf 6346436645261274316816) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 11275075624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 14966489108) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3162451) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 127554691580040) (lf 6862891440528599253016) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206611) (lf 8855256906177794457646) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679219) (lf 13959422032) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 2007189) (lf 116558433779736) (lf 2007189) (lf 2007189)) (node (lf 51133398294557) (lf 1135009369001033786) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034793) (lf 1062972120894373958) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677910025) (lf 1080971125167358006) (lf 1677910025) (lf 1677910025)) (node (lf 1614019) (lf 927827290380304412) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1117009263874277460) (lf 15906676933) (lf 15906676933)) (node (lf 2105567) (lf 9003056017858387312648) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 111063828348996) (lf 2617319431)) (node (lf 2214797329) (lf 7600833256674315042832) (lf 2214797329) (lf 2214797329)) (node (lf 53331750412305) (lf 6862972516317008347180) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1044916484390510612) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049483) (lf 3318163) (lf 95118293049483) (lf 95118293049483)) (node (lf 837765199746654346) (lf 756688306724732952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 65426781003847) (lf 9298276001523035996206) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 16376389748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 4362526745) (lf 981868288093667352) (lf 4362526745) (lf 4362526745)) (node (lf 1135028616763703452) (lf 1117009263874179136) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599027) (lf 1062963868517261392) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 13087014976) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504854511682) (lf 7896134290838605381660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 666607518017028104) (lf 16040911047) (lf 16040911047)) (node (lf 8658067553) (lf 8560226075896518934540) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 127556905664586) (lf 22541666230281)) (node (lf 1384581) (lf 927820693310537744) (lf 1384581) (lf 1384581)) (node (lf 102158438020456222141603906) (lf 7822257251347178405932) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 1099000915765919782) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239499) (lf 3309929) (lf 3154239499) (lf 3154239499)) (node (lf 129753983303820) (lf 6715398552731947221016) (lf 129753983303820) (lf 129753983303820)) (node (lf 16711868569) (lf 119858981978166) (lf 16711868569) (lf 16711868569)) (node (lf 139104933028069) (lf 122609103093820) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 11274838056) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 756690505747988508) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095471648) (lf 119860995244116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329235005) (lf 76974940848136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129505521677) (lf 1080977167783411747) (lf 51129505521677) (lf 51129505521677)) (node (lf 1908935) (lf 9150359772062875484200) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 1004418174752014344) (lf 16175145191) (lf 16175145191)) (node (lf 3227907) (lf 7748515297854340235284) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 11408998442) (lf 1597573)) (node (lf 990878240020267148) (lf 684626314640162832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314800843) (lf 837761896110571560) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 909804096918732812) (lf 8255266891) (lf 8255266891))) (node (node (lf 6198790635083801870468) (lf 3244363) (lf 990906273405468732) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 8855391997673941401616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734814781461) (lf 138550008840236) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 13153894463) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035389081661512712200) (lf 3375481) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12550856883) (lf 8855274908481676066840) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855771) (lf 1116994970222854202) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 13087653934) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 8855256896282189807644) (lf 516143) (lf 516143)) (node (lf 1089999768121016514) (lf 9150539936938691559502) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056879) (lf 127552476479496) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 129754318340146) (lf 10000343173)) (node (lf 1826971) (lf 92368640737296) (lf 1826971) (lf 1826971)) (node (lf 114912858300559) (lf 927833888658145320) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 1004410478975811604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3424597) (lf 9003002008747719229510) (lf 13624369291)) (node (lf 58827026571307) (lf 702645111196188696) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832804037) (lf 11677466670) (lf 14832804037) (lf 14832804037)) (node (lf 7718199347) (lf 14966997074) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 878301992559493136) (lf 5570207763) (lf 5570207763)) (node (lf 3691307031) (lf 131951596797976) (lf 3691307031) (lf 3691307031)) (node (lf 68725987057693) (lf 14227767360) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130793) (lf 945866978798223434) (lf 16712130793) (lf 16712130793))) (node (node (lf 84122774184073) (lf 12482797626) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 1080949679992602652) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 1080983764853325914) (lf 1876165) (lf 1876165)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 127556503011396) (lf 9597689991)) (node (lf 6509830161) (lf 9150359758868735950864) (lf 6509830161) (lf 6509830161)) (node (lf 1513262256791076880) (lf 9297942734051098345516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135037413930598572) (lf 1004396186532397094) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 3473761) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064422538) (lf 6420241640352802766872) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248573974) (lf 8855274924974350483510) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306045013) (lf 1004411580500721714) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46730922074131) (lf 10469531676) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120623129) (lf 1080947480969609240) (lf 8120623129) (lf 8120623129)) (node (lf 1826911) (lf 131948912312384) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 1044950569250971730) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 14228676692) (lf 12550643867) (lf 12550643867)) (node (lf 14430101703) (lf 9150539909450900865052) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 12818907144) (lf 15503777959) (lf 15503777959)) (node (lf 8658034753) (lf 91269397528596) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740061028098951421958) (lf 3522881) (lf 127557308317776) (lf 9740061028098951421958)) (node (lf 125355869667460) (lf 1116971880478670864) (lf 125355869667460) (lf 125355869667460)) (node (lf 120410953392339) (lf 9297996777246626889772) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 122606955495466) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852390) (lf 8855220865286147522584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2039961) (lf 138550679928886) (lf 2039961) (lf 2039961)) (node (lf 16712114389) (lf 134155384815676) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537345173) (lf 963877533915988008) (lf 10537345173) (lf 10537345173)) (node (lf 1126004372998013082) (lf 7600833263271384809500) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 138552693194836) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 7231790284410349322248) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 1080980471888609364) (lf 51131384569869) (lf 51131384569869)) (node (lf 14027366537) (lf 95668786282536) (lf 14027366537) (lf 14027366537)) (node (lf 15638257833) (lf 1044909887320743944) (lf 15638257833) (lf 15638257833)) (node (lf 3326211) (lf 8117513229723985657876) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 114360618450986) (lf 1204363)) (node (lf 221207) (lf 6862891436130552741904) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 927833887450071080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 1004423672578670604) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3359055) (lf 9002902928456405270596) (lf 5033271307)) (node (lf 2751782921) (lf 1116971880478933008) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045589) (lf 954857685445673004) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 13289119814) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308986035) (lf 927825091357048856) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 12483035194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 945864779774967878) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 878304194132918326) (lf 14429659287) (lf 14429659287)) (node (lf 4362575905) (lf 102265050841116) (lf 4362575905) (lf 4362575905)) (node (lf 7047258181) (lf 1117005965339394126) (lf 7047258181) (lf 7047258181)) (node (lf 1007711) (lf 8117369107938839773192) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1155205) (lf 3244331) (lf 13556596796) (lf 1155205)) (node (lf 1564815) (lf 8855193839290336739344) (lf 1564815) (lf 1564815)) (node (lf 131405532684431) (lf 8855392010868080934952) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 1004413777510744084) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559947) (lf 3473751) (lf 8117513262709334491216) (lf 15944059559947)) (node (lf 96218878664843) (lf 6346436649659320827928) (lf 96218878664843) (lf 96218878664843)) (node (lf 14295802005) (lf 1135002771931004974) (lf 14295802005) (lf 14295802005)) (node (lf 16443662515) (lf 15570821224) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 878294296514854936) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418967) (lf 927825092565123096) (lf 135801968418967) (lf 135801968418967)) (node (lf 105181121531399715726983196) (lf 16107044928) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018089) (lf 1062960569982378058) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805780629) (lf 107214866743354) (lf 10805780629) (lf 10805780629)) (node (lf 11953940565910645915652) (lf 116558702215196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 1135039055815114848) (lf 7047274567) (lf 7047274567)) (node (lf 2023615) (lf 108861046964236) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3326265) (lf 114362497499206) (lf 11208351879)) (node (lf 10805780625) (lf 819734301314039824) (lf 10805780625) (lf 10805780625)) (node (lf 132505178595473) (lf 7600878308063751618604) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211047) (lf 1004410480183771174) (lf 7584211047) (lf 7584211047))) (node (node (lf 774704907479523466) (lf 3162467) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926403964941) (lf 94568200896536) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 927841584031465526) (lf 16577650887) (lf 16577650887)) (node (lf 13724918087124272316500) (lf 1004418177570586674) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182728842672787832836) (lf 107212853477404) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120508441) (lf 9298239960631389061144) (lf 8120508441) (lf 8120508441)) (node (lf 778319) (lf 1135039055815114816) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 1044956066809110620) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 16107724912) (lf 12550627467) (lf 12550627467)) (node (lf 14430036103) (lf 9150666010240467468316) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 882780300131205128) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050873) (lf 107762072190996) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 92919001325703) (lf 3227973) (lf 127557442535506) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 9664462864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953375891) (lf 963864884029161516) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 1004418177033715754) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3375473) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 819738699360550936) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 9150539923744552026166) (lf 67626206978123) (lf 67626206978123)) (node (lf 16443547861) (lf 936856481008582724) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670533) (lf 1135014319756378152) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723839311931) (lf 9150359765465805717532) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 136354072559706) (lf 876579) (lf 876579)) (node (lf 141304224719085) (lf 91268592222216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736230924) (lf 1080983770423492698) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1712265) (lf 6863008542915004121128) (lf 1712265) (lf 1712265)) (node (lf 16712016101) (lf 1004384090159480844) (lf 16712016101) (lf 16712016101)) (node (lf 3227913) (lf 8560054953404329705510) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p34366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249c46888bb0ada086c26a48278faa14d4563824d11ba07ec43c8826a3db09648f6520b83a21d342338504a4130244903c25f038945a63aa837283f345a40fc45718ab215c2902c66d0cd6165a901c39b033a0d0a900c24d0a6a15643ea856d0e622bfe46a891992362462563c559049a14d42b6496b92d62bfc563835115852bfe1ae8357180125ae1af835506b62bfa49fd201127e0d744b5520186be0d6c4a151ff8b9a183241fc5b7107d47f6428887aa15b3fec8568497218d30361d3803302ca43ac1df44878d92121a585cc0d16152dfe63a8bb917520dec5bf51fb83aa033c10751f98fc2192c3c451f79caa3d7424b8f12a3eb416c7f584972105121e0a88486a3e72f2429a8d84a3e32ca458c837b15d547be1be8b1892fb25f44e98359129947b62ac87dd0ada455c87451cd876618ac2cb4c75a39a321c1be8c74a3d700fc1768276a3d3163c00e829886eb0e641ba51e7844e08c40e24ce78072016c04b4c0d99ce0d641a78c0c99cf309c1a98ce6a3cb08bc11e81c4a3c7011c1e34b0b96162b4c1a68b28a3c3473c12d82310425477e0a38488a3bb005c00e8096a3b7006c04b51d98ac613e28ebc1df06ed475602d8298a3a715842b18482a3a317542e887c68627099c18951cf84b607128e6c381070e345a694cbd71a520df46a751cb876a051c24351c98eaa0dd28e3cd4117920df469142198fc208628e2c3b5090d470e2d882770c8a165a8e0c5bf00a2179c03a91bf91de200e4678802a37b2524852c3591395427e84f90a30852429247fc5cd0529212647f8848a37703ac17d437787320dda8dcc3990eaa0dda8dbc1d7042946d631580b905a946ce12e80d502510c261ce8308a3633edc7dd82dd1f9146be2cf85e6a35b0c148d5c6790cea165a1ddc3a7077546a6132809d0575469e2cf83bea34b0d1c14d51a38f9a1dd2883c3ab0c32441c8cf51a180620f028cfc265014e0aea1e0c5a30781220e46788829037233c40d519d86be1b7a875c885103b21ac40e483f808e09da41bc58b0b1a1d82407c5d721d51c2e2d385cd22d9064622982570fb21564331839701d60d9446888d71256241441488491252203c481919b05f6044c08a868d0d1e0ac42e0804f013a00a4309859b0576210441f88cf122a1fcc4718837001e160413f81910e1608943d381c70e860dda8cdc663072e03ac17c4901924a249c48043a38f9e0e4412c8389074546662ac87d908a615ba3c8c0d5019e1e4402f8024a32f0e9c2d183bca32b043453f51938b421db431e519190a220528c7d16d0fbe1f1a8c6c3b10aca158c1f24851923e2142096cc910c66361a093c12d0456049a8c5c0f9024946260a8848aa30f00b41de8071230b1ff443e51838b5609da8c0c02d077901861d8806102060f92191c02521ea0c8c1a3517f85ce45f601f8276a2f702bc20f517983b2075420f51778ac6196401281d3048529ee229844d14f545d64369173925621228b8c5590ade07e48b7c8d31047249c411516d8ea21d3c2cb40e381ee04aa06fc0df0026038a8b5c0af084145a61108112a2cf1d4c2a3878ca2cb198c34744458aca040c2225163815e108a8b0c75708f2147a8afc5470f1d45762d3915b8c3e194a8acc0f7024d455e43a88d991b623628aac03d222e00928a9c3990eba086633587c6842f085c1138218a27f160489f863ca2a30d641a98cdca29f171402a83d48ffb24843fe514d8ce21a8a8a5c1e70aa5452627d87630aa5451e3f08786a28b1dac31e51438fd221ea8a0c581227f23cc48f88dea27b184431c513b8c260b7c31c5139877a44de31e913590fe23de48a88f6a2671db437047f18fe2244437051318e3e06a41a348939126247c43d512f83e60322896c5a5006612841e0512b8d2e1a4c3e35129893204dc0b34819849a08942b688291256234239cc8fd10311cce39987390f8d449e115822906121eec1a451258c42165c01082d4a24719c418451218ea6147a3fac7370e7e1f1a353c3b30fe918fe03182988c7718fc2ba863a8d431a843d686a6a23f184431e47f58c5602e421047ed8b3a1ff440187ed0fea243447786df0af6179a88ecfeb06563f6a88dc75d06e544662cb867d0d761f1a88bc1430282090a88ac851123e242a222c67b0889444e1ce8306a1a3159433d84488f23080410380cf04860504868478f8f1e1ea43c850d181b60094100820721a144460ce81c49077159422247f98ff220ea881c839111f233c447483da20620f247fc92b11fd221e48f88928fd31fa4443510f910e247c47344c9875e1322886c91f1079442e4448894833f067c121485f8ff2217a459c7f1116544262f388e98fda23a2444c7ed1111441e208889b108144164499103923e23ca264c5b309920f1a181c39d0605226e3fa889a906b247c41a510190a643fe48a883ea1fb17042f350fb822e43e646b90f7920a203a32cc1a3034e009232ac6590b0a195287ac1a503420092879c19b03320092878c75303b2147a877c0eb022943b635185a70d4943ae0328298a1d30e441d150e7845208c410a50e583aa076421150e38b3a1cb436c50e18f621ebc10182090485437e00e858f0535437611582330429436e4ed846713b143663d887a903ae0dd286bd0490d0a411a86ac7b10f5e434e02f90d180c6090a867c041078d433617082dd1f6d) (ReplayFast.packedGroup 6 0x4b4e43587a6a4bb1f6492e9198a5a323a447a52cf86060c2433a82d4a59b43e42b852cba2e62032964c08f04be4acc963c23903894b16160862ca58743d41a452c18ebe148a95fc671257b182435252bb81260daa95cc6490b2d4ade06980cd00494ad6386819709ad4ace047825f02454ac62299276a55f06741a352758cc249d2956c0eb25054aae01e80daa50743a49418112a54f1d6495352a981ea04aa953c1db064a0de2952c0f725470af488952a18c122c2a94fc093024d4a76225929b8c121a821b5c0f9025507460e8874d06d54a660ce8348a52f0244920529580b60a5a1f9c0f9088e1a941f9812aa52749742b752918b9a0a5a947d28321d14a360ec8520a51708cc09245078e8a141a937d26f0d191a460f1875f0a4107ee0ad81fa8d171a443cb868aa513092c9425287a4fa21d446c8570a50b1f6c8745283902221d2940c0f7222549fe87482e5108e21ca93ec7dd21d149ee8b781fca4f3236442752778fba43a48ab856ea4eb03b42175273815e0382938c7530a41242643b8908a4df49ac2b8526d8cc21a3a935c8d9120d49a63389112a4cf19ec88952658cd20bea8a2c115228a1a3a931c8b3110149863a28504a4bf22f426a525d8eee490e47e88d2a417466487c8114a377220c41851ad8fee23428d3c3e50809461e02b8059048546062d3860ca1f7114c87d9198844b08943d3517182261a348a2c813121144e63378446a24f006404b51078b4a48f2877c0ed02292c2e33786a492fb12547ef486790ce1f3c29b88d924b525ae23086a0927f240c346492f8ce20c120c8c39903211e4601e879086470e6c19148198ab22062496c3a72271086e383821a92570e748d64929849a45c2493c3a7230d15b63ea856c924b16848a249218732490a48fc55b2415246e01691a684331d4410c4915814e441a488c93f12f924161cb91ba91b725ac58543c1874e0f02467c3a72301228e11691268623099c18842f9872e0be215dc26505750ae613282b8882b0eac20a487984aa43ba2b7c5590add0f3e1d483ce87ab0ea41ea427f84c609fa13ec26304f90bee1cb82fa85eb0e5c17a44118756104219cc39506710bde1cb82f6862b099c18a43bd874e0ef21dcc3a707710f461d483d087a70ea41e9446f875a11ba23ac3ad08e911c61d684708a07156c28145078ab6141a217c55f085d20b643c882c90ef21e443b485990f22162410c8791041204e43c8812844b236c112482591b62092435c8db1145204646d8810801f21ac007480b90d6202a402c86b10091fce46787f2916b233c45a4903920a240a450c90511412136482884c908f241442348b7923622da45ec91b117923f64938924918f249c4634863924e218a422c9271089238649588e08fef24ac3fb48c59256231245cc92b1171227e495889e90c324ac43048e591fa2442466c8fd1199217647e885c9197245446548ab922a22aa44bc915112d202648a880891532484454485b9242216a419c91f10651f9e48f87e6915f247c45747a7925e1e9a471c92d0f4d238649487a68b03238c2c048df91c21602419c8df0b0120c64728580844b20c4112482f905e0892416c833044920a641682248fef20a4112400f8fee003a3f9c7f3001d1fbe3f7800e8fd71fac00747e78fce003a262c045098a0f1a1b4c39306d10dae1c9836a8a0b156c28244d38aba134a26ac55d09a9135e2ae84d68863157c218440f8756103a209c3ab082510361d5840c88e70eb4239525b8ab215b22b4c5590ad115ae2ac856aa4630ebc918522384b2488a909c2a9242545a61cc9168a24315848904ce7854e339a867c3af219d478e1d791e2a3930e648e451df876a477a8ccc2572331467e30c919ea2f30ecc8bc517b876645ea8c4c6c92311458e1d99162a25b0e9c896516b876645aa8a7c3a9229d45862b09160a2470e74891511b8732446a878c54721e10c161ce830486170e7418544498aca112292cc3b3219d146e2b0851a878f0ebc1e344258766109220fc3b3083d10761d9841c8887159422144418aca1102223c565088d0d161cd834486930e6c1a4434b87360d2a241c3b509050de61cc837886e70e641b9437187320dc2245c3b5091512161da848489cf158c273434387360d0a1a3c39b068d0f961d883e488430ecc21044238766108a244c3b50911148e2b085228a3f158428f451d8ac21472290c5610a4143961d990e4a45b0ec491651eb8b6247aa8e9c3b523a544c61cd91308993011426452578256017c14b525591aa207e48d881e860f0a4c14c85d1060d494e2868242905720ac11252518a6647b2927c033077d49360b3924ba1d60efa924c1371819230646d88c090af246c42b524780be090a922c6710d3d490e15e8370a483097c095523f83ae083a91ec6df24770efc91cc883122548de09a8c0ca46b206c48952338baa17343a052318b5e0f1a917c6410c8e165a916c0650bae0f92915c7550e9e0c9a914c0ff01f600921dfc3a7077d489e00b858904ed48962c7801d052d488e2ac87dd0ad948867f2904503e23f12908c7dd0a6a056c563916f2421487e1be9218a43b1d4c2a3878a890f0ed4243521b870e486629a91eca42f0e7407b9122a42b160c13b52138b9a460c0088298a423092c1be920f839a07ea906c499214d086e3ea855d2416119c46288c71256)) (q (ReplayFast.packedGroup 6 0x3bcc72681c506ce06c409a8b0f15fa0c541a6885510064fd2a02c59f1d31500e1539394917f162c32748a1914222faa00c13f0fcd4ffe2d687010b22193a9c8d391109224129fec34d19fd4fee30f916aa7f316b43c28700a7ef14242415237894248da9fac05100e94fce02893f1836201d29f7c09d018d4fb63f493eb90f60ef29f4c88307794f9e2a5850909cd4f8e0d6872309f14f7631580b905ad33be2db8ceea67f4cfc2f34f498c2620ca7a1c61908213c8e59c8f1da7ce33d2677ce5927c21f0c11f839b073a0fd42238cef27ba4f8c1e3801100260a6c2c5842099df478c1fa8e5927c20e6c25384b709e64f8c2788ea51e863c8c78e84fd19dd3d0e1cd8f4319df2ccc6bf835719dd3d0e72c93e1047e1f0c2238f4908523d0a7a4c39b1a6a33ac1a88d6a9e873d2427e8f42a7cf0d3c1ab8d40a7cb22cc4464a0f941e0d4450853e38f7208d425384b70a3d4f861cd839d27bf175c032829aa7bb0e6c1ce841d083e4f6e2c5801905354f6600c80daa7af16fc1e753d58a12458a9e9c0a70c32104a9e8c09f01914f3e2d9803aa79316cc9e453cd896e48c29e5c6bd0e014f2626190cea78f0e641cd93c582a21b2419353c38c3e193a880c003000a0aec8808314a78335741ab8ce4a77f0e641ce8b0f15e60acc56e53bd87320e749d253bb836247029dcc39b276f321c1a78c64a76b0e641ce92daa7670d441a793b0a33b1abc09a93b306262154428881b121646740b253b386a60d549d8c165246a1b7a9d7c36719b6306c1a68d18a75b027406453ab8b4624b29d4c36706294e9e2d7803aa74b02b416753a38b7e4e8602883d4a73f16fc8d7539d89b2472a9cdc5b3097a00ee01d83c6a7331abc36f53978d7a477a9cac39b073a4e4e02d8292a723198c346538f88be44e29c6c3930e8e2382941c7db04aa4a0a240c48109cd4e2e3f186070d3d1b0e36386c2a7131d1c3bb5345804a48a49a2538781e24bca9c2c7ab0f761a7a9c1c04f005a01d48c283baa703078c3af851ea4871f3c921537f81e603d40124085810a01ec0124369839a1d1c1b4537d8f5a4354184530984ae113c984537b8a6e07f29bcc18f0e0e13529bbc44d15c14dd60a58024a6e743d40128319068d45560569154a6e302b4070527ba4f6496a096c12d1b054dbe8da8523016a077416a8593004949b62f0926ca6db06a4273414f83a6083a0a5c14f0296090a989cb3b0a6e2aca8dbc215236e075416a530f8022006407052d98732075c12152bb820219bc987517583ae0dda876c7a90eb21d7487685969b2f365c2278a9896a72d842948b529b471f6431987450a521dda155d1751b0a0aac6cfc44d1ad50aae1558d88951f2a3c6de8aa3089e368a547ca8f08a611446cf4a8f953e1134547529d8cf6040c2234ca7a53a329a0e8c37b05660742950c0ad10e54a76651845314ad49f699983bca2eb0aac225936704ba4aea439c62105a5211e331837b05660b8c421884722e621cc17c821d25090aae22587e125424c4c12e87e108960aac96c929d0c824db49808d231b0a35ac6638d41192a096433480f105660dec93e917505f14db616980b1015a04a29b5c25924f91e5e159837b05c6210c423917310e60be43cb90e8a6271f842258d851506113c9508d6aa5b3112c989844b25b24d9e9b38a82a6d3075c8e453679b0a114c6c452fb8492114c3ec853525f54d9696f9363a1f2044a8b8c7d904ae45c29b0c0ff051a0c22417c82f02254d7e12b92cd022946b62ac818f235a15c29aec04f04fd4d2e33d934aa6b7118c93381030cf646d49acc3e908914d5e96e8190a6ab06841a153539142235a49fc533127d490e92d92430ee94d4624584caa5271f3c949534fa4520c229a6c3b5076614729a5c1030611229641688a4a693148499ec2331075218e3d587ad2679212e431884aa4bb09e4482493f8c66114c3e7919924ba235c3ce893ea68f167c1de5345857e444a9a1c39310c21fdc1b48187061a0d1a9a0c2330a414cfe47488dea6770a0418283030f764cea99ec28106124cee11c8348a673073c1b45337857a499e0819266a66b031c405888490830aec02787f310814cce2f3933191d221f2997c2790bb60aba995c21721ba08549958124a65b1ee43c6532b806e01f49825329808248c2993c037230e0092992c3d708814c8e8c38096a643490c92d531f846604aa98ec64b0d454c6e1ed8442a633208c0fe527784b249da98bc0f302514c560f18374a627192c94d53118b0a0b4a987c3db088d4c3612d8214a617231c4694825a1d207f44128874a61303b408951718cc203b48b8514d8fc2192c8a65307917223442b8517781a245da982c1d303aa0092981c279055d20be87b882ea603075c8dc52ef8cc603ac46888d722e643dc481919b25de044a97fc7ab0f661e3297ec80b11f54bee96e9198a5f3182434f52f78566405a97ac7170f8d4bce334842e8d871b0c3e352f18cd20be2977c2df0d194bb601880c8a5d70ffc15752e98eba0dda973c0eb0cc645c2951c2bd254608cc8dc52e587161f4487452e38c124912970c0eb02254b7e29b87cf0add4b7646b890321ee23448b980eb0cc6459448282a302294b6e31082d0855719c407b86a5055604aa96cc0d5253d067e2b1819ea5af1f44874877711fa21ba96ac17502d60092155c2ab2245) (ReplayFast.packedGroup 6 0x2a2a544ca271d7a3b646cb83f51dde12447a880bd048208bc1f383fb1e6204946fd8429021a2a22777ca271d7a3b646cb84bf2901365e7618f411dde1cb46cb4eef8f5e1ef43a04d979e8251fc79c8491017a09042b1822f0aca12fc1fa84f91b5e3cd40e081251b2d3b6675e8a271d86524474e83a70b3e00c477794991e723d0424786ad077e21ec78b883304ce0ca476c4f178ac615942e085bf1cc648b478b54999d86167ca488eb70062123c9ed8893077d3bbe77794911d6d2296452842e9ddf289ca4c8f411d7a3a74761857d0062167c24783bf1102239439686d90ede3bbaa4ccebd144e3a740188ec30b3e123c1df887b115e5264a518ee786523b9a9afc44f01da4d7aa51cebd1d3a123c2be80311d86167c91e872d1d853bee2b185650b8216fc72f922d1df552862b185651cde48b4798549f820e19fc231549b808a48c2793c5630aca17042df8e69245a3c9a513d49b065e289a9f5c88727d552762b0852f29393c2e01880c910163c2aa22c6210ca12f46935868c944f518405e8241045e08dc2b08e4b1c7e084472384fd288a2f442478e37279e37441fa8e43024a043451354459c7e392ca308e4709fa1edca228561293b14d46be549b898238baa4cc4fd2821525e2b0856522f5517e9e4822f046e1584264945ea46b01542e283d2a2531ab491a91289513158c2b085651512119c54544d18ac244a437081e709a1525635785a5026a1b7c1ab8312a92712ec8ec54918956518aa47c05d231952363db87af0ac21e242a5548b8c2213f420647f18fe22202779c5831de552262d28c0ca8cb1584a325487821a10a454544c78f0a1584263854aa90b16bc2625483845e08dc2b0945ea9031edca22547f8966518a492c2df124951f62b185610aca107c20e801f0b22122aa3dc5610a9551e62b0856528ef02e4315842489a31d8c2a844cf89a2133c216842b044905869258160a8eb15842b2841f083a004c2c283c6968f113459b4b3d8aca2d1459e844d168d51ce2b1856128b548d691a86e096b706041094b55868e0d2418d8b538512165a591c6f309f12c562b08b5316462c541bf8b5496a715845a98b5b164a2c1c2968351168a1bdc5ac4b538a52149c5958b0d16960d4437b8b52a5e303c49785471a8d215baa37c4610d4951b63e087af0d4951ae3ec8453233251a6935868ea8cf20243f74e1b8ac615840978137026a386c70586c9091551963c2854aa8c7158c2b0945ca8c31af48e9545f841e1532a2ec1470909516e1da9188a8b315842b294578c3e1072a2ac75f03c60ddaa29c38b070a2c3aa02c5a32809514622d8446a89f4cc42f24df5829637d2945c2272515513602a827ca7b7027c9ed544b8afa11caa24c8b510a945068a09428a88b11942929444a88f1d4c28d54458a36510e27e8d6ea8831884329543f8c3e1082a1ec3f50d4150ee16994398b160a5aa1bc62b084550d604f80c6a8670eb409e809b0fcd50c62a581d90aa950be2a58555285b0764291542b8c2250a63428638a2971d8c8a554278b7e01441e95425a26607c4489881b225146a630982df2351508e3aa8788a84317049ae541f8b7e179aa0ec7b30f56506e37d8788a6db1c7c9b654198586077c1b85417803e0382a0ac50923bd504e00f80dc904b092c4125411827e1adc239540d80160c52a05c6130c794ea635b93a890d30c544288868a767168c019892c98ef0e2c63b5191a4761b82741c5851cfb16443804e75972233741be8cd29c5304d4019816523220c4a3fcc7f911092b0e0d88ac29bab15ec18942b5a8160ad4194940d278e3a647158eb31d2244cc489888322590ad61958ecb1d320ad47624c7585ce4ef215ad40d056a3812577c72d16fd0ad672686cd278e0e643d887bf23d60bb419482b51c5239f473a8033094204dc577912902ca06c46ea82ad0e823a0c3968c7495df1ce4440912c856b3a4417691eb074e1b341cc87b10f7e38ac759803309421ab409b82b5055a1d0475f872d18ea1b7c91a8166856b38ac15b8263047608b41cd839d038a375c02781b102ca4efc40a93b30fce2b6415a8aeea81f06c4606540da816169474c540b86563b2aa04c01901b9501e00a801f01b550161df91350c71500e24b8eb2a26712643569132a7c31cb436f49258c2624929edc4fd08254ee62df86850bc94ed603991bf0bc944061b39100a5a316fc2f252158bca4b4431c510ba21610427b4c6bd23893a7e1a78a469cb30d3c62642b79cb20e6c1ce8e9f056d3d961cd839d1d3f0aa447f4cefa30a0efa15bccef056e39626fac4a92389223e4478830856f3afc6fa940307360e7474c82b7052601246eb82a51d3d3ca6152802d110a21f440288e900ea0d5c8d74e9f805a0e6c1de8c1d180622141a7880500e90ade1348ebf1bea3a649f08f291eca3da414e8ee3056d32d61ab835d18b50ade01683a707321ec43df839d1d3e39c42df93f504ca06c4715832f0e823b2c3968329235e4ee47458e9111d21abc1b388df056e32d27b2c39b073a0a4c0088f649ed3500c6eb4f6587360e7490a82949e53500c794802d1bad3ca64028f0b910a0ef2779c58b0cad3b8e1cc839b073a0b449ed82ce9beb501478585a31eca37d47418e4d85d24ed26fad4051e1616947b493e11e52500c6fa802d0aee37d411d8399045a0e6c195832f1dc6))) (q (q (ReplayFast.packedGroup 6 0x2494719892d03620a945138a890f6e1ebc11b87bd0bb647643a084c7159a1bcc13483751dda2d2c57183831625131e2df94611e42170449687c104821ebc11785db092e124c77d8f27008e0fd49e492311e36385409284ff0d3a131a544c5c10ae616e42b185610aca48b48c683f11cba374c1f3801b026a06c477d8c0d092e12342428e66944f08f43de83470b7e17042dc91e507e2398404a91d4925b158c2b28de5245a374a492c5db0077055401d48e38b22161c32b48c3815a0b4a460c80511211e9e24794428ed300ec717476589761532061c405245a0aba01dc0c3007608342b0854d0976030a01dc03b1c111c9612b90fa8c6f0704a49456784ca166c7a440c38f6e1ebc061878d0186159c7648ebd0ee23a522b3ce2f0f5e3b0c3de832f0e82159c76740c3807638bc19780c28acf1cb46c640c39d861edc3d7822f046e1ef419483750e82030c70682151c4a1cb48e340c38f5e1ef43a087b70f16159c76180c31d9e126c39685611afe2a2c0c08d748acf3b0c3db87af046e1ef470f8ef105da0cbc194878b1ec60dd43a0872d1a4632541c18d8c818716c417686550cae18842b380c3265211840c080de8b0312a4a3040c3846e1edc1bb8ec30f5e1ef419783290e821e2c2c08e031c1a38940618e0a8b031f043d782ed0d4a19522b3c2370f6e0ddc76187af0f7a39e47848ee9065e0ca478987410f163b54061c76f06ce1cb4699403b80765164061453d83ee0322061c0c31c5d131e342810d0a790e4e257946081873b0c3d3803b11820e4c20494790186131c2c085671cfd1606a3c86ad065e159c74444c78812131c78240c38812166ca3c85610aca160473c8efb1e0a099404e82df0c2612ec1d687252282201c4798f0107fe152c2a68de10ec6079c0148637293e030a2c0d4790ace160439687688acf00c42cd84bb077a184c16f809d0062159a2c0c59b0b021da236cd331235d16062048e7f074e12548d0888111ca1b643b68e7687272304761859b28f20e4c2c08e811cf20e9ca488e7f091e468444088e511861ab43b248c3a8f21da61978e888ecb1dac36c4705a6620ef22c0c8c11d3a3b0c46094910e0a1d942cd8a270b020cbc7ae86b71dcd1d9676185c10b7e0cbca50458180620e9c30982df04ca1604419913f101221ec9d6853923411c1630982650b361c141d388e31e4e3d5424a86ad23764682382c61305be09942cd8f051df61c14784439391823b0c2cd947929220cbc1c98e791e0a3bec7848f1304ca0b7c3098705875a1dac356913e872751e42038e73124a289c30982df013a00c42cd85570ac2159449688c3077a1da43b2870510f6221443f910d101623dc8d482b9275a4fbca148639072614c429b80eb0d02366c96992f2944f0cbc7b1492585be00c4a4888e31eaa1ab446148e3874e126c49291352341230e30982650b360e9c1de887b10fe20cc47b85dd0c711e9e01d8ec31ca61e9c2cf88c11e211e9e761803b1ca651f47ad94791d0e13fc2b08565083a183c4608f1100621e9c43d83bf092a0cbc7b547a784ca1e9a460c4bf28e913fe2b185650b8216fc27f47a7875a20cc35b86ad1dca0cb47b547258c2620cc263c6b70d5a3b541968f12807700ec71784c709761c9401387a68e4b00c474e46178b6e478a29ec5630ac214f2263c6171d92131c366803b1c5e102439282d90f6e08dc3de80430b6209dc19483750d96230474a82db1ce523063e082410c420b44892828506111c9601d8e2f290a131c74e84091d861674392472b885248d2392cea91d6e027c24a83bf10f622144408851101623940648e950d5a0ca474686e1027e0e1418a44c78c2e38bc01d8ec9098e3b3a30bce2f0c2e0cbc76746178076185c392872b1d511e9e2db83c68e571844395880b11f6464c74a472b813e158406481e70a99159e2b0888510fe202c2b3472585c23a5230bc03b0c2b12ec717456791ee03248a5863c84fb170402782a304f914f654b8a9d08ce2a6a27fcf2f245a39b2261c62105a910262589462879b130ca2f4053841e153a01dcec30ac615945138a891c9638fc72a859d007638dc018849b077e21f44748e3300a638ec91683f11c4e374415181ef8e5a46ba029ce551c9638dc24d859d00620efc43d8887013e02f411782370422014c20986170c2a15fc2be840f1c661fa41d58429085a390c20481ef07aa01441ff8dd083df126c2ce8031077e21ec1e681ef0fcd102672a8e4b1c6e126c2b08465099635ba0f7c1930936167401883bf110223344728dc30ac6155c2b08e47076a4624718813b03de1c1c54641ef89aa230c45e882d11c607bc2b3853c80a738cc24d859d00620efc44088e510f61fa41d58dc30ac6155c2b084fd09fe391c1da91891c62099c3578d970e4a1cac419861508121e9c4608bcf09a6135402983d2979f158c2b28d990a562f3a719c5630aca17042df8e27245a38ea6cbc6af151b1b643b78e32807700ec7614a8b979214ac6c2403b8076391c27e83f51c8602f4120822f0ac215941f383fb1c763744092948680770ebc04f83ab0ac615848c484a71c62474c24282670b1a161c097801b007646341fa8dd11c76390c014842900a21fac44494269513289c05e8241045e15842b28ebd1db251fc6cb84bf07ea0f9c1fd812515123d1c7908def085204345438a8d0a4e) (ReplayFast.packedGroup 6 0xe9c8d0491b874e246a70ac0391c29398617592a0896b12d49cb4e5f81f24e3a72ec45b2575396e2b090f0814b02947354e57844e08cc0944e558b3e233a729c04124e5392e615844f185d0ae630982b89c8f14242114e3f8a4e488a71dc25d265538ce2e385c90f8d38c62d582ae9c4f02b405491129c3f007c00a81210416036a70ac2ad230538360ec851e9c171eec3da86cb2409380e11882290421380630d85a70b2d37ce14383489bbb097407a82429b9b159407c82429b8b0ec42eb916c9b8714ac92d4d998c5602e42a384229b2f19cc2cb4d9581d6114c9b19198886303b422886610861363e35f87009acb02dc2888422969702b416a4b3d8f5a1ed43c34b158eaa0c5c1ba823106852c4e330946a953b096c964808f01a2032c87981c49537247c985856a952f0d441a78b5895133d04a3c8e8893cb1abc18948df8faa094c98393788d6714a459d44cf85d60372205c4b90a99014e2ed876902aa289c029939b097a0fd48f2946d0816376c2ed81b10ed1102e59e8eb080a7176c3b48a2702aa014c2058581014a2a3478281371b86378401581b127e6200439c816480a7102c2ed8769144e3a7419785db0ed21edc11e8563045e08dc3de939b097a0cac8f2834706ea13e4379805304260a946ee8df3162a07d41a98b928817102c26789e50b3e176c3b48a27006604dc1df887b110a214440e88df06563b443598e0a93cb133c205859f0b0202943e0823d046e1ef42ed87690b6a05545138033026e27941df8885103a36646ee86b31b9927960168a8d0b3e289c67793f291bf04dc35b8c0d0f8b0d4c18946b383e2059a205c40b099f160475b440b8816167c2ed87690b6a289c0198137077e21ec4428851103a0cac0b28167035a133c8f5917f1dca3bd49d48e86899f2a3405285db0ed200cc2cf8a27077e2214402887d11d2131c2b1829d054e09a42f385e50e4619fc27c84b90dfa365c32a81f51de9102e052840b053a0a9426744d19b2a36b42278a96899f1f14120823d0f7a376c2da805b065645fc544440b951a167c2ed8769144e00cc1df888510fa201447493b91d624fcc1ff8dda814b176c3b48a9d1cce029435b8e5d099e0cac73740a5899e39bc0528a270816397c2ed8b4b0b3e0efc442881d10f622bc54e8e671c0615842398c0d02ce06b40f384d123b239a4379854e89a30294513852b1ae1133e0528a270816397c2ed8b4b0b3e0efc44088e5153a399c70186ad181a1b7c0d68a9a814b289c2058e5f0bb62d2c2cf83bf11022394442881d153a399c0528e69097239bc35684d0814b289c546840b1cbe176c5a5859f077e2214405887b115e221c54e8e671c0637142b08565014a398ca3c841f28b245ec72b80991cda380416f912e814b155c2b0856509fa11c46be84731aca15f435984f309e2104c5998d7f014a094c3ea84ce88db13f4a2593da88170fd454e8e67081612f473786ad0b3a12dc7348a8d0752131c2b085651cca11b47319479292e395c7008265083a51643078e6d05be4502236c5610aca109621484fd1ac9102e54e8e671c06289c0aa8a8d0ac21594212939b07ea374c732802b28ea398c214840b1b22166c27e8e6d1cd24ca4a41440b80a20ea426385630ac2159421489e51b1e3644a13846d11222224007840b11bd109654e8e67144e2a341d484c70aca39bc2ce86ad07ea3994a3a8e63085227941fd8dd3084a509c307888e884b00ac5468051153a399c356859d1c06289c1d484c70ac215944f294271b222244444800f11be026420584251cc52a760aa85db153a397c1fd84a728c22c4a54ec5631c06289c2ed859f16962a74a3091d31cde1aa491e93e318192a761df888111ca21ec42885630ac20ed48c48e5d1c0612a454e8e6e9c07158c2b08137026a399ca2d8e5c969700cc3b44a279696176c7068e03091a055411e85630f7a158470a8e5f144e3c1270ac48d02aa08f42b187bd0ac212848fb8e6f144f0ed48c491d316260d1c2c68a269c0738345a5848d02aa2a343e0823d046e1ef4a308f051cce167c01985b51b3205547018dee9c1b2d2c2468155151a125c24984991cbe3c4c7848dc31c1a166ca328f109c1b378401581551c0747948ec82a503621c8c8e04dc38b6a11943e0823d046e1ef46ccc03900b60a9c1958277068e054c8f4934505252d2e5a5848d0b0e474c2d98d990b5e52326cccd991ec612647aa4d99893e124c7ae4053845e08dc2b093c900a5365e6f98bcf80564fca5a5c48d23c52c4e3d785630f7a47943a084f8953b52546064a9b8e464762546c5630aca3a8c9168e5a95130d1c183492d892e0efa492c4bd0b66478a3f6c1f50ede44a22dcc7fd102d13fe43f88f70c69131e263832b0bb61da42e085bf29421cb43d787bd0bb61d042dc892d054a158c0aa802b0362479427c848d09fe00243f680748b73131ca3985c10b7e15cc2bd83f11e42249471985b915122a34a50872d07f648f477d4a8d8656131a544c5bf0b82123424b84991df64f3ca5045b980660fec77d44c78b8216fc2dc823d0f7a0d1c4928e3315123984263802b144e3792263c5c10b7e24947198a891cc208f43de83470b72131c513c2a723a9131e4928e330b7e17045448ed7026a24b426384ff836216fc2e085730af61234a0781651df6206c25e891327c25282263c5c10b7e)) (q (ReplayFast.packedGroup 6 0x19342cb551391fa1dca923c7c30f82544c923829aaa931ed4a81864b25924812a40c67307ae5202aa3c151091155160bb91cea9bf0c5ca6f8374aa87114c69f4a0faa86283c1ae835714bd550e53b8a19069e2992aa0c3db00cd54fe18d86caa7b300449ec553d842a12ec107553b82de083a929c4dd24a550963da87bb28492ab65588351155954e6587835115f925064a18351128154de3e58d5a9363274c1a789b0a64314dc9905535862e5062a99c5ad0c9d54c63e187c102924c1aa97c2a7069154b605a950caa370ec4a8d552b976a344c1c28d5aaa5314ac69d552786fe2e7aa92c1470309548e2d78404aa433ce405d551f880a173c1f2551d8886148c29083d7094a13e223dc47b0a45546e1d994a92a3303e422155178faa1f5c6ab447b8a4211ec2aa55158f6a0dd4a8653c196120d445935397a72e4f02a89c0632985544612c824d04a62ac2a87cdf326e5543631282d6aa17097406a8122a2e308a48b8550981ea069403354fb8b0653eaa83cd5f176e0e1468a55058f6a1eb43748788aa071bac8fc54b1845252c2a80cb25048e2ed2a7fc2ed024d53f669f8d3d089a34d20ffc24d03fd53ee2c2867ca9f3168c87d53758f861f043dd806709ce0ed49ba419b833652aaa54c58f2951530e3e187b50f821eb4a6154f78c461082a55d4eb295553d63e187c129e702ac05482429c97392c51b54f18022004c082546581565192a77c62505a553b620284ed07c9530e8e8829aa4bf43cca618024967b1c240cb826f1396023c07b9241089619d49598f2f0f6a46ac54e86eb01c22cf405585250a9a4de429188d508ca497aa68d4d1235553ae2e385d1055d53a612d817723c2084c044807f2609539e10080e087bf0ec4304866d0f861eec1ef84e1240a009419094e5a34a0abaa71c46125354c7e113931ea9c30c5c8e494df84620d1aa6ec1cd1a29536e01e80e129b3007c0c254af89721294705512f845252ba7e8c0f9012644ba76ac5371fa23b52a6bc0f301c1535631282d0a59f006407f92cea9a719c4a4854d18dd61e22a67c31f21d911e62a28478904f056c413494392860d5c4d054cd8dfa1e22a65d4cb26da0ec48d554cb876a46aaa64c19d255e0ca40e254c782f20382a62c7850cad530e0b681c4a983095c2278570a97f51542a64a9d82ee2a72629c0eb18a552f62018126a7231bf49c854bb8f6a1eb43c55315863e4c52a5cd17d04ee00e409354b783ae529aa5ac347068a069414b4ef586e63bd41ba54b3a26213e2a58c239025552be11c8128a95b0fa427354ab85360abaa54c5930cf9529e3da91752932083aa52c61b0ca1528e0eb831706e9528637e9492a93f024c15754998c4a230aa49c7b50f5a524a491d38d0e8e0e144918774a92b171c30654938f12524630d86529b2f19dc6cb548d863e0dd292ac53502b615ac92a81b4a90f005c01080e098cf0d3c633447988f23832a3ac28128e95206a36936ca8ff00f40c2547d85020abaa3cc7b50f5a1e22a3ac31b06894ede3d687bb0dce1d0265accb5276d51b61da86c90b2d263e4c78596a8cf26342cb5465840a0382a31c31b068d518618d92aea8bf11f42a654518daa1dd2a26c1050485512e23094438122049aa15c4650a4550a605882d2a84b148c11884e6a843004400c825d01c14e26274922ca6434c849c4541b894a148a9f9c38b16f54fbe23085fb0d41495e94a9256a7c7151c94653e1a8ce03229e7c7d50ae14ee629184a50aa94cae048932aa753065c26a4a4f88a611345274fd1a2de496a7e7cfcf0e5a3f429cec7cf0a66496a9cbc35d069e34226e6c25d1b994e462a4878aa71f0c5c8e447eb8ffa1faa9bec5210a3607748e2537b8fb215c29bcc7d90ad14d8e028914b25a14cc688b81aaa65703e422e9240a60f053412152f398a20d7456b52e583c6076c24452e183520d2296fc7b50f5a1e32969c5c528994b263da87ad283507fe29b8e6522de07fa95dd22d00c20c0a51fc09111b528e651f8a392563113451e52ad86be2c9a950cad1184a0d3c6055289815e0372927c6331a8548f60328296a3ef461403c51e38c6630d28ddc04f21f546b63fd8072a3431f5412985708ff31fe47444ad986a22b628c6c7ad0f761bd43008740a3130d3c1a98be8a2e308e4091514ba37e01ca8a0c67b08c544be22e812aa2530a0494c50fb805a43ea892d1bb2259326e2278c9aa1f701cc878d185119d2bfe57f8570a1db075c1ba4f6381ee0c0a7aac2ff0cf93d2605680dc9e83325c635837f18f13ce6113823302453cd61bb917503be0382798c25d041d3cbe21a916a9e4f00cc25086af220d3c8642883149e37513c1de4f1798520e345b44f118c224eaa784c25d02453bee09a89e496c72fc45b1838b17d13bd605a82d29de3074c0a94df58b3e503a2c0c5811be93bbe3da90ec9ddb094c8d643238b2a0c8a774c59d27c12a6e2938a9a8fdb124c3f6492d806624b2773c5a128493b6633193909daf11448b84ed5849a4dea768c25525593ac62d183b89c03171c7004dc3849a370a6cac2571b293a262cf924e9d0f00c41df4e818b46447a73fc59b285539e607f937c9cef09549704e7384ae4ac22b6c5590ad937ce0d28df29cdf0e1c9444e6d85465082735c66f28a1120638b848086d30e141b44e6989564e72733c24b25c9399612692de9cc7) (q (ReplayFast.packedGroup 6 0x348c3c691e922fe0cbc1958f631a260aaca7b9253023604842a687bb0f861ed486689a10b0213e48f38522a65704dc24b8c0ca3d31eb490487b51a461e340478ff725921bcc37e86eb01aa1eec197832b219a4acc1da83b323d24abc9bc52c9aa9a4822959c7bb0ba246aca5a8294a4a7433420252099fee023c8be4fad8ba20a5a7d2d08f09423fa27d1c02d220d3dee25595249ef319349644f779f463ddc7bc84951ef53e8e7d184a1092e3eb27d1cfa509323e8a8fbc6851f31462635786e0a19b0fa4a589027a4120d1c46d500789ce13e27fbcd232591367e01e84b12a49348e04791ea982f21ec443841296fb47d424c84a120a52dbe00a941696a32df469f4b3d8d5a1b82572cadf231231724e9c6fb13a52a763da87ad0f124b244e9c6eb240927461be8ae4939f308c5b7837d182d27363ec9470938719cc8b19518934319649ba498f86a22c0a4c6c8cf005a47da4a0c0330942441a1efc051009e401a17fc6c92a8d07463da87ad065e1e220cdcb511769023e04783df29c5023e0e8825f011e13b427b84f3265653ac1ef87c30f6a1eec0cd867501ee44a4959924122d60ff41fa827104d24b7c15789410a4a0bfc8f383771a461bac2c091ab0a46263c4c6903b1fba410c8f6849713e9263e0e8819b04e2348c37591ab04d21eec89484ed09ee13cc1ef89d3139e27344e88b3d134126364e1837b1316261c4c7898d043626224e1c9c306a2267a0cdc1d12656023c12f94a9153a066c1fe8127296209a4a63419b84d2066a4a0c17704d2521cab2419b811e53ac12f87bb055e066ca649545298e3ce492341d184d2024cac581d107be367c9c89479259213e437591ab299625026cfc1d107be367c1f492df04e252846dbc0f70cf619d43dd84f90a9a36dc8b884e7076a11f48d54db78a9a13e43e187c1024245ac92993789b3f1eb40e8867b0cea0f7c3da8127263e521c987916b1b3e180ca684d9f8cf64b7c6cf84e9096e547a6cfc7b509f21534291847d259246aa0e8c0932b160742696d01705be4122556c2db219a409a413d56d2a011e1e9878f388e9b0b7480f467d86ba2cd2155c7b50f5a1e249648d2c83a30f7c33e825d1fa20aac22582690f5a1ed43c6852522ce51e432d94b703a21d32155c67d04ba0f7c7e894a90f5a1ed43c6852522ce196c3dd8127263e0344065820d01aa529c3a681d10556543ca55474da9fa1d3233ec3df29d61e1c22e92df04d219f43128aad0f6a1eb429287890dfa0cac27c91311b6e209a6ceccb515b91e1e13481272a361eb41ef87b50f0e1e34a7d94a10a4a526455688271fee367c1ae957123da2cd23c3d4b1263e049c1ef87b50f5a03e4a668d9d0f0d53363da87ad299a19cc3da87bb09f215341eb95832a3936dea558ff69b3b1bec696c6eb1b2d348e1ef94789a2752a422e951a99971f64a344b519a260e046414af78a5635ba572c1cd10492b661378024955b1ed43d694550f121e3437e854c904f350463c8bad1a7a34341c08826952f0d5c66f4865996a2b64575484d86ae3372425caad2ad1209e58e8d37175a34340e688268e9b350469f87d31a7a15a4468917318f232dc69a8a971a1907460e88d8523da32541bd8d2283a30e443eb884b03a215648f6922311a2235c1ae89030d1e1ca4470874d06f62c423a6cae50e9a2b6a0e8cc911afa347c6b38cc303a20acc432884d25e1212e425922311a20d744308ae9162e2bdc0e88b50909736dc6968ca11996367442581d0a96f52dc1969368aa035444a8054f586fa0e1c6354ff796fe47b46c24d9f978a2e7c6cf8b7498e70e046864b7d98e62df41bd8ba6955b0d745564d9f86f647b26cecccb1a5a36746508a9785664bc24a6ca971b3e0d745834941928225327f8cff7092a3fc21efc61b07be19c4ac354ab86a20d7458049439f8e1cb47e5494192820d744a15379ab1213e2346c7db0d190f7eac086470d2a1a4c337866d0f861f049bc825d2722024c98f94b1024e3774a7a80d1265210141ef83e4a7231ed43d69390a6f35604323864b0d2a1a4c30d87bb012652c4093826f290e03845aa801929552bbe820907b15de41da4bec97d1fc549ae9bc8d05a4d61a2a5abcd05069e2d5aac5c60b2afd5626a12854cab0f09c41348652ab0b05140c25583a7aa139aac0c2690c3609c4329526f8fb249ba5e8cbd10ad555e612c92878fba4a1a5d2d579174a0dec5bd557f8f5a1eecabec6f30e8155ee3ed868912124a12639c38706fa31caabcc38706fa31c2abbd5250d9555d63918a9696a706a4970946316a555ce11482390249531e0e294f5298d55c61c3837d15b555be68f82b31985134e38384d2aadb5444128824b156d34be697837f07162e92697cd2f06fa2f72ab5c2bd063e45a2ab4cb99069e2aeaa98d531064d559e0a386caaacb1ed43d6878925921bac8d54d9f952e341a5f1c34f19b111ee0ee847a9363367c6c4494d936225325d4cbe306fe0e2c5d44be397c60df4699556389e6185aab0c4b70c2d50ae0e3942aaabf287c53c555d812a0abaaadc7c30f82189416b952d0162090aaacc5430f0d555e36a85332485555602a827eaaa7060410b41fb8a7207ea50fca1f14420e1453355378fae54da50fc37f0716287a0cdc19d0376066aaa8c61b0c9d4f3e12b93ceaa9f0fa49b6554d8f6a1eb41768788aa97) (ReplayFast.packedGroup 6 0x22a422a86851eb23cb426c84a51ad9575e2c285990abe156c2ac888b0fd222ac44b887b08aa0ef43428003081e575aaecc5870abe1564aec84550d0a3d647288e691e5957662c385850b32157c2ad88a71152221c43e8e55077a000c20795d92bbe3cdc7348f14abbf16149ea8f1f2bbb0fc46f655db8b0e16642af85590b62388c3428455114e22a43f4887d1bfb4f5c89683b9092a37f2ae2c55f0ab65712aecce3d27aa39126fece191bfa39a47094e8589365742710c55f0ab615642848f3d119e21ec43e88871152571c207845708aa3d9c04f80a7020e19fc7108e8505d6037c2a38654a82b12c4a0a55d18ab61564ae85263892a0efc93195d4abaf3d847118f3f27aa3d62aeac55b0aba1ab42374ec18b563b02ae9c0af004957463b5853aab9f126c2508f251c7257360e08d9eab971fa41e855b3821a56caae4c0a9015e20eaae3c55f0ab6184420653d78abe15749eb55c5813e103aae1c033092e0eec931855b0aba04dc23855c1910e2322adfc05107a156f625f949aab7722ac47541cfa21a028c15d81cf0fcd56e635b8312ab6f0ba443955b58c22104aad9c02900e556c62e0804f10f63ca441a935ca8e3198429a844d28e156be29b838b1ce517f63ec856e81e303c42fe55ada7ba20eaad5c39b0e2a1f1a95cc643257156a63108656a86f02e4a1b55a78e261d02a09c0152825434e869829a81ff03fc14c46c18d8a1b043e355a581f6444aad1c5cd05315686455887eab3f1aec35c87c6ab3b09241c680c103f9566e12a9599871243a2acbc16f02fa48a2acac25506f643a2ac9c37502a61d7c3ac8482a4cb03c493255918c961a82ac7c7110e1e165aaa5c6452a9556363f1922f0e1e1b943a0558b8be6562a1f9c7d907e5562e2ff916cab131f4c22983f311aa235c48c89030e621e8434743f384ae114c2b840798cde117c3f0825d07e501de03c800100ed560e2e987c6a193123c24d90c882eb05d40b5839d2452090c0ea92d4a70f0094914805b06114a3e12a90e8a4bb45cc92e45fd8cd24e1c2fe82fa821f0954947810e9cfb16b473e8650aaff1af42414fe5a0a241d424e8fe085570aac82a908909423f92ab8c49d20a54a0e2289282aadb41fc82b84971fcd55ae82a907d092e3f92a9dc22b04660354798953b02fa4dfaab4c5490f1d55963da87a90d3d17c63da87a90be21a7aaa6c5ef0bf645b2435d0d7208117e62fc85ed22d917f6435884e8be317c42fe916caa8f014c76155378c0e05a63f186a482c705a40028162a8e31f641269470a12304dc09a909096cf0dfc5b3552ba8623cc42aa551f83e607dc7ee4b0786b20d34583551d96d230a41c28c1097c30dfc5f04d2f9a5e54aaa8dc7d90f9e357a899c5a122653b9e0178ee68437149c10d51d78586475a7aac6251ea9367e1068d9eaa2f1f54a9b55038fa6545aa67c74f2a05518e38c9462a8eb1c64a3a53158ebe4c52a30c71928c111e63ab8478a7c71d64a6752e18ea64f8a91ec71f25c13cbe2eb923c8903188c79741a383461202452c55f114952a61ac8c78a4a7494ca8d94a91a81546e1a6835b19e952a61aa8cdc9997332c9bd53ef86b20d6c5a44d7f9ec60744a8d8d4083a30d6c1af8b1c811f0744a548d7f0122023c3dd951d11b64fbc1a2551d83a235fc03e8091011e17447d686752a3a1bec37589110b2d54763da87ad29521e22a63d07b20ee1cb4a6354a9811e47ac0e88d7f010e02441ff912f295135fe201957e95172a2c6bf551b86b22ce2a88c0392721540620186a0a9f7322c648844d192553aea758b6aa9eb34fc690837d178d53ae609837d183953464fc89ff08ce27daa66c6230839532e63c94f516e95326ab591aaa98f41ec8288b7d1fc152de2d38652a477016c7d648cb919621fa8facd37070e2efa5bec5a50066128491d86e292fb2df44be91f4a9430ba49c8c5b104ed0aae1558feb09363f7a155c49f093a416a0e8c1d105564de6230812696b30d6c5ac52b386a2301a904c5e11791341e9bc834d06b6341a7c2c0f7024536de1be8d1e9a27174414a4ce599c60d4c5924bd199ca0d4c593478d8fb22f420e8c1d105563e120e8c7ad03a21ed49c8878d0f121bcc37e86eb27de09d404787bb24120fa46db8d13256652826dbc0f72a1636da9c8c08f03a209cc1559171024e4e44a54c7bb11b62444a3183490ba2470aa53cbff06fa2d92a50c4f925c2236a7c2c25f22e2048c90380f301ea03dc0bc8d1324bd300e601834f15913df66158c309eab17447aa4f739f0a0a847be4f6d9ee60a847b65487959230741a78c0297cb2fa45f7835117c9494e6198c1d06a2300a813cbe9157e0d745f741d1a4a607449f79026a82f16aca4a50278556023c3dd812722e24e4481353ef8f6a1eb41958788a7230ff4abf4c2b985e11346154ba589b2054a0cdcba503353d0e7a19284a6f335641aa8ce2a6eb308c6048351188d4b2624d83be9e8724243464c6f814e3d0a5bccc7d16f20df463752538b625242924c1a909f148261558126a3d3126c883517f8b5e5242866cd731ae211346b14ff7a1e6481a691c5a524910aae04787b50556118469191f929621bcc1979549240e24427b1cac918660d7460e4d238556348c04793ef22f926861ad835518b50aae04787b50f5a1eec7fb920901a6033406a92c90dd61bf437983c7292a))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac5a78db906ba3552022c44108861eec11c84e6800701140018ecd0896150423e8d790882110c3da8b4d8466148a23ec541008a112c5a684410a820ed4760847d2bbd2d365a680031d9a0fbc1f383f11e1a37dc2d2849b1c423d7a6dac7530a45369e22084430f6a4d026a9c51b0a3a1ed499e4cfd83c64b025a6c0451d82112c5a6855f0ab615642748d931b5227d41eb8cfd284a11f623e8d96969b15742ac8b4d1b4d33f6220883b09b20f8c1198523098b1d5c3ad8596808b577c26280031d9a156467e8f5f008a3c3424d8dc6808b13140018cfd1ebe3b0476685591aa63d5c2538d71078e127c0228e4e9aa71564262800319fa3d7caef8ecd0922371a67ec3f91d820eccaef8559098a3b342258e9b1b6a33f46a94dc789d235c267ec55f0ab2359c2ad8d7d0832577c26283b31d823b342ab844b09b211fc28a847708fa35c46cb8cfd0936111c7248dc71c3a08ac07c9195264e37c26dac55f0ab2359c2ad8d7d1b6a136423f847708fa35c47348cfd093600f47244db58ab2354e2748d71092a126c7a94b4d89e613c45a68db50aba15641ae8d5299fb128424f8f068e2f03e422344c588963b3476080030e2e1424262840307f235e42af855d19fa3c0c6f68f1f0b4a00b402893ed07a133f62258ecd00061c5c2848d791d82131420183f919fa379c44688b32baa125474d4cfd9df233f46f14de78abe15741e783d10ae6000402892631bbd13166bc855f0aba3cac7ab84c507f63c342d2849524c657540008de6898b3d5c6bc8f2b0abe15742028df7098a0144aea8de7a7ca0f426bcc3e707e20fbc6fb8f0d1eae33f60168b458b4a498a38bcf3b0e2e1152456c0b7084522ae3dd843909cd229e1ab91311a051c5e274854108323b347608003114e1c5c284844b08ae128424a8e451eae2d1470c83b31156112c67e83d7080622b267ec559232a100c6f64b45841a00f42aa80db01f20f5c04784469153004ca6c47178a821c5c7668ec10006142445484c5114e0ecc20c8b44898b13141fc8f570932393a5a2c3d709d6000c7608ecd0abe15742258f0d1e063be420184991bbe38d402883d11122201445584e704721964223803d292a383c14e95b2915b55cc2734717914e3b042a0850907660f5c735823909ce1c5c38d85969153142427488a89157172438b8596915313ac2af85591b2636bc27683d7168a4db41ab8cfc914f115420b85418abe15646b344558ab615646be41f78fc21e22013c4d9094a142472385910905000e0fb8ecd0006009c74d41f787ce3b3400180270d0a157c2ac81f711523be20fbc0030d0a57a44558ecd1d82157c2ad85591af2115445388ad0fd223349eb8f251e2a1dac92c85411c2607dc7754d7980061a14766855f0ab212342538e17114e1152455cecd0006009c45595611df122ae00186850abe1564454d3d7111622ac22a405d808202bc06d40278d0a1674af195e9114e22a43f4887d27ae44b41dc9197119e126c24a802700623cdc6f383b9092a233c99295dd015e0ecc1dc849b119e44b426c8d791c9237c40a3805d004935e62ad855d0a1235e2992c4951e3e573c6f14f3b8ab615742ac8db281b300fc06c440f8abe156caec4003881e000a734cd970882111c05781010049385e3f488af27ae575478f4dfd8c3a187c28d4dc98c3e165a207c40f091a185a207cec10aba156420783c709d235ea207c3c508ad000e766859d0ab6157474d80031b9200c403c9263077a3cfc7ac887b081e1fa47b093d70a123cb426c8d789b933a6c0018ecd0b3a372424a92632baa00b44588df911124f5c1f88f2c9b93388c6e4859d0aae3d642078f61094a115c2508e51007a08346cf81ad038206fc0dc8df929e60a9406d81071319115e2ac8d70881f167424d95e10771000e001840f00620bb4703440f9d9a16742af8559077a21ec43e87e911524f5c22b82ed1c0e3a8408683f11bb101e601893eb2b89000e7608ecd0abe15742ac844b2bae57b4001845708aa041c33f86532922183c2c8861f081e037c03c80c1177a4c945e0440f8ab615649708d7c80f316742af855b1c2e103444a8887111221ec6fe40038b3a157c2ad88a711521fa4443887d27ae0ef4467912d0772009c0018031093612542078e690ca6379c79b9273015e45ac03c80dc9e6f384c1f88dca9bcf385c79d8f371bce573471e4e698b22187c79b8f151cd238f2af6cecd0b3a3b042af855b0ab2195c32a860f0b22187c33f8455114e22a43f4888710fa4f5c206912d07723c5471e84951cd23cda20ac55f0ab6029c30c8414abd7162c32955c1ab8e5704ae84ec18b6e3b02af4c55f0ab2571c22a95e791522252af2c01b0309575e2ac8c909d833a6c76685991d82575c2d895e50066579c24d83b910f6578445795d4abcf161c2cc8f611c92578c45388a90fd221f49eb83b91e4a12547348f52abcb16c42cc9263077a578643d887d0fd222a49eb95e31eb2578479655e38abe15643428454abc31364aefc55d0ab235eaaebcec11d9a161c2cc855f0ab2575c0189263077a21ec43e87e9110e22a49eb95c508aa1a142d88f591e5a3cfc28484d9094a120aaebcecd0b32575c24a95d51166576e44083b8abaf16c4aeb55d991161fa444b887b081e000c1de55d79d9a3b04aed85250abe15742ac95d727ae5764250912d10fa) (ReplayFast.packedGroup 6 0x8dc3e34911a40658c44885633861a09e419a89672c631c541a2562f906a1712b16c1d706e158ae2ae855b08e958a61ca839106c14f6e403888727b5154e67e85528323064422992dc9dab1f3c76a5627811e4a02998c317068a0d0c3d99330aaab168c46742df8b460b7c31c9135119d43c68788074a37b46f44b845c58b8a5552b12c32f042d588e3d98788ac4326cc9b689faac3f112c22789fd13a925861d883b312c136d61d983b51b69587612b811293fb0ec41d9961092c31174a8c495d92ba27f44b051458fa603b422886610bc24512b0dd0f92331511e3ea8568940b18cc4c249fd940a14ac50049f587660ed4a23495f8cc249ba4aec95d0a6214dc4fe495d92be14a44ae495b92b614e429b89f492b7256c299895eac330af4177446b832611ac26a561784ae0454b0ad0f711ae0fcab09c67b07620ecc0818448931708c41148212931311843028404926b262c49a89831312095c54d56118cde11029a6c1d92699583e08190d0ac1b096c0bb8212ac170c5c77548c78b4a231ab04c5830b1a17b471f56078e2a0d1491994b4ac0b074c0b78212ac0714e45e2560186be0d6c595555786fe555aaffc7c70a2657a2afec7830efa1f1aad0d5a108b157a63608488a52714dc1269292aa0f186c30e87c6a89b14cc61a4d31a9e6513245fc583117d328633895e8993746ac2cb862122252f863d486ca974f541c5f08ba7071634c25f0c37d17c1295652a8c9b194131169a594f72bf930e661c844f188957f63538304abf71af4244441b81fa106aafcc6e50dde165aafbd34b0d4d57d616982cf0c520dd2af9c031077957c63f18d5288f711ec2a8530b8c424c2aae6c5912b9957be01983bcabdb00e41348096abd31f8435255e3819e22a2af0ca3506a228c2aeec2e7118557663d587bb0d4950361b3940d05754c2e26182d101620c2220dc41b10752d2e797880f24ce44c491648a18f0a54ca3c9c0f70611117e07c866f08be20ea281c4670f26140c985856885d718841758b4a885f1c1c0c784510cc203b421788a109a91a263b989010d1118fe0ce863eabaf1abc189524ba496058a556caad23611b6636c8e54aba70f5cae7c45d0e2d0de63ae8378ab9b0b0449555c5865644c2adcc5b504ed50e62119575287156ce313850f084555d6a1b9267083d547e0598437083d536628882030a99532614c88ff00be444a8cfc281061120f616e863d107a467a0fec1cd070a07f2a46c2132792083a29ec09f0a794bd62b192f4a8d31b0c19354258b0e193a9f6c4511e854f967bc94c8a76316b432953418d5a04dc9d84b5d8b660f1a10ec25d0425045e9cb8b5c8223044410e8116905b0e540c6882ca67b36b46c9845115294cd659a8b47968e2cb2998c23106e94a0e0769282a64f20fc20253258eb25232682c4531a0a4662983c6630fb20fcc2299468a5df1f641f9845325dd4b062858482a55b0bfc9b649499292009293dc13f2b7148ee3dd923b0691498e30f8422a47317d43008596a3674cc41214d9d9b3a325c1bf8c6a9b3b0e241bd8d2490cb21946ce50cb8b46167c2d290caa32b169c7a9864ea3170d6c9564d5d96ba0d646ae4f538b1616143064f3b98f2325479bc35d15bd3c0e1cd81a1260e3bae38a83469d830c641a14e878f6a0dd2734d305041d38fe902869e84f709ec66e4e21805e07c40644e19870a343270bcc5d18f20d4464a4a1784a2095450b4e13aa961e226f3d51f1f6207d47dd4de3977e35dc29b8d708627170419a82a10bce239c41a885104fe00241894dc78086460a59ed335119d231e24a8e8724722cf2239c13709321ab423947958a4e38fc985891e8f271e543c9846709aa141445dc8c71175369e12e80d50429354e90286a49157093493d48a7aa7646ca0eec1e103b9155e01a95d2887b0cac1ba4003800615021f1c7e30fc21c02001c00307c61cec2ae85591af6361469e84ed0cf910ee220843b10750f8e1f18003087a12e422b443d8ab6156421e95df07c613a46d4443dabbe112c21e8d5309b2369a21ed5df0aae08cc21e88a70f66136c28f4557abbe112c2ab87b507ae111a2abc3e30ab235c4aef8557089611dc28f8231046a22ac3e384df088d36e62628597082e1482681c1e319fa121c6814d5583c6340e3af837489c73d6424b8f0e87c715742ac8d7b07c6138c2ad855909d636e2271c3e307ae13b4246855b0ab210fc68195751aa910fe9b682ff22610f8e1f1843f114e136c21f844b07c6229c2718441082e0ecc38d87130e3e1ecc11f85570006567c07c8233091a147c9fc84ed0b2e000c2ac844b0b521a749b38cf106ae2cd2271c7b309c610ea453c23f0472155c22587c707ae139c2898440887f13ac3dd83e3047210fc273847f00061af41da810101fa03e433786730cee000c2ac844b26ce13b459a8597004a16cc2d48405011a0d7c61743e38006156422583e3114e13b427583d70886111c1d9841708321eec59a8d851b8e1af42cb85b30b5210141af8357185e33c4046950e9b8f4db41ab8cf096af2d5c6ab4b4f8452083a453c48d0ab6156427684eb1b8e36e45a782ff114d37262d4870087c719dc1f184469b8f13b427583d7169e36e49b683571a0536ce1d985ad1b9135e630286a483bb0774012443b846610ec291447d84ba462a001c55b0aba15640018db309da)) (q (ReplayFast.packedGroup 6 0x112c13489e3140a49ba369c1ad2379199e02289c113f2280c4fb8a0704a64e7454d87cf0a661d1c46989ff11fa59343d487410d9a58dc3ba4593808a0ebc1d889888b130ecc10f804513960d64049859312d225ec38a8403008a13c42ca858912e9199627580448b2b1f7cabe4593869e0d644b3458f8c160aba1d9c3b3043e272c1ac89cb008a13c427583b504d225a44bb897512f648443ca894f12f2396c2c4c56d12fd128e1a789ca8767087c0d680210b260b5425191dd0766272c99d834f13450ece4e584a3043e0d3c1d9456d86fe49421d9c251008a06b48ee860b0042164c16a8ce709e20ffc2c483b3126e264c4cf89ad25de15b4b0f89ae876701141d783b107660ed438a81952c62199411c832b0652110c3a0897d13ce1f8c99e844f1279162602283af076a26044c396310aa70cac194897c8947087c02285950b12164c1d7858f07620ed427584f10946182c15784050896154c86f871513960944332898328ce261c9089287126a25441bf8e5b1321199612880210b260b54332856d12711996010859305aa0114127856d132a26fc977928713820e243f1957d138915b61bd928725ee266a2a9c4a3043e00842c982d52c26272c99d834f126e267c4d68981134a1f74a6044a3808a13c427590a5043e00842c982d5076a25a4499896312ee25d44bd84a32c26272c4b9921b0f2a455c4a789791cb625fa251c969008a0ebc1da922512ca0acc7fe9021203258cc24a8497202a40a41968fd8874b21e49658904843f272c1a789a313960d6410f83a488cf0e2c8f6421f808a0c5cb188281043d0e9602283172c1608c41b289111242489a10fd60b046200842c9837104d20b4a0e3c2b105ed065638a834883271f3c92d404593c258f40224187a63e4e3a05fc02d21e101160e389e12c7e008c00e8021074a0ebc00b83b3076a26e44eb893113ba087c4a48cfd2c9e13b44ec81870e0e119c49d82570ada235445e88b7008a13544ac854d01b6064c0ca90a71fa600c406080bf0fde1f9c404887b21360ef471085a50945119e00e8017004600844a484ed13b258fc4ee821f2c9e119c02288d5244501160e389b903ae01144f087072c7e087c4eb88bd133a4e3c4d14467803a005c01180211292024408389e109da276438381872c7e277410f964f0faa0ed41d981c7137233f41d783b112b215346e190b5214e3eac46a8051124e24642d2859f0e61061eb1f86d313ad01164ee846712b6061c0228745043d01164f089cb030e154cb288533288e235448c835b0faa252c398839111a623f446880450abe1dd43b988e10712166c33086650cce4852488d22512d20c5c488495b87620ed49b681c713c258fc3818707137a0c5c95784f888cf27844cc89a2830f252c4f085532ca20ed41d981c7138a33f45008527288e235445e96210b2a1624b1f8701076226644d9936d13f6119c86390c109aa153c1ff84f9030e55124a5c9e121725942022c9dd008a278a10fc1c707660ed44dc8cfd13b501164f085532ca214cca2387d5043e584c02281c708b625844dc8931132e277c9ab893a843f59442a981c713c20ecc1da89f3137627b467e8533288e27ac46a88d1117a23144cc96430e0e119c26a821f24c101161d883b3076a252c02289d4929759444f090b92ca2154c2ca85892c7e1c041da90c10da7428486d46cf8da61b3c8924553ac7e275c4a5855313c242e44a585950b1258fc380895b076a25c4863495b838e58fc1d983b512ba256cb2049719b6a16542c4963f0e02123c4b8494b93ba26144f190bd269a27d422585950b1258fc38089e107620ecc1da8533216e431c214894b13fa546402294d108a624ea4a5c94b08ce27aa4c2d0a11309252eb2189e906ae13b44a54db5838e0ecc1da8db513c242e422585950b1258fc38083af07620ecc1da909f2156276c23389d5008a27622a9c1c72c7e0ecc1da8553137127d62ca85892c7e1c044f083af076627d485c90a293eb071c1d983b51b6a16542c4963f0e020ecc85e83b52176123c2a589f4a17b278485cc6d513c542860e383b3076a36d667e89b893eb0ebc1d983b5214242e424a90bc93e30ff434f499986a2272a4c2d63f0a9525c61d783b5211241f424a9054904b1ecc3c5421b811e118a0e3d63f13c2071c4eb89dd0436272a334c66913e2266210dc74704b2555a0e3c9e3130a086c4fa85251b6a071c4f0882512e2086cb238db4930b086c1da8e5b12b125c610d83b51cb625c44ac47eb8fd601d24b8c9e12ca2277449d87d5158e237443b89cb2b2a0d6c4c2826912e15946b1f89d6904b272c05e87d706fa209210dc21b13b55306a6088dd10ee56544e5421b93ba272cb1f89e107620ed44eb821b13b24db41a889a2ac9f149c4eb474b91c21d243a5913e933b119c9d446698cc219a44ce564d87660ed429194310a35443e887941ea6af0e9412b92ef26ad592e0478792ac9315242654dc38faa370ab10c3b1076a1c1cb1052ef84ae4bbaacdc0f7233d455e3e7959b22ae5302b1fc4f32c7d591e79c83ff1cad591618b8330a41f0e14907564387620ed44d2936d13d1590667e89c4ac431c24b105223a446272ab1fc023003a008400b894913960d744f05513aa26234ab1ec35d13954fb633093ecac7703e422456398fb61a3ab1bc37f139527c633189f0ac6b) (q (ReplayFast.packedGroup 6 0x3a728d5d3250b2d467e11b947b1d79159e3568566a31f011c9e651778b4a48da8b6cde1220e37ea8abc2372ac23af23fcc7f90b8945563919333077d449611b84b91d7924b62cf892c879b0f346f04d6f846e35bc75e50f58972152a6b7c4b91add22be152802b00ea2f3c87a446d910e22bc236511990f60d5cb17510f86ae0d549fa4e379c6e00cc0168dd09c6f38dc0158de0a20b0cd493d50eb8066492a86ad0eb07752cf60868b3c9eb7158c2b08ee528b63d6a85cc35b27f93b7e85c8d929323264472a4d6f847a08bc39e91d9080607125e1c6a90d5a1abc8e98ede8a63235c87b961c846f14943db87af046e14c43c586fd21aa58345e14b5b869e33c2298c525045e08dc2988b5b1add440ea948bac978714943db87af045e08dc3c5821309822f0c8ec50f5809e2a326c0c44b025135be2b085291afa361c2968d709787055439e87688a5314a429985271b0114a66bb85291add1ace3598b328a631584295c52b1b0e35f42988bc48a5714ac5e58529178514ae29585371b0143562b090d515ef43d429a8af6a1eb2f0c2938bbea1e716442c38652a1e316bc32950df809e014454650db8022502286acbc5293a35c2863c7e126392abea298aaf06fe2ac2860c28128ea09bc138897f217b26e46cb43b38f9a0e3431983b2a1771c349d450b9889e11446d650b7806a4c8a85ad25728420a5a853c6f50dce165a851c7e121454296a9b8607276e26b2851c64b13c21a8a29ec61927b614f2485c6af0b421db430986e112164434428940ca1434e8c152910ea13f06c49a0509b8b4a126c3b587f107813ff6331957a9fef03049b24fd38cde116c95e4fab900e4eb27a7c7d90d1d35e63f18d789e9b502c88293d29e9723641f94f4590465672799c5ff0be6165a315c0b90c560b4a78cc1d704393bfe1bd95789ddf096c8f3820e9db7117449b4ed582020092760c1d90a8e5832757c38724ed39ee0688f30858b36e4162941d0b2d39a612d8231041e032c068899e9c831af497291c89c7f114c12b920a9c77114495844cf815a133a706c685208112ce8b5858524b245ec3ad80af0082394c06e91790a8a08742598e0c800300040048164911f223c1e94e138b9a172c03380249c171d4c3c44e018f5e1eb413c82b7048643540ce899f1c4e0a6a6f4c0ab29cd17ae3dd87ad0e8117a625891ca8ae717ac2b985e88b9f173cac14de7a2064b4a042c0850041005e00b95f09937005c64d4dbb802e57e26dcc0172a9536d600b96089b2f005c9a74d53802e57325aac0172471155e00b855696a7005c7094ad9802e36e2262c01709892a7600b8e3e83bb005c0ee4a9b802e39a250bc0171aa5281e00b93868be3005c2f84a05802e45da501c0172609280600b953a93ff005cac545f9802e17e24fec0172b1927ee00b958e93f3005cacb4175802e05d24fbc017258527d600b954c93e7005c95c49ed802e3fda4e9c01713a527ae00b8a9c93d3005c5aa49e7802e2d4a4f1c01715b1278600b954893bf005ca8749dd802e497a4edc01729d1276600b8d9693af005ca5749d5802e382a4e5c0171c75271600b8e009387005c9a249c1802e4dfa4dfc01726e526f600b92d49377005c8aa49b9802e46aa4d9c0171ddd26c600b92b6935f005c91749ad802e4812495c017125526ae00b91c28f23005c3c8470b802e1c2a4d4c017231d269e00b916c934b005c88c49a3802e43d24cfc01721e5196600b8658804b005c0124597802e165a4cec6a72aea5334ad2499b9cae02ea424c84922c926663da86a4932f08d4b1a4953849a254a4cac24d1da922ee3e888ba9327198cb1c4991853e56c24c4c7532ab1261e0569514930b1b1496049838ce2467a4c0c259142d25fe0d08ec092f71f74a8d441b8ce6106a4bcc0031c8125de0018eae92eb000c77f4973800637a24b8c0031e9925a60018f4a92cf000c76d4965800639ea4b1c0031e9d25860018f3292bb000c7a2495b80063c624acc0172451254e3e7932092a3091c92a494f93861c5a0fdc24703f5252e33b94808b031af42c043238e320c8a4a4c5d1248d24f608095409277499c95d4939a086123c81d493781f220ea022c7d9008924d63e78570926717843474931a05e0d9c80f491f84b211343c6491184aa4fb245dc37f251d021645d891e80f7005c12f891100f6021495b93169223005c093924101ea4ada433c24710ce0da245bc01727c9229e00b88a690f326c46c247ef8b4a00b419a85c527d220e23cac0330b4a46723bbc37506e218a446147758e6a1cec3e346d3815e4aaa27fc57909fd19a634a869b2b3d058601981608ccf114c52646658e2217622c9c22b0466084a2c4c02d275515b629785390a6a36ea251cde724410ed6126824b049229ca1d9c5370eed0ec6291851d0ea615521d7c5a70c9d087e2d283be808b095c22992e680470ffc2c740218e1a267200ec7150b29005e10f804500460074010801709ee252210fc5890766164c1d783b1043e128c4d743b1894626b210fc3af008a13c433283b312c20ec402284f1043e272c1a7899f134e15b44d943b184a6087c1da89cb069e267c4d289a9134e113454d92111356396c4a943af875e011430586d2875f011438a83b30b12164c2788665043e0ebc1d884050b2a112c33389cb0da651f44ee83b312c216242c9866904a2) (ReplayFast.packedGroup 6 0x26cc1bb4e378aca0a6a719c7b701b938be2b285969c4b351c66f8357163d3886501823c9c3705140124e118ed61dc48254e0987320c743db8024948f292c523835114ad37fe05b823c9bf7077428f4129845a08fc0944def817600926f5c4c50a3537963d587bb0d45045e9cb93c1022d33e66a3834f19f1145e28b8996907b184c41e4de1898a1482236c13703e600bc236881502cd37760ef8ddb83b6009261bc03d036e06f43db8c3701b6080430a4cf5869e0d7467a47338e664c3a6e9c27104d2195a6e8c1a102a535be11592c69ad70e6c0ce823c9a631f8c30392449a47515417f4cfd82da05e44ac4b4d882e1d6c5a68448986f1edc01e89bd01b508be29c822e9857018c02f823c978708cc8bc90e50ce6111a258c4b128b92cf60168b3c95a70a945e74a8d8b3a43f2544d23d090d2a0e01c95b8944f289c5418ff909363fba541c48f09223fca513cff11ff528663aa878a93df040c73549bb816a08f24d4c421083e189c28f49a5824218d24a0c1e306ee0dd4353946d19f900ee01d90b68b9f00ec2e74669807619a23bac03b0ee924b601d8d30924f00eca83491b807657fa486c03b2bd122be01d95fc8feb00ec8d947c780761fd23e0c03b28d11ef601d8f0282eb00ec0ba47b7807653ca360c03b0d811ebe01d959e8f2300ec8694769807656aa399c03b1bb91b3e01d8e328d8700ec361463780764b6231ac03b1375052e01d814a8c2b00ec8c34219807608622b2c03b23a1158e01d87908ac300ec4d444c780761cca204c03b22550f3601d9152872700ec4d243378076445a121c03b0f8d08f601d8242846f07642a3930c845f1f2ca2840c78016001406341ef8b3a0cdc36f4125897e185a052c579082100ee01d823d0ed100ee11e80a51d860a8401d949728b2101c092915700663b0c9a3887f11ee167caa381ef1ed638945448685227507be7618a2722ae00cc7619347110223943968ee90d5a00eca2c812522ae00cc761934710fa23a42cf84c70bc6250434286af1eb500ee75481ef007600e43e087af024a112c34e915700663b0c9a3887f11ee21f4474859f098e029414e83a70aca3b243428e7f0c2218d42f182d904ee160c2da948f1d9e3a8c367842913dd07be8ab80331d864d1c442880b014a0a7401d8ea923d6544470482d9013e388474a40a5a2ae00cc052823d268e3b0a052c23d03de21f4474887b10a2455c76184c70b3e179401d82371d7a08bc1538ecf014a0e4c1958eb7220a3a32117c565185604920f7c23d10fa23a48ab8ec3098e07ba092d157007608dc75e83ff024a1c8c27883cd1e8e0e4c20494731ea208bc72143cd824a1c8c01d84031d86131c1ff9157079a3d44aa382a1235e23bc3b4888312590f3609287230076100c8ab86ad12821da2092d1570076100c761859f07fe08dc75e85630c6e390c0198125035a13e424684b9094a0efc7a88f4711021ab44728ee884c735ac541844f1b0909062298c36847b100c01d422f978625020e5c10d124d049611b8ebd26563d1c1c994731ea245dc76e40ef8d6e0c52029c5870c1900ee2b083cd046e3af407784b70076098c0e5848d00a604947618769054a22bc56988050e5a221448d8f12824b072c13187c1047a1ebc3de85ab07fa04948f586a311b647fc1a4412580a603bc24682371d7a12dc25284bb079a072c30a803b04c6090411781250f6e043450587e794320d6c50847b79bfe38447128e1b0e5d18567218f511e8e348c78043cd81de08dc75e84bb007606c4717403b80a637ec1e68ec300761cb40298dfb01de123411b8ebd096e129471b8def0d5a45b21e6c0531bf6098c077848d046e3af4120822f0aca12dc25284bb1c6e37846f78dd10b4a04dc35683fd181a45b40958deb06be0d7451a8c23089e307a131c26305520f346e980531bf60a74077848d046e3af425b84a509760fbc71b8de11bde37446f281370d5a169410f8c0d223225021e6c0ef046e3af430a83cd01de123411b8ebd096e129475b8e9d026e1cbe2d2940e8ac313c407743cd80a63b3a131c0ef091a014c11b8ebd1d861da41e6872d096e129413143cd8ed2014c3de87af0e8209a40e580ef046e3af46ed81b116522bac1e68ef7070e0e2455d854916c10f363b48ddb036200ac761829d0b3a47049818a8c866f4424486427d8d5e0cd477d91151dd1098e6fd8f131eba04dc6fa41cb81de08dc75e84bb23c903be11e8563045e072c07781c509f103be0e582371d7a158407791d88397072c19487af046e3af420487bd00a61edc36587410086158430585f323062d4c2a541cb80a61ef43d78741046e3af43db860b233e1e248f5948281df05dc2a6405380a63b0c1978d6e80a708dc75e84b9045e08f42ed803b038a1da489283cd046e3af41c980530c2e3c12029c0530546176c3b481b121be00ac03a87fb106a39b419a88010e7208dc75e8561026e057c07781e70b36153c3c2832b1dc903be09b83ad0362014c15190df0056098c263823700ea1fec4008805106a1f9c39c885d11e239b413e80ef02be58a42f3833706a2072c397881916490f362ed87690076449411b83cd1d794496117823d038a014c26382371d7a0e4c2b180330b3e44948de8def0542125c8aa84f8a37b00cc117823d038a131c2b190df054613e439191af11de200c9f85157a2ae)))) (q (q (ReplayFast.packedGroup 6 0x1824a395421a8422b724a9c38512a551ce212945117d551be35e8152a7e74fcc6415469802230aca32878ea8cf17ec2cb4c8f8196034401248df992a324456f88df191d44968098adc9f4307647d04adba3d6049a554caed15b6449455454598a16152a502c1a71409514614e846128a2514e2fd94b8a8a3118414e896b0b6252e2a27c38518d131de1be8c76a88f27f488a542195da0dfc56d53f3a7e6329298bc16f02fa0092809caed07162aa27d0c235132e075c98b4f819f023e8414f90129f030a941508f80a83705e40b6802498cb3244abc8c7893432684643834d18c9503e0bd8179078d502638f84f895d75024643835915d550261ad835f15b9143e287854a93fb27f43888594a7fb19ac33690a70bd54fc613c82950acb0adc2b24d2d8f521ed434e442585b2109469685b108c252e29f6cd1107022ec2395d0172082400c81e872b207d11b6249846ca7d308c405d89a28feb280c3fa53e586f60e1c5cf53db8b5a1c021b7c36f029a0c9a9e6c75f270d33a6614835319d11c162cf87050bc54f063f195d9002e16b43a04c09959e308c1a78c08980f30841a78c06a76b34dcabc8d70a75b0c5c957452f95ee35f46b8852f17894ea65b58535185927463eb89d0a72f00641f2471b8f5e1c021eec71b07b94e1e2908523094a47126e8c3191ba134b62308d2d0d412d965b88b6506a22da2988c01100324c4413b52078b061634380509f8056427a637c42908b2579c63751b186be0d645dc4d2da68e0b6421293448e571864053842922161caa5cec62905a126ce72f89b3173a0e0c5dd4b5996b22c92625c7e31b6a4e1434f87410cd6429a607cc0f18520d446254aad955a34b48d84bab80224a424eec25f13ba481a4d9c37b07122eaa212d4e30b621184049931f084a0b6430493870cae3bcc31089b31b393f465578abc9cff421439690889b3b0b646ce8d0d0706350a3a6c74d20f1397e1c3838d07023462421c2892715140673882dd1d89117e7e382e121151096083867f05b21184304809329c6049c31780bd007e0b94421842508be0f9c7c49047053a140481d445f9fa2117c12e92728a0300b42cf8e7f20063a4c74793fb245a40fc26c904321f63a7472a898d000e0134025857910f606cc3fb88870a02104a212d31f024e26648208e5f207a10149fd9329231e129c81f90450a421094821538b8c82191c4d392b8a70f1f8404786a4a6ff1f843238a16a6e7167c2cd90589e1327047844f2381264de278ecf2319ea52ac58e4cf599ea3c729b2d223068d4d8e91192aea6af100c6b75351894252229a7c62d0b2d4d36116823b03894d1e23094bca55301f495453458b5645f299ec7d50f9636fa4eec17913b94cee49386529bd300f46f453338e3e277a925c7590eba2d521e6c39904860f34925532382e60092990c7b3264132b66568af306ae32f2919d2330e821c5414d4a0581962812990c62d24454c769e284caa62f249c3b0530d8fc21a7a982c7b701c12e9600c8ba4a607167c60652e78d82471211fc22d047e048a96cc7e1011e51ba4ccc7a913314b568be858329694b2e615829283cb4b043db81e4a58f15943c852c3894e185a95dcee304564aea960c121023608f295dd4290b161e4267ec22b19fa444295cd22304854ade8538740a5630e74182911300be497a78dc0d11e354a1e3ef8768a4c30d3c607525f8aca0a6292dc2430aca488c14c4a71893a289a531ca27094242b250aca71142a0d3c53152558c3a492e3ac8596a48f4bd438d8596a48b434c6b043dd87ba17628eec44f1a69338e67191dd1ab1284652f8a7706ae2842920c253142148e6274893b080942866dd85ea952b1cb48504a87950e113454a5237807e3d22917c14b238933d667a884ca4534a74a3b522789e21552912c5b12881488e38e87190b2d4886262921583ba1482313c627048548469858304a41718842cb4ba5803e06aa030c233047225645d28060a40b57742c2917ca3cb16c432b51dd86ae2c928ecc38d1655474e115823919fa07128e8c9a71eb5470e33a89b927c60b528dec22d047e04aa7f6c25b041d3f367f68fcca3671ec43e1869ea35f00b42cf93628e9f195c3a785969fdb425c8498fed08da42528d5c9fb0e81467e0dc81bf0479299e533838314f1461e396859d2bad45b649388af0cad455e2708404a2ab4c7c10e51538e4222ba89dcf391e6144ae20284d909f144960e68994a2330ff4093511786ee1d747a351159eb61ecc2ca5105815a1ddc16750fd816e50fa872c7e113ea1e2286fc5eb2715434e67483571655434668b83831ac142de3f089eb0d3d3fee27886169ff3118c1f490d09fe73a8c328433d84f20adc361833d124e165a7f8c32706613fbe2a88555098a506a7b5c3b10a993d7613889df0b2e1ecc3dd862c9eb71bcc7a8c7df0f110b261648f4784e246aa78dc2991406268c11e4f178b4656844674f138456084a782c7b30f521d02781c20b040a08f2780c4e926a13bde77b8389070e2f62761c1211d853bde6a8838d17613b9626c922c9dbb499c2314ecf9e2e0e1c1c48b729d930c740124ec3807a26946f48c2a9d7b16b4a624eb78b5a195c717c6470fc219a43bc8e2e9d5316fc74e4ea393f6158274ec59f1e353a562cf944f2be53a3627583e49cff013c2e093b49c8706ec0e1823c9367) (ReplayFast.packedGroup 6 0x42347f387952069281e9308ce885830b04a3748a795be52a45f54599a4ce46d4b0740878e2a26fa00bc3ff07f6100c6bf84f1010e005c89788a7290e0074775855506520cac51c40179afe100c1ff808704ea00e400b8f2323b6025c673805900ae06548008c03084a525c80440879afe100c1fd83ff07e200e42788017150609dc2f58599010e01f438b912f020e1c8c72b905f20ee3f0482885bf00620ef4442887d101623a42f38425003a1c5477589bf06520264a9584a30189021e0438d7f080600e454185eb1e46476c04b8ce7140e01640ca9311155a2b92800c039140e4edca554d5d982630741bf8c34984b1c7494a4ad19aba2b44a448c249abb462c6ae4ea3854240048028fd70f2a4042601c425180609ea72bd33529fa0d647be4c4794fe359c2288d82983f3f8424f907a8ccf324c3338c90982b50dc6aa93dc95bb2b7456f4c078f761ed436589d8980b412c7ee84a12075014e2c6805295972b2c602834f183d2c0660392d919c20d4c5904a3985562c0236fcc1518420dfc6214129a7321b7c3569030810f35fc04386f3002e0ffca60812913371cd439d89272a65021e1ff94c1225e395c094808700fa0fc42018d7f09e2544400b8f050bd61c5c2d882e9114e0ddc4cd81950cca28e42c8870f1d46311c1949576988f0cc419093c3188d266e6bf84032a220ba41ff94c10b62021c03e8017060e1c5400e93c313350c4e2cf86b70625531680582a12ad9402e7eb9005092e402aa60cd7f2a22339caf68059297b0654a43c425290d266e183899b137d28e617489ab0b2e187c3958a3929d545466b88a7d08a635ca51cca3922a2437c8204bd997462f641bf8bb09c7708b41074c399a6e33b41a78b2e94733df48a89334848328e461c8a391c760902a57c9d9088d52ae4dc8308a93b3ef40178fdea92f30c451b8453185d523e5e38bbd089a2f12a44c35d18914d869b089c2a41348245e3533b8b5a1dfc99d54838a6e2d7aa3dc48712f951d66ba8c2d0bc235caa39c55505554e4e2c195ea860f4e5402d939301ee0c1aa37c28f0b2d514e4d18342951f0d6c54754258b2250928edc01523b551468e394f50bc253aa95dcf2f0bae24ea00bc3ff002d483618b8372934b046c4d2509f8932427a29ec2db0a79266e079899a82eb096c0ba42fd85fa4aea720c4af1c811e5625087949aa716146a949e78e3e279a3acc75924194cf63e9933ca46f0b9c91b520585ce48125a6c6731699512e0ce9544a4eb1f5456346c788a249d21b7c6c706dd023604680830049159613c8564a683175412145038a4e140a344c7cd0d110b7e30982de84cb12649a041cf84ca073aa24c1db2b25247e330891ea4db1f4c936541189524f2a9dcca6d23ba34f200bd501002e5442893cd871a7a0dfc68f50b98c9227cc4d685d884f732dc13d8c1ca15735046a186d51a6d005ea80864900f63c8c20195d90072339c4fb88db147e1b9c00b502786be29da791c013224d2bae57590269ac735c46b1844f14f92c062518bbe92d742e467083551a9d118635f946e884b4544580407b9e4642ac8f5896b084a42ac06980cd00f611846f28b58a6f35044a24927aa68f350c29b8baca367545c3e78d6096b3268c1a34acf96b22b3a855d34700f625ac230912f2bb20d1a623c0251382266a03dc46100f646cca3d407b88c225ac6238425063201ea538c49314e242aa9a7cb71154e31061ae8b68959b3104610835d159946ce8d9944b084a19244b5864324464d3c6238a3f0d7e118400b534f884a1924321922307361a4c34b86990d8644bc4f985cd0691311e7918d7e95f30d6c1ac8af898470d6c1ac8b4096b32d641ac835f1ab12b3e6118c4706ba2b3a791cf232366538a671c5230bd237824b5c96b29c61094176934e929b2534671534f9e4625aa5adcb5b16694ace62092b3184125ae4b592529b77053411e4aaf86b22abc6dd52f5856e0a7c6eb4c07980e2b324b5c60512d52c0658e834d16014b661ac834d160928fe3f1874092d728fc4b54c1b97720d545c74a3f884a0bb451f937894032804a854b73a0060a848234a3f983628fa5b3cb7316cd30666088bff06a23062674cce9165536ee1ac8dbb163549869308ad498371f8c230947496e754741c5837d18352d9e5b98b6716d14a5e98f8376a42f0c741b8520d863e0dca705c78f1c1615328d9c2ed0849437e5578b3aa16b26b49a750ad8a66350a129c2531639404e2fc81f694c742b4531920d144d3f469dc8550921b052c4864db59b6a378a6ddc37d1fa136d6299853517952fbe3e795130add1096230842504be02445f4d297255252c407989dc884b1094304846128a61092554c6470fc226bc4d392f4884b4b6421246078c0e27f43f091b3270a36d486f82191b751096554921728a21094a4188650502409a55fcae719460d746414aa9a8e611845f495d9157e09e415b9483084a2fbc0498289050e52c409394e5017a0c6418b8c8f1552325456ec35d18f12aa656e8ae720262aa25f7c6a1157e2fbc0938ef321692fbe3508abf1de64a525f4cabf0d4209e415b8be9012652c4093931f1de61ccc14d4be99de60a5255fd49f290651442128abf17de1094a28835d17d1520e30284610d42520647193c0a8f7181435054778fc651d69fe86a490871f8413c82b71085491e9238242a8e7)) (q (ReplayFast.packedGroup 6 0x4132aabcc8319460d446315547882e1532a80c317240537964d3878893d718246f246a38fc227ac35151239f7641040868f889bcb0c1c6f2954724a537962d5827700260c1c9508d6f22463794adb86970d264d34a8d925324064a6418b87b324460fbca80861f1e821caa6f2c3071bca553694c9252aa9705dc9285547a5321c642e489f31bc954f69119298a72f05dc777525181ae033c4ddc99f239d02c605889ba8a5314a46b851d9a3b2552c55851d9870e476285cc72d0b3a427a6a7c01525cd282e20d93968fcf1f9c5054cff99fe0d3c6a750a186ae0d74670491b89b6246a7c0c9ad0d450c1ea9e8f810fc64284b1887150e821afc183925127820fa485c52519f0254f485096310fc61c543a086bf0b6a2a72183d6310fc61c543a086bf189647f42d689ad0b2e0c1c77950a1aa7a0abca434e9f8cd619b485042e591a621141724c6787124942576caed18ce322267bcd4319ee0d3c59d4a0d9d3e283262ecc79069e31725adcb5b1a79544e1c48c6095cf551c57341938f9e544c0c9554b87122af257ecafd06b20d4c6684afd961e0d3457e55499aaa152aaa3cc83069e318a74fce9f149555062438329144d54f63028f80aa77412c824876b208954de801829f1f113e067c082af1afd4c2e7d8810d1fc10f3631083cd26153e063048d7e988b02e46224de79bce48d251aca3514360e2c5214f738c124d125dcc0c11097212c5c78ab106ae2ee27b6cf6d1f020b6c7b954058c265012a9ac0b308454fa689a83bc98270d141a192230472187c9f44953985e30d45b589531825491611c93e89fff0e341c392449ee73dcc152829f1ffd54a65258a5706ba2832a8ec0b30479546e36187af06610ace15995792add0ace65b82b31a19545697892792341475e197878e94f312ec2aa4a6794ce0e2453c467d9a7a19f46c24c8b89f208a4a9e4a4d9922322c2278a4ca2af455c27c4c53ac3a4c246294a7994f20dec5354f419b3a3d02595c3830712343a27fc3bd09fe3a7258dcb1b16560e0c5874ec9a3ae3b241b946f98dd21be42cb550f8f6e036a9f7cbbf1a6e0df468e4acd959a4fbc590835f1a9d409e3d78dc88fcf1f9c1ac90269e47308c58f4ce982de158a082c105066d2f960219390934326845f24a0799d23c8c5035507841a037aa80c641135a4002a79d5e114814dde152845e95d32b9c9bb8ae8a523111c0809290a9d349dc63c54e78d0a15caa72c6cf0b2d538e9118348879b488c1e64fb580f6037a505ca0b14820d7451a4f6d9eda0a9414f8fb4a9931734a644b1b87120dec58d54d1a4460d12a60d05920760b847de54bd805a01c29cac5b522f94c8e3c08242a64316a430652d58fbe1952927d24f1a7d0c2e119830aa28b052419346e380de093c8a246dd8dc615dc36e45b98b72058a950c04304ed060e0c19322a3c7170436c4edb93b23b6a581c44d1605462e319868a9f43198c9374eff81ee50a26edd1e3186136864ec8440975312e42aa4ba786e60dd41638dda86272d9c5d38ba90bc20c4a6a8d5031b790c4e1898d17070a3582695d5351bb60dc2688cd251a860df45e54aa5954a2f646a883851a212ea65b38ba70bc22ea2552cbd907160df46954aa194da114469a43af924e0eba548caa515222a842288da0952311342298a9096f72dec0e68c70969f169c2f98ff2918711344af47939f42083a189cba917710c1e3bf87792001047679d8d371ae23bfc68e409784622d3a00bc403002d01f60ee8522802f0fec00b8097023204746bf8723006a1e4c06a84f10626025c00b8793019a00d403e8d7f010e13c406a8119023a0c1c8f589b1222a155458088c302963a64715900b893a3ae2461c5552ada402cab582a123151e4e00b8097023204746bf8723006a4b54278879306270614ac29525066e3acc15b8e991d7e0c4c74547939afe13c496a8097002e046408e811f060e00d427583f1150609dca5585eb0b0e1e4c38b922f12fa09dc2c288c3264245acb18801d062e1cac77b8b7895973024950844d15954c860708ba526094b566bf8097002e046408e807d006a032c96a8a83191e52ac0a494c0a5ab05bc01252ad8d0a3fa204bc307002e00d404b8059297a35fa926d175064d0c1e6bf8017006a016c04b8119023a49344d887bd05ce0c1a926cd7f290e005c01a805b012e046408e93950e2a1ef401280ad0f6e0cec54192d50bd64a026dfc7bb2641369695684f8954b2a946df844f1b4936ee019924c829305246dd54cd80f6195299dd33b0ca95306541833094e30e6c46d4a63a47a13e2513ca63144e127c53854ab8f7e1ec43a046518b5a249c3bc8650851f0a3c332441d8c461072486cfdf091e3f8a28bc517121952a61c59578a93b188c21154898fbe1d02313cb1f164e113459246238c46189a623cbd5144a114c5e94a7b94f6311aa37c2ab0a1225f29d4c509090935a6a4e803300623ec253dca7b1502113c6b4531184ba48fa96cc97d16011da63b4925ea5af110c220929d045608e4aad52b9a88224aa94acf53296d49865098b3708a62cd28fec39b0e2a249a8edc64d2355462e9d48c08a25f1e7496b50118fbe1e2a800c39b257137be5018dee9e470d641a68b0c9df727ec2ca4c45988a3052751cd55286d395e32292231805339e8fe8efa9807023c4574a398a8e085a3cacea320ae) (q (ReplayFast.packedGroup 6 0x2a363968a8c97eb163438c94b497af25644dc911297ab0ca45c2c4f92262236a5a5c2691afd24c649890408ac709e415b85629583096c60791fb029e29e60458a5f8102009249ec3ef055d1efe3d587be916f13e41eb8da48ba342a46f140ff85da16c4134862f04e629e419885d101fe289427985551b2103fea1280ff063224f22e8ca7904e60bb4134862f0c8a22dc2e88a25904e2b022e8c3310b6218bc27984ed0c2e121c4be8c730736488ca9e94611aea09e44d595030ba222bc2518c47170a289476c8bd4916f29e4198827305d216c41349267116e2d2c2318a7b17ae236c18c831b14bd2f5e19884f309da185c243907b208241dc4be872d1a512f4e8dc8326969747fc029892a94f309cc17482ed0b6209a4317832917a650948ca864f2786187488d95bd14f22d2c0bd84ed26fa14bc842945120892f4e194827305d20bb42d882690c5e56f45e98b4b84c2209c00b8b4b15832b3c56887e708a63e849bd88d712061a2c56085e115f32be465e4ac195822fec1ae8bf49697308476e91ff169610125e9c3290c8a16c4134936324a51fbe14f87ee94d718348ff85c9068a236a52fc64d127b26e49b0408381060a1c0d2893c945b49541bb43e197262f5c1a88bb085170f841458066943f06744f4d22313d10d561ad835514bd2446aaf8a1f14d60df45164491a12e42648499095092213f44884aa1954234fa33bc3d90cee1102296c52d17a502ee0ea80baa97f45d4a5f4d539f6e410207fc64f117e50946a980ff193555ee407960f2af5307e60f90749a571d6469582910b2d478e2228f2f23c5407607e89d910753ede83d876f20e911b67ec901d1f6e40842369022abcb3e540868fc49bd737ac28e829103b93db6a2e81d91ed9578614189c2abbb50949e195d79b4229eaaadd55b0891573607e8446ab6f07741e655b181fa155c22155aba80e155a049c0932b4b024400b46e98efe1ba2953c92b254e0c0aad0c4af27954b5e9ee92d69e27111c5e18f12ab3f27e4549559dabee4f72acbc52f20e916e62dc8074ab2b1e743c6500389424142181c959060515a69e18c428a6314c42b447f582fa1fd26a5cf89208e400c1518d4aa557414c82d849120a94a8eaf192aa916f22dc9515593a4ce50dcb075571aad6124cab84c3d9e7230f4798558398061e0c3df5567917e118c6218101052d5066aa093cca6b31de43bf86eb2a9933a613c82b719d148264be8c2ca3c7110c22081011f593db68e5945d0b1a3782784c4d9090d36ae1da8f6c9b23128c9044ce7a0963f74823903b2056167467383be869750641a54d4ba08e3e2481d91e32005310e9ac8462987f152410b4a93846608ac10749119b222a4c6a589111b5530f60b8817f1e113086182892b06061eec3da8959028a559a5b6cc43187a30fc51d8c212b5e2db2abec95922253e16059943e9dbb3e1476e557b9e5e0a4c689805f0891550e5b0853715754cf6aa18a6c9dab4cf43e787d91b8103f607e8ed4aaef111c07e9262aadf05243e05209a4122daa412c7ab104955362b28db8aa830824101823c9caf0e6c3268e56aa0322fc9e183cca89b2ca45b0838b15754fce3679180a7d319349f2c9a70f15149e69e85271a750d2e4d1834aa1931b048e54d4da1923532854cb6b0a7230d26a6d0a9092242c25e9cd4d17a60e2c6d852e5a8aa0bfc1b983710d8a4b925eec5e10d152f6e2f091648adb076428e452d9a5e51542b68bdd0a5a2f6a185c75906e226e418553cd80225792904d2091706288c5e3930717891ba637487790b9e36e23dfc7b30f761efc92348ad8c3e22b2691cd2327894c561ad8abaa5eb0c5c9d687b306e536de69e8db7178948363ae920ca56709e415b820b040a30ac9284f23937a473a611cc231a8e0d7c79152518416081449649eba7d218e21e6c4c50a450c1e18384f7060e0f34aa589ea981f494477749eb981e0f344f5830702ee3bbc97a864725654bd660789eb216d4ace157917c981f0f341838177060e0f3460791e09fe330bca268c2c981f0f341838177181e0c1c1e6934d04b6479c6b7819f222227ac27988e327f248bc157897d18e5303e4f582af181e0c1c9cb83cc981f0c1c1e6825b041a08146b7934d239e44440cf819909e6152cab7845b181e45f49ca85871fe12d965cc8b6498e725ac95943cd93d60abc1e64c1ba7ca31cc5d643cd860e0f3460d86470c82560a901c0190985303ea2a93150d4e303a7b6c2571441306e4f590b70799303e0f18d55063a4f324cac32f23ce10f21e6c3cd13d60abc183957b0c861924ac143cd93d60abc183807b27e6112c1e6899525324e143179500932b2684ac99595132a303a1e6d3f313d60c1cabe92f509da13cc2aa95770d361a547798c1b0b621c6c90183cd062e5504a9b8f6d16f14fce4f582af060e5764aa64c1b855e2e645f284a29733306c1ad834d1731356e6ad93f2ab2b3b3c4d05593934253cc0608b64ab1f30746178c3516d630b41c59218ab1b29fc0608bc4ab170e2c93b4d5bab16356c1c68bb4ab170e241c38bdc9fef095c7fb55859b6a580c6c35583aa7a494aa80d2532a02254aabed57b13d60abc8f5557b860e27acabbc2af270a5532abac351171926565b294f326ea0ed47fb8221132955be35089eb87fa27aa57fc7d515fe1f54398554baa964e5aaacd0050b8a) (ReplayFast.packedGroup 6 0x4ff43ba8cbd08960d2c3a186cd0c5e0cac8f58217012e1e4c2928347048a064c5038bef18110d2e2aa87430b5a1b3431782e9065647ac1398bd906961d8429686690a2636d469e8765160d2f6669594868a5b15541a586691b6a378c29689388cd3209c82284a31a5e2abc5f78bba80c30c1c13c82b70b5a1c049038d8f0cd22ea420282e904e601849344ab584d213cc41bc4f11afd1d5ead08152875f481c9e583cc82f30ebc0bc864b0185192614a8d13106e4d020bccab502f2100c1ff899907f6190c1748dd323d609cc00b84f309da07040408ac106623b242aa8487144e17466f18aa5208905e655a81790bde27cc34983ef0d2e09cc3218dd323d60ba432485d12446400418d8757296a1d944f7899c8ba30fe4a64830682f30ebc55a86431ba605e4929434b8aaa17445ec417984e60ba455a86430c92488c0bc83171a560d2a5b6c51f1bf6146c05b8e5d084105e61d78ab50c92190c0bc8dd323d62db46f7c4f31afd2f665b3904496db2db42aa861717b20aac6f14bd9894641141558bd896db0ca4148d13126c613e20bccab50c92190c911839b1ba647ac17483af02f2060427495531dba025c8c783492576101434d86952002546c3b04179a8961924321922304e6374c8f582e90c2e05e4194831b06320c1c4f982910bae00945b684f882f3512c32486431ba647ac0bc4bb184861764262456382d6158a5b6c217012e4f9c4cd4ab5875e030a365d07d092a42221d7c4f1075e37bc3228f330be627fc32684eb09ee0fe4365833128da0c6c78446cb8fbe4fa4326864513f6010c19486cb1ef6487425843af875e3b7c19884eb090e3b8c13491eb09ee1cfc30b8a268e7f085c5b684a317620d6455a43af9dc61cfc1d7873f04d213dc27582e90652526c00b8405257658c4a43473f9dc63b7c13491eb0b62010c27b873f11524f3404394868e7f0ff42f590dd0ad10ebe39b873f07de169c1d795dd1d593b7e7718ede9e13182c27b92d89dc71924321860513f628fa76fc54b28623b8c76f85a72a0213ac7804edf9dc63b7c2aa854b1e0a13aca168f01890e0cc2771c5552862152c45f94251dbe3b8c2d384eb19c53b8e78284eb0bd250b276fc5b12785244686f806f12213b762a295528327281c0c98ce5960e33926f7cf051c5e40425d4c4051e5e0c1a4cdca930175041645481050309228610b90dd02de37ba3adc99b27fd053e3c285ad278622845d4854b117e50c4a12875b124e4e1c671822d029d38be322878323b5341e1cd8d0699f3190471747338e66436a52aca5519f12a361508a8c8cf34f64ad5428f8cf20a3a485c2dd12153b66080931a9d871f44acc4deb81aa4c4217ec23305f90c0631283009a9b097478d41918fb20642671c4c519c5079609081e49a533b8c761488f8752223a683c7e1271532f69e086a099171c5495b4c21a38653ba164c2c9222d25063af8940974f341c9ba4a87a6fe1a82293c5271a6d29e66a6908483ab083c0a78eef03aa29e2268c31f174d0c866d08443064203f221dc4d108762a1a5d2cf6d0b0e472a5d1c865152f3ffc4254a5586ba2a5a527c3db2b9926ae4d5904088a329545278a5308a2326257bc4ab1e1126ae7e082db203d1d96911876489230dec5d1446d8612484411991c88877114c76f417f929a283c229811682e305fc0b8802483bb084c0e981d9091505e69b291310462322a07fd23b2a61030e07f80c317ca05e407f865503ba030c94a84ed09e64e4c879862f0b6226ac41f951123d6194ca4889a70022005430f8c21238a10ec41d897d1ae251d46b98a9322a22bdc935417981fe030c5f281dd07fe03fc2d886532922187c6b78c428187077427684f301fe1954879809508da12440bb817902da56f42d883292b0e5244a2091690c3e2e9406183ef0552311e45b872a892319549c990f30c5e0cc46b791e70b62561c30b8487292251044d3861f222e148c41d8a7b188e153451393ef0921311e777944b0a7911b62318c4702f205b407e846c988f02546b7846d8b62561ca48861f1885077623680ff03ba2f9245bcc1b2995077623680ff2b0e187c2d8944104de0ca432a88b701be07744128f1d0ecb49141a341dd9ef612ec3b293cd03ba0ec245bc329030213e48988f1c8b73564c6aa85988a7b504c06f9301064d11b66bf829d01fe16c4329861f21e611b470a83fd07de0fe46d08a7b1f22417c7f0907b20a200ac5e784a1230a087a236c0ff0b62194c30f9441066243cc45b8617231e129c1fd83e707ea12346d08a7b0b72037c7e68f1d062e2dfc7e7846d1fc241ac8399075005e14f22dcc617091a0a740f38f9120be3f84028802b036216e245bc0ff0b62194c30f86550ec643cc45b83ff07e2368453d94c6981f1cb45be48b781fe0cc445b8f1d04de16c4329861f29224e4c879865507360c645d2846314f6101460784df09d248f426c88af1bd6565a607cc21050e0aba5d2d01d01fa310a45bc0ff0caa16c4a2093010ca6187ca48833121e622dc19393c503a6504cb24820f042e2a4c27c822d115e310c26f8404916f16c4329861f0caa4b84a209301292243cc1cd8319181e13e46d288b70e3e0fa453d88af183e0472456c8ad174a498a610c463234d0c061809428915b22b4a8e9262981f152478040ff81fe2d2c12d954b02ee00e404082ed1535)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc877835f1a8d0c2e2d8830b29a64842185d195008e010c01c85b1060e0db41858331288a1bac4dc846c86db46540238039060e010c2d891a706560c7c495944506da404406151a7a34e0c7c95c51a786160cc43c29444a32b16c49538621232a19c432951958b624a9c31093911b2e076c71791c91ba513462d891eb007e469c8ca82eb0c4202b43aa84d12c960372268c283050a13442cb51a7807e16c48d38e270caa01ec06e51a78ce252928cac03f0b62589ca0994d32af9463e34c94b6a30b4bd499882b104f20bd24c1c281130625fc67e808912b1454e320864713d11d2e340874a9917492c645514b8faa1f3c65451178c3e4ec287cc091253e43b600b8126a197024400b812a9ea327040954993812201ec99a835929f924264ff8f508577184c15d4253932624249b5425184a634f41288b3484a709641294b57812201ec5ab436b81260daa859d0f9022142c615482ad060d2a265448d22a15f0ba49124d8f9e821e9a2dcc2331b1d112622485b91829376e6ed8beaa15b52b427c50a9955a2b7284ecfa520b1339e673903b00663f7284ccc7b089a32125f0c073237e507a5d0c7ab17c12d465a88ba10335097e16982cf0c5243b210ac25d042a05bc0be825ea12f4144835907b1fc241e43088f1a9db7194c30f8edaa11343cc1934fff870e53f256ecadd19293bde12e928b041d2b760488adc9dbb12dc2024e69895a0f1a717c01f063a130a6c4cd8d0c663622687c07b043a152432a4ba1889a2dde5bb8d0f17420dec5d74d0f87020e1c6874b1786d22c5a574c09100f62ba26b5c4dd245d30963b78e11211d2fa6843876d211127b6a278c8893bb00a40178f74927316842cd908c84ff170413f43b1915e153426d83b08157452c2f34091812202aa2c0d3692a91097e4e09540815702ac0bb825f015639a40e24511a1e64e4c8a94313868630949574123846654b4ad640ab8122048c8de8123056e09e427b8091015601ec1fe934d055e08fc176832f0b01048eab180ab0626048c0698091019a267c12f92a913b90c4ea21812381562fa427b809109e6097c03d83fd08ba048c06680d30236267c4f6823d05da0b9c197832904ea14443c78d6b22d645ec28a911b0626411449c8de28a2315342888d6b9dba494a091c09102452fa613480aa932f41dc150900888470cd45ff40b7886a02dc211899694f31e147174313862629e45524bd3813e56d2055c09101550f867ee9043092e40ea055c4f704be2fa4091811b07c200fc12f80e1015635ac9294b6d807e4c122c0c7b10f721e245b643e184be2fa41fe825f17d2048c01f80e1015e02b412f82af04f20adc98281b9033a08c41fa811b089613b4279827117a60cac2c083710762153429783e12ad63ffa1f0c7a72ad60f825e9c03f01c202bc12f8279056e4c1411884f317a60cc424383b10a9a289c6464bd3807e0384057825f04f20adc982819d04622dbc279807b0662121c5e983b112fa15343c78ef70f4f410c822903b0f4e40fa091c25f024603d4079917113b942566768d7506a234da849c065004941f69db918d13b1409e8fa93b4a01702dc2104c6d84f20adc88891e70f2114666da8c90884714642114b7798f62ddc1be8c6c9fff2de47ff5001934e40427ffcc9f2af231f27e7c38706f655d21f0d3ed070e0f827e6c7bf09cd2ad655a8f989edb432c7b690b10b4242ba7b6c59b0b3a42ca799c7b126593c6e2d0863d226a44b2677d4bd005a33ba784c03f01c13b8e98e83309dbf0d0c1a385d524ad1fc62d287f08ca31ecc3d486509dbb36fc9574ec98caa4e4c9f24ead936245c25e9c65521e651045e94d918f721e225b6c3991d220c4c75f49819362048a3b0c9810ec1093e4c08b6d049e29ca6c7c23902a603f2697d0452112421c819890b204532067ca908720aa3f1416f902293eb27d46964c7f815e00fc06e4c69807e036a5ecc52b20892db64c0876116492c1e4888b66956b3e0c7c48f9b12163e1a527c785018528967df8fc71d523ef24c7c0df041638ca4a9c281269523fe30f84408f2731fc62d8c81010a31a23b2cd37215a34f23b0c25724811cfe24d848f21051a5e4cc878a8cd33e2c0868fbc83bb0774265417b82f605dc2aa464380c219522b4c0110036293a296c3a70752427219cc98f163d05e627984f70e01018619c84f702f2018419c856904d214b22b4c77f0ef219142d693632a7a1afcaa6452d80c205e43c282ed065e085c2518b648a27159414d433984d201840bc86450b5a1bcc9ac832b29a2236a182d03b1fba1274822418d954a0c4cab64061860a05e430b832f00c1053e0c6833880c30c14030817905da09a49ff875b09ee13ac39a873b029e3a64715900b0e7d0c1613482ed02f212e4aa984f3002e0c1426084bd0dda1bdc03085ad117e465490592391b210c16176826909e605e437b84b90dda01842d695530a2618bc45f955124160c14512451382f201842d69551278615a423181032acd01860bc8ab500c2182430286970d26409c30b839d073623fc1a5c403060d018613480608327185c183406182f20cbc0bc8ab50c2e064c2d684f70e02518435d93cb240e190c31780610386022c8ea82e923d607543ac855516da14ac4a98b732ad62a920c9c179065e005c1838279056e2ad432181790b5a01843f189fb0dce) (ReplayFast.packedGroup 6 0x592c6118bf8927b09a4326864509e2024404991eb22e2538c46d49099212024c49e490981260fa456d47a18c3e43c23a5c149067637fc01247099bba46e2313c62706b20d7c68b462796320d6c58745dda83a488a218c09100f6189a160c31b17e909ee4c98f7c83ef169c03092a10c12182c061408584f610c43a5837d0bba2c740488a6d010a386468885050f1e14940fb94f51eca51441608cb70cc651ac69e42c18f421c24218874b06fa02147b285dd163a22dc9a5926724a6518416047a188621d2c1be808503ee3d94a2885dd163a0244a7a827b1c323444282878f0a4a29b469a8b131a791c2613a88b683ef3864688850504f607dc13d84310e960df404291c71c3227d4688450588621d2c1be85dd163a02445368085238e386468888b70dfa4fbc38489091b6e14144aa9275229a1c0c3d088d1196e497494c4909916e09a4a7a86cd08621d2c1be85dd163a02445368085238e51448634709921210c43a5837d010a471c73a870912ab386468886fd27de1b34218874b06fa02148e388b71b6e141490085db2b212426218874b06fa02148e38e750e12386468886fd27de1b3445b89fb240234f213dc4310e960df413d474b8bba2c4404888b71c3234443a591c700c2227a3a5c955116e1c8c3a589fb121125563a594f50bba2c440488a6908a636da484cd0d0bba2c440488a690e9653d4218824b136e26d470c8c1b09e636dc9f7853519965624935865d0cbe1b4436b913e8e97242470c8d11116e192c3a591c71a1a182487049099c32344445b864b13c24c323a5c74b288d177645b82690bba06b46bf45dd8bba021244fc6f312124452218c4311446024455985dd175910c65d684311c32344445b889f13e22f2244fc8b7175a09a4870474b8de6404a346c5f5222910c6a7a8e191a2222dc346843117891a36083806109e234122eec8b706b2425a218d1c722060d4473a835d1566024451182590fae2e7c4aa89570722386460d83f311a2235c48184ed17821c1c2188bbd0bba198c4a98b828bbb114c2ac87d707221a347a7859b0bba1d2a218c3f311ae240c468889f08a61564330895f08623d3c2cd83cb0e95440e8e390e186b653aa682c6f30fbe382a4fac50513e927ee134945084f722dc0308091010a3d946bf40859c32344445b86f31b6e02147ad90110c9a19144fd80611cae300c1ce82b704d209ea042ce191a221d4c8818e191a221d4c69d8d0d09e227fc27593ef003a34e40428e7493e31f7c379864b13c247e42fc869e8a0b386468888b70a0a192c3f089e113e1141645b82690e4614142a1c0911afd141687086cd0e465144a7a8db7175a093468681cd138e27242258e191a2222dc60d8a6d00c21e3c29285fd28d63414468879d0cba197c2d088c5227e1ab4368850527de150c69d50e18e465144a7a90e10122431c53650e18e4635fa863d5891b6d425e13494ea9ecb09a445b4e199c32549c5d64e198716386230dc78509723af44718ef30c364fe4799c5ad0e9e1dd26a7d57728ad12b673484ad1a9d3cc613193b906b6392a3a7c61d0e9d3c4e04881bf0372543a607c76d181d3c4625591ca885f507c9689427274610bc9fa4459ab761162778c71529110c8e13a8273057e0c8c1604ed580f601824f5c5a313d5202604e90ff101223dc8d480c9070a502a71dcc2b2b45384e3a383852525108623182190841379604f8e8125fa4bb26e8c2a7002d364653d8a709a8f0fc41574c3f8ea24b125b0c0d524a12c7e93c919a939709a403389cb222a35fa53ac49d1b75272e0308093163d0fde53a806101aa2d84a4289cb1b4e0fdc79c4b6194ea018406a8a93187e4e9ca854a7596c2351c2d984bd14e9351e6a38c3f0c2d355e4dc950c9a8f13245b04d458f1e55048708d9096c355a430b469d8fc21a72300d479261917d63ef85f50c023792089c1132c3a093a593d33d1a792aee0128287064d29ce0b58ef08bf7198c665406784d2019a1f5c0932231019e03380d500c217ec19783ea94d73c4c8b545fb8bf60fe403380d501ae0fac53585a9019e1d8c39e83fd1ea652543068abb08060fbc4c58a73042608ac223916b14f60b64538d05120f23f8483580331e2129ae799820d0de629c4201934c8b971eacb1143eb80ce1e3c10685fb01aa24248af8f5322c651e41fc82d90ec60ff41f7844114f6425a033c5ab00ce1524aa94067880629ac04b91cf14d617ec03385cb0c1a47441f58b2696a708d471d4b279dee0182033ca6b012e28e42fd827316c20cac17f80670c1a17248034067812e2a4c10b8b5300ce280c7988061164d2d4e3ef85cd1eca47444d38b5300c21c3c6014b618bf62d848ff86f306612d8610b8097152617ec0338a9b045a0cc4592c7810ef61bcc367860c94d717ec1948177164a29ac593c9ff1eb52c960bb8017163f28040304abb8f021dec3d794e494eb035c1e345fb8bf617bc53a94cf0b2d29d633583fd218d120e39084831ba129ce11981d31c2529be68e837b1a6d232e13488da8e7f232c1df46cba5561cfc365414182824b02502ca0521cd1b8e34289ea8acf0eb42b3443f89d210fa236c29d06b62b4456783590fce2d84ad78aba86db2a841b68b251ab2355c6a286e314e50db676a856f11ae43dc481846d06da29bc53b926d14e911b65938b29163e19842f08f4e86db)) (q (ReplayFast.packedGroup 6 0x43b24fac257259a044a087c7db021d12269a585d72539052e9ea85090b22547c2448e1f029527c600390fa93c34ca417681210ca927568b08ad89223024c03040a5813e00a408680a52359242e08691ba8d2f1bf427987e10c8e13c430486970d4a266450b95d929761294a9f8f1c8d2f13cc34b84f10d2a0ffc18388431e391a5e25e84b707ea1f8430486969153004c05795b68f4f42440af4777a80638aa370c2330456084233ad131067a48f2052c8870fd2014421480a507a518d635e8d6a8adb19647e6420784ce50020fbd22d068900ee0ff80df0402083419481ff065e00ec6e382a9040e07dc3c7856c840f05bc103820101c200f44fc86750c6a0c0a36fd53b184a2fa22b6c777220a15b47a08c9719924bdc692456d8eee3d04a9d403b807a00ec0ff80dc8a5306941a1403b81c207fc1978329041a080410381810dc200ec30b87b7015e02a43bb91050a520abc8f592a10f1e161c6b5856d0d961e9c36f890b054a2ad2294c6e103fe03841978329041a08041038177030200ec45486170f6e02bc0549105122216349c98d6b0f1e15b429449118dc2006448781ff01c20cbc194820d0402081c0bb8181007622a430b80af220a00f4910829b22622e9427c90010caa14a2454c61700321ddc18388a9121f160c13882969153006430b830712221edc8be88a90896243a488c7e32465243e27c84dd0d960472454d0a522ad00ee10081ff06521b843bb910502de05dc103820d065e03841ff803b054e18542ab827112220fc448788a90e552446aec90a5068a3c72487c0c325aa3b22454c78f1e8111465508a91071211423dccb1b28411b860ff820701c208044fc823d02de06041068329065e00f4268878f0cea18d4012962d2afa02bc3da85210dc21374a2e46e18c2e363a33acc2b259e3a1c6cb45298d9614a469741ff84d207fa2b1d04520660d9c811436d8cea30fa0ffc03d05ce09d419489d513f627d43dc8017065e158c17681ff06da1b8486f8b6712220d647c38f8306ce3462370c2ed065e1ee419489d5007a27d43c785cb16b21b4e25d88a886db27d416c836d002e00f405e95e3030a4f344bf808723fe1b4a1b6d04b2092168481586af202e1234370890f11ee502a0ffc03d065227544fa87b903fe1c545ac84f1115107fe01e82e704ea0ca44ea89fb13ea1ee4197856305da2b443f38763017a0554567845306da2d9c0ff934e88db31045b8436d959e1d843b1846d13e22784933852506d927ee88d8d2b266127d601e80cf19d2514a4f8cacf15a21f9c3b180bd13c211b42928d950e4a01bc57949e193c2123495149e1802e2ad46978e11160e41224eac7b9290d242e81a908b204a242c84649b79f060a9481247b981c200f40bb8f128da73e24823904b054a1cb46248c271482435c3ed8ed125062fec9338c3a8ac71b4c070803d186e1ee42b183068f7316dca0745638ac63c4a369c6d304d2005c0c08ce903251b4e19482e705da0cbc13a82691696312c36987e3002e00f47bd83f913aa0c1ca6487b91c4e581a3dccdbf16b103861978ecb18ea03840928e99092a1ee429280bd056a26dc15b839907360e747458e911ce23acc1b38d9f01220cd46558cd719aa365452e40e18f72083405e8125056a00f463a89e11d163a44738890b1d8a0bb407080df003e024425d818493c30cbc76547b99d7202f409282b5065e1ee43d8878b18ea0adc1cc839b1d963a2c7388e91066a0d9c3b78cda936f1f0c3d889b70d4a278415b827925d527863e187b1136e47ac34f49b7856e09e44dac40307f20c1a4c9c2b707320e6c7458e91066a529c600474996fe3a42187c749061e4ce24afc1f514e9085689d8f3922e208524abc0f7219505860b08fe0916f096c91f91fb01ae267a180c4410602110a399c48720e513f61c491ec867713c40488d7f052a209403d9393067616c4194826f09fa269c39988b7242a1a446f993c4916f13a4a2d473387ea132a27ec07b22b50cee0498121024d0b9627e937882430484176895709e20a54049931f09a239848dc85b129720abc13794b1237a209405e862f012201ec9c990f30e663b2449e829b0f9226fc065882715de53eca7e88b724fd0486176895709e202f414a862f012601ec225845d023604849c990f327f616c48f5826f28823b244d382af1e6a1f243d8833b066237a40c0927105ca066c823904520961cb454542e595ba02444138571116e0b9219dc149228a2aec19d87b692af255c1f5c2ed07d5255e1f783fd052a257c3d5807b22ba169ca20895701260fe498f94b123720aa41a48ee30302311a4afc5a700f60a54764495780f6257a484c5a50dc11446048807b13690a5614a85a7121201ec27882e9855247fa14ac77d0f0624242b2851105d209a472b9627052914462a4878309e2242413c82b70efa159403d84e90b62510432994910a220ccc19e911b12ad25562d8893d80f63b6a484c07b127a24242a48525012602444aa858f1c620abca20949122ba58ec4c989b5a66a21e6a7e835d10f1264e04989b7136a066c4c949b7873246e4113823116da3ce24dac5db012218bc03d926b022e264c58a88b693270ff4820495f89e24a524aac909127a25524abc48d096e12ec45b8ce692ab1524048882700f64e4c317809309e2460476e844b08ba2b3c568895f1f42) (q (ReplayFast.packedGroup 6 0x3dc01f89c1056a03d408c80f9023603cc11c890f04ee0aa40b9828928c64ccc56d83e5096610120b9c23505b200fc07b80f50456270415a890f04ee0aa40ed8119023608cc9ef8173065e08ec88a89b3291a10120b9c2b705b200fc4e08091066205bc0b994da856f08d416c803f01ee03d44e082b5121e09dc154811901e60cac70d815106320adc11d82dd12721c8c7c190292042427c7ec42b79f32422c847908121723fa215ac233220a0c6417e4235807e0b6411a95b90232163c01f89c112fe08ee0488f1c846b0adc08c811b046a0b6401f89c112fe08cc07980f901ea08ec13b82af0b1e0fbc2ed80f7012201ec0b781732bea0dc442582b5022e49cc3958b7728e2066a15bc235066108fe11f90a1160a0d44590423f99fe2d2211dc0910b0616dc13885ab080a0f9427588da846b00fc4e0815101e603d470d82d90656046408d823504764d14305897f07f225f411f9094856b0b6493982d90e564fb47e78b7e847f00fc16c832b01e603d470d89c102a208d408d8119047608e41158e0907f203dc16780f90996032416c93050a8a15248bd8d9d0e5508ee1579326846b00fc4e0815101e603d470d82d90656046407c809107de0abc41f917d12fa160c1f2897f09d22c02116c6712281083e06487850eb5043e3968fea81c3295419c8b408193038475f83f9019103860708e8b0656038474583291c564f1c75982b705421704765872d0d5a12640f740e1821e0cbc070410f841e0ada070c2b7066a043c070820fa30e3b2a087ce2b04760ada070d39b01930adc1cc822d046a0e6c74c80c9041e0ad47028e8b01c231d419a8e2b1ce2043c66b8ecb1d220d9c668826918b214041c38389171a336c3c28212821f08fc034820f1c0a31d473882b7056a3a2c19a80c90542176c3e187b107360e74ad291eb084630045f98a310d3e0d9c179810f181508fe1078e0501c238ac15b82b51d160cd4064823b8542176c13c823b045a0e6c1578dd7038a2b0a107c4b51d960cbc15b84b51d960cac1cf80bd01920a841168235041e08fc1348992896b3a6401880c90b3e0adc8c38a8d1d1623bc9e3832911061ddc1df439f81920adc16c84b51d960e7c8c383291d1512d605e82b7073208b411a839b06560cbc745820f1d222e7c19a8b8f06f62e321cfc0bd0192176c1cc822d046a3b2ca55872d041e1d2211fc0bd045a08d467440c9847e3a6415b839907360e747488e7127ba3a9406492db277a0b441678ec51c0a164400f83271d160cd417083990736316462d837d06fe3792064c39d07324f747528e911d320adc16c839f01c23814018809f1782079c06488071016214444388fb065239347458ec5066a1844ada919324f613ec76584b51d650e7e7488399010a2d4c06a923716a508fe1cc8b19047e3afc7488ec519963a44715823b045a38546eb81c503624efc1cf8af115be0adc1798e9107320b6c3cb8b1095e30e641ce8ad706f62bc2665c2ed199508fe58c832901c20adc1cc839b1d2238147458ec5047e0b6c1b3833500c2316258cc2b10c5e334c0708aad065e0ca47488ecb16323a2a674c20f16ea2e7e5cf8e2a99a738ac7488cd31d164f1c15a832b1d663b9c7654cd39d220adc1cc839b06ce0cd46694ce780fe02240124cdf8b3e49f266bc4a104f902ae027802d0b3e17040554423856e0e641cd82a10845335609a815e93d7184c4f54ccb96a60212624c77b0f021592623c5ad135a1dd2620c4d91ed130fe39682a5283d30ee07e8442986f3f240869078984f3f2408683fd20f130960f38be8983712846dd402789b2009a5fdc4a11f792fe675191b497eb35548b485508fe300cc25087f097d300fc173937097c312940a54027894a4ea400f802697af41ec0868fca90d300bc01580331ee10e3e434838e97830e640428e90974b1abc3f849f985da27e23f8c7f1043d2e7e0f88e9096e31f843c549e180f627824fcc9f900c12db603d8652969f01445f04b4ba36a18ac6aa922896331db42d08613281623cc8868851163120f61b3883c96331abca064b139fba0b747ec42fb8cc60bea499c7d312652c3e14f8fd6814b01440524b0784ea2f5a577d4fb00f629320a0c14128fd29ce2a4854705fd26963c085548283050c0a094068a2f08d428b43ad92ae495a103c3ad040d0a563c282948ec3168c89e452d81c22692268c2ed09a106660cc8a7283b7076c90b424f8ec2093a267cadd099d0eae1d5852c95bb01ec857425984b2209c0488daa8feb05dc3fa4adb84de3d720c8c257032113fe2cd84fe95b318145a74abb806a56c248dc91b25cd145e11385169523046c6944a7da3b24492161c2c305dd29be38a89de85a702c416944c3803e38bc8e484c294c7113466f423f812608fa282ca631522182c53a8609296e169ca2085db0c5e030c53e911b05520c2c2828a6e94fb2a44305860914c60cac06145058f0a446c30b8a7d0a0a276c3c2832f13160d0c78e4a7da0764114197849d1fb929be69b8d73191a330453e8a6f04aa3ff2531ca91055202443058a631e392a462d38a75152252dc94a94910c3a4a1c94a8ab589ee521a548ca750bde1a4c1fc8d070806484c1834a8b9afe0074a434a7584d219343228a751df6150c0304a7587d6018252ec6fd02410bd68b982f4942f276449b49fb9f2e043483b49f98122) (ReplayFast.packedGroup 6 0x2b7491b460d8062465a2c1c55f0aba56fa21fc20b040a18545aa43ad825a55e4927439d8b521cf430641dd84ba024414e801717a2280460580d1019620fc9a2939523d645f44d1839d0b06161c1d6811b1326265c56181d91bd226fc03286df055610fc0ee8d7698170a74048801704292f4604884249613024403d8bd1012201ec1ac834d1611300e3798c01904a16524e2c9c508752fce6969146873731b4183418dac1e063203fc08900fe0b4a1a5c3ef07f20e6c1a542c5a8c24bd416293ac97c305cc09546298c521dd25bcc25d262e39ec198814900492b8e630834f15c512465bc838709212f06121875308392ee6319878c976315942898597137218b2507c8651772283a5cfcfeb0e5a3f9a0a5c591295d0326064814a971b03246234b7f81922f825bbc0c9228918d6064863496e703246e6474b81921d2a10ac0c904292d860648f12895b03242564b5581922d82058c0c90161186e064861a964b03245924b5381923cca5a4c0c91c7510860648420940b032450243b181920ec25a0c0c91ad5263e064898e8eb703243ad410581920412595c0c9176122b606488ac8c9303243244b2181924fca374c0c90dd12c6606490c88feb03243fa4b0f81925062582c0c92b052bc6064954095b70324ab7491b8192246a56cc0c924a12b0e0648f0295770324a8d4aa981924b9a54dc0c92939052606481488ca3032432846238192188a544c0c918051076064841c8ed303243b44a5f81922b6252ac0c9267528c60648aa893db0324923471b81921c6a4dfc0c928d1079606481e4932f03246a6499381924b02497c0c9233d24b606492c6924f032492f48fb81924b2a457c0c919f11f1e0648eb68f8703247f947c1819230aa3dbc0c922d9173e06485ce8eeb03243ba47b1819224b23d7c0c9124d1e5e06488ae8f2b03243e0479181921eda360c0c90d811dde06487ae8e9303243c8419f8192067a367c0c90d9d1b0e06486c28c2b032430a42198192086233cc0c9234915860648560898f03242634409819210221c9c0c907250cde064833684870324121423d819208f2325c4532af117d6064925a8bb32cac693837b1a9117460eb843c83fb14dc1268e6522de07f2280c9b30a010e7e064825b0f6e0e7a185c2a7061514065ba8c7713d909ee03d827a819b12d406a80cd04e614042ab87151346582c5ac83290656489c2788617055617422abc2690122521a280c4b505da227a25ac2690a8512265878f7483ff0abc06a80d7019e07fc4dd8d7e88ff3e640d88fe8887703243e3406f963a01bc60e431d8c422b740308656828303240a0430381923ccc51f424b8492092c58e809114d90b5e37586fb0b2d0b4e064825b1c410b0eaf08d96837b1f8497c41b781921b3c2b282ae82f34734244862a829b027c3088c1681b30e7414e8017007203649a58091029a56e403083ff132e05b63508a7a829b0e741fd839d00720a7400b80d9010205343ca934b012205b4497847f09e60ffc21d899682db0e7401c829d002e0364040814d0f2a4d2c04894a102da00940a884f307fe53144cb86a1087505b60648017016a03ec721414d819206dc0de816d283602c418140d9873a0fec1ce829d002e13dc064814d05860a741ce8017038600e413b858503760b4c9c8809102f20c5c16b87b71c12036402b863682f305e40a682c3053a0e741948017007209dc2c29391063a4a642ee8f4116e511fe2468a8912f90c7614e839d002e4f144be84f318e50b5e55689a085870a741ce801702f207043ca414d819205e41ce8039053a005c0488501058600ec3ca808105ae070c0dd87b7125a053401242d7802e024401d83f1002e020455d84f309ee05444be897f18e50b0e14e839d002e2dcc01c82c3038202041cf808485870e7401c8179053a005c0e0879501220c740408061058600920c6d3dd2ab505e62da818d05ae0a741ce8179002d0b5e1ce83f1053a0e7400b8091007256e423f85b50656063437e806101020b5c280899709da575c9ee82ef0aae12d40cc8ec12afd14061ff839c896b567433c82ee85af0b5c1ce829d031a16d423f801701221ecc3da875d0b2e17641f683d914f6265a16bc29d073a005c01c82d70879063614e839d002e0cac5b980392b720cbc23f85910d761af437386ed0dd612d40c6932505af02046ee418d802e063412d91fb042e0b5c10782ee896b00e400b920506e6063412d91fb0332297a259c4ed090d11fe1ce8039053a005c04883ff0d4201849c84461819238ca211ca0329190e7e12d8a9a873b0e74152829f20190e767bf82a11f2d0c0694e862b06010e6e337929d25210e663ef801d0bea47f45aa42d381920b4a19cc64b0c010bf64e285ea856b01fc0448ddc8233032415a803f138208e411984610b6a03d408c80f701e608ac04895b9260a581425782fd2afe136c19c8701011e1dec99143398de6152a17ec0c9095e11fc28584f9010e1cec71b858e856f1d8c53842b5807e27040a280f7023608e41158091056a09a476f9486856b00fc4e0816f29ad08d683b85bf20bd05ce16c823505e600fc4e080f5023203e407b811b01e6041c15a817320823e2480b90d7056e4f7c81e840518de12cc81f42f385524d1215bd04721ae0a9401f890f063226fc8988dbf0e3a0f94259903d235e40ea0b9c2d9046a)))) (q (q (ReplayFast.packedGroup 6 0x8cc068839501aa10344e0876315ba3bfc9d286a702e616149b48145043a15248678a70881f0974049812a881b09741b5439584ba0dac12e90f901a2035403d809315de04ac98f8173138205bcb028d0f0f0a48c4866833114e625f2185c30b2a21047e0018197072a235446888bd0fee50ac85d40c98192047c3728779171910060ec928d0a4615147b443ed89523da208fced5019216b43f187350f5e195a064c0c907ea047a0b4c7411e0a1c54926411f823e17ac0b4411f8d2610ec2f685a71daa1d3a064c7e300f616c417684d123d6429485887411e0a1c5486d8513004501e62548c40800725dc00183e91d41001630f8b6d2511000e0028eb5082a3a6c08f80030b3e4f5c3f4887b2bde0cbc7164003823e25dc03c888b0fd2225c43d800307fa0cbc7274003823e12a42af855b006657bc1dd8575093a10341fe80031e7a03247af41f380c2186a01ec4bd16b90016002811f07ea12f49cd803d12e622544448582800b00140f98ed30656047a0f9c00507da22c444489750b06265a01ec11f00064f244b485b30abe4ca492c896329162582002c005091e125c01e81f307d900f67168003023e100401e832d1dc1100608f832d12cd0016002887b0fd201e2002c55b0aba07cc238846f000a15dc1df41f39162222403cd3d700f2160c20083fd12e501e61ff840312e1000e2ad85591afa01e400189771c0e047c2af855d0ab235ec6b3845d2b1a32440f986bd095e142c2aa89a509b6090c7bc89d883e715642ae8d7b0abe359c1eb84ed166a4db467884eb06ae36120a0c4db048501e60018e070ab22f1403c81f31d7501e62398e2c800711cc10b854112ee047c0018785093d000e2ad85591afa15044bb845b0a4a079c2078e07023e1b343d1879f0aba15642a380031af6360c6c383d702823cfc344859f00f10506703840f0062157c2ae85a3232e18cc03c887b1e16115c78a40038a8e15142a0897708b614940f384731c0e103c018855f0aba156421985090006168c8cb812d10f60b643f48f0b000e0f4471c95c31e3d000e239840f076e047c36680030f461e7c3cc85591ca23cb427181411b5a36c434389010ee5127e22e845b0c8511ce197811e88af001cae544558f0a12e43ba93da881f103c22a84571c6a577c2a083d71df20ffc1fe8ddf08023c34448880515a5115e1fa845592ea1056492811e881f3a6c264811e88034f5c2c18df687db1adc09f962a82831854744411f92ee0fd422a8ecd0282047c1f684011c1e3c1c24f803b1c6910061f6811f02821154766849b137e00ec70e43ed828210041f6802d08ae047c01d814108020fb40168ecd08e610547668e49081e3942200c11f0282115420a8ecd0ab615647078f0f1e0e1dacae08efd015e1004464853f03ce31a2200c7e912ee0fb42c183e91df10fb61f688931bbd0fb60a089771d9a0fb424d896487db1cfc08f8141111a37c41f6803b1c910fb60a089771d9a00cc1f68f25113210047af488d882a3b344468033081e37e4449c3ff12ed223608f873f007638b239fcecd0b4a050422a84151c46387424d95d1119a576a08fc73f023e11540498dca823f047c4bb473f82823a6c766873f111a126c75d488d805a25dc766840f07d23c942c19143043d103e2d2840e8e7f10547634473911a11cc4bb84150e7d22362c1914322591cfe1f48f2c88e73b342d283bf110223344bb95d107d23c9208fc11f1bb1115e76685a508aa10547118e1d081f1cfcae841419d3611cc4bb840f007b00f410684bb16c20502207c47312ee0ffc4bb8ecd11662d1420783e91119103e76688b3168a25dc207845716fe391222bc4a1225a224c4ad887a881f3b344598b450b4a103c250912d08ae21ec252895b8fd2160c6f6440f9b9e38f42078582911b10547668e391e3e3cb42508893111a3c52459c02d0066373a449c55b0ab212942848da8911b571c44983c088e7381c22ac97708aa0fd474d445588e60fa422a8ecd0b4a01e40188415111a3cfc7968899091a128424d8e511ec2051c28493a92a3e152c2a684dd1a8922362d280790062465c43d88810fd223349eb8f15111a3a14792488d8ab615642848d7c88e70fa4018841507fa0ffc7958f671bee465c8a1858288ab3b340188b45082a3d648cb887b0fd211541f48f1e88ab4f5c2c18f57080237b220ac4151c0e11544bb84730c3e22342d88652911b157c2ac845b1acd11ce766847317a2169403c8ea688e73b342ad83f507f20f9c4b8895b27ae223445995bd12f211cc961895c97a325d4766855d07fa0fa41ff8f0d1df2377c2ce8a948e6f1cdc9c994910ac12d562d2821f220e21f42bd9108932f0ffc6ef496587fe37c222ac45500c1226610f8615a2864f5a22ac9770abe156422e8d66882b0bb44bb841527f6117422a441588aa265c32a853b1d36115420a8ecd132e1954048855f0ab6156422e81211b36364c97084a129b638b220ac9970caa115429d8961082a25d229dc1212651105622a80911d9a105424d8495094225a44ae8d9f12f1105630a8965082a221c43d8899119a22cc76689970caa1d8c22a80912baa257429d89691b3e44b44bc453b8ab6156429d49bf893612847244455932e195406f845518fe4b824cbc07b00c225dc03d861501be3a4c22d855f0ab615649fd8c991b364b84a2a85d88c2b) (ReplayFast.packedGroup 6 0x19c1fb802301ea1d8c0f3825b02ee47ec012823705de2a4c91f94370b6a1bac85b8d57188620ec53d8394804b13dc0bb825b23f6035c01280890102280a044c99f04b6008c109823d0a8e15243c091631536107c2c5859101fa0cac0cc84db09050096011817105ce16d407a825b02ee47ec06b899f00ce0fdc16c8763011216340468213047a1e046248a9d125600944dd8ad907fe19da046c0d71406096c0bb91fb010302044dd408981120b5c0114089804605c417385b501ea096c0bb91fb01ae267c1fb82d90ec6162c2c8875106da42d431692df13b2081456187b1004b04042318d9080470094134808d017608241068549011205dc08c8023155a0ca412f936901622e747ad92491e39008e08c80bb02fa05dc0b7808d0406082410685470112009407a877d0f06058487980c305fa0e643cb892d0e2622b401182712882407453d89aa82c3023405d81770a92009430386470c8213e44f38f1c823302ec0bb80250232181c79d411d93ce13e208cc08d01ea009405d820d02ee04741018209011243cc333939302c20e643a4802304e20ca4a2093690231058607a8025017605dc061811d8d1a3cea05dc0bb004a09c4a49808d0a92185c1988a7312fa05843ef9095011a1f7c3d5802504de152430b833114e603d405d85472c8a37cc4ef811d033a0e7a08ec97d09f236941eb8a7b02390586012816b0d1a03d4012808d017605ac19886c30732152430b8a7312fa09c4137944102c24c045498adb04b630e20b5c16b004a09c407a80bb011a152406187890ea2279c50f84f882d703d405d80c301ea02342a48617066229cc4be94230f121e541b794131fda08fa05dc08d004a1f8419881ff0efa02ec95e86c3135e0ffc0db40bb804a09c404685490c2e0cc45398607011219b44d6897d063608fc04a825b073502363c7808d017602240b580f52976085c01f833102c21f84a09879482d74c04730821681771e3c046802501ea262c8a980ba811b1e3c046802501ea0b2a05dc825018616544ff9010811b022401280f50fc2286430494bb257a1a7c32392db008600ec22d88250f1605bc86e90e71782269c05d88a1011a0a2a044c0890672096c116802504d652ec16181d302d6084a044c22d02ea02243c741758672096c11681d726020b1c50c82131cf226f2044c2eb011208b4a5d40fb84b60844701823300fe479a044c33904b608b401280f52422444c1418233047203ec0ba8f230422022423042eb8672096c116862105d646da19cc22d297608b40128339067e17c48a3433f845a272c19c87e114320094303869724220a1451884f8867308b401280f50f1e0b2e41280c30c165222116c02504d203d4206822d0672009419f959f06120a14140921305963fe43f08601157626ba165c02501ea1034138822d067e567c1848285134e0a0414191130a8e08241948af1262e1fd416589ed0b2e1f845d0846309ca564a206c025081a103cac09478881f00941348339088a03d4012840d14f615243b181e70c2e0cfc13883952b3e5104889440d8fc24afa1cad06b2082414483c8fc105c2379219fc03f2826134491b895928f2444a19cc5471b32499c4ce41ff8c1218020ead3f10baa0a6490192b082e7114c5ee4035a222067401a898e82e303d40304025804a05c44e58177158105c6012817102ee096c0ea417182e605f49c88173030205c488a8bd482e705c401280f5042e025c1988a390a920bfc41f817312fa07fc88a8acc83ff48949c8878321e600540b480c282e7005c3f094470c020c1c27c86410c8e1df43df8fcd048619c47974171804a05cc00b81710fc20fe48c185ab21ca0c1c00886410d261c2c2fa4171804a05cc0b88dc72ad21e3c2a385cb004a025c19882ff113e0fbc803417382ee3854777417181ea169c39b80c2804b00fc0124161899e43cc29e402581ea00ec0b880f5066247ac3c7956928f248dc102820b14e6185c980802515b6444c5bb87e10fbe23ec02980d9241100968f595690c2e0cc43c78a730a8e03d40b8876303ce08e4054898f05b2019c4e583391eda06b46b783ff00ae00940978161287255ec6c8416181b2525c828897d02c105c607a8171046608ac11c803f02e60cc41098319131e03f44ac8067087e4acc77881fe82e702a41069317104a017c4fb4171807e05cc1ca82d302e206a4206820d0a920cc427c82770b560cfc2ca440d83521e3ca5d88251316060427c87df23fa297c2ca43959396035c169c19d05a505ce0d28171958647ac3c740f580f6097407a815301aa0344065811b02e258140b98f19043a07641ca878f066220948798b7713be47aa1cac44b01221bcc37e95fb16ba0474100d571121a55aa0b9c15301ea08044c9825d02e2046c5028181012213e41fe8c0282e3054c06580d101ea046c56189a30a92083410280d500f605cc5bc833102e2006c9158add297e42220b9c65901222c8a0b8c0f502a608342a480cb01a2046c56189a30cb208140488b790662006c9158f5b09f1054e049821481eb03d487c4119935624c463540f581ea046429d878f01ea152430b411981ea034401e40f5872a035420780d1138208cc0b9930101ea05c4197823902320cac0a94171a0a204bc06580d103ce10347f0820d02e2386c0a389310d963472206d07b0b4a306a0b9c40f01ee)) (q (ReplayFast.packedGroup 6 0x51b49b241df8a02077c9928597059a4ba20eacc9d15c20d7463d416983aa09a404b40c9a47a0a2433a4097800a31e404b80051e6d025e0648005192902062509056800b0014040904b081a001411f872d208d0016040840d047e075404b80230426430403d87b906ba09bc138824502d20b7416d894300760cc45cf8319063606c414d800506061cb47cb83ff203a4ee483b430384de09c4002807b1f360ffc80e93b920f50a6e847872d2115091696d93a51286117c170872d211d08fe10980c9004609143dc823f21a10916122829a83ef44c41f285d303ed0b967f08f9120f641dc82f81b1005616748e0429b83aa1034040809706660a7433f904b208e3f742b988ef11e2220c42f912d06c640ec0d883fb1f110916064809703020ca4a594213812e103410995652945084e0eb809703aa528c998861d05123d1a0b4d0250e5a40a204bc0c91e3902060648f1d0102060419680c92965020606481d5081a008c19585b504de0e6c5018169270a1c7438c8db324160204b1280971336084c4f140818102008c06485b502d21eac38d848d081a4e1438e871900f636cc3d994a32bb2075413795c50656430419980bd01ba504c200848b0536263c1a1879104f209141818345208a40fc82182e520550d16225807b0f72299c11f845b0bb203b4089880d21ee45cc46b9265197e24d465c4303957e452c225857111ae43dc03d952908b6314a14dc40d02d24e1438c87b3010211544c5423f87120dec1ae8d3282d3075401180c906560e6c13785b5068e0d145ac898b012e0a24ad088a921e90206040811d8dda1bfc4d64081865e05a408e81d50192008c11f85b504de4f2c040416983aa03243358168823b19b4335867103aa032420680230b6a165cad086ed27c6047416888650cae1ed43508aad090250ba0b4c11d0b6a26b208ec5870dda0472064c023083e03242c885870cae01ec030841e8193107c03d80610192107c0118ef28193103420f89f3197a1a5418181d508661c5439a85b1241603241ff82af02d2006c14d959f193505a63f18169066110ce2788023081a107c76a87e3065e28fcad38f050bd61c4438795d916320fd42d891ab241645d430f942d285e363a20fc40d189507562068d7f189601ec0308d7f0fc6103420f93fd086647f43d7861d0c4245d40ea44339afe10343f184330b6246aa219c40d1afe51dc3e3841f802e35fc206830707ea51da20ad60115aa0d74614440f8fba46ca206c6090c0a35fa1fbcce518110e7e3bd878104850e6e143852887331814a3b416da63205b21b7c60906dd0e4e22d834a86df1a5c5f9436d975a0db41a8835d06b62e445598b6b178a0244511836f178e192c1f9808511a24cc497a917305020ac48cd8b8286df0db40488a2304aa06743eb860913062e0c07584f306de112c2278bbd0cde09a45ba839322a61a721c9cbcb1b6a13f21b7c5712af22344042917323090db65d6836d15660dbc1a78b9086df0db45d68bc915662f142788bbf06b22dac3058269003a2dd46338bca86db13dc5e4433f89e236d219cc621231d0bf656e928080b341dc1528f9080af070402b8059161d0bae279801685972b141a78bfe858f024403d8b9715720d3c5db42c380f603e407b8392851742cc9e742838c0a0324625426b851a021a11bc7411e0a1c549f8422d8d2e238a112cd3d19e20d446c242138eae0cc2108c02301bd080e353926883ff16949644119a2c624da07ac565052d00d603f9544804b0c1c5924023806a00940118a83065e4e5437986fd06563bbc5c24035804a008c07a80350f0a0cbc10b803f13b61bcc37e928925c207fc3c293290232080411f41ff8dfa1bccae284f883a747844c5859300fd000e0018224837b000c41641b78006248a0ccc003271905fe001882e82eb000c9a14171800620a20b6c0031055058600187f6811b000c470403580461bf404681bd006904067f4849d210d00d601186f30202009401a8f3a8203008c08087550ba1040608092ff00460584197832b13160d1a0b0c16d0896008c3798035004a05840b89579129905c61bd817117c647c20b8c35d2a7105860b68161004600d401280f50de6112c05e8a11129a045c97787d913ea03b471283e90b3232b20b6c16d02024bfc01186f3006a05c401186f30656040497f8035004603d40bf8347065e262a0b8c32f0656262c7f28347047d05b60b080230df6433a0b5cfe1046a3e4482f93a111822f3a0b0c1012c4a008a080c0350a92008c04687810ef6090c37980bba8123c72046c035004a008c07a808d0b52171c37586f313a602ec2cb862508c629ec80f904120f20b7479d408d8202023208cd4132bf5040601180bb8b6a1bac4ec408d8f5a1eec01180f50ec602342da92df22ce1bac37e90b70656433c102841d1372261c044846320ee41e480f906b208240bc9b9883c811b02ec96f8617011902ee2a492de811b03d404485470f761eb420e876303ce0e5485b84628113112c0b64035806a276a040cb5d040100d60118035065e019e04b8a9300fe3bba01ac0230ef61e0412d802501ea436ca09950700ce16a436780350c1248dc15486eb0de6278c2cb80af07de0ff431686730e5629ec3a68e1680cf00fc07a80252a0e096c01a802321b61dec3c08f4901ba02bc2da86eb17625572012c9cb02e2) (q (ReplayFast.packedGroup 6 0x3e8c43d888510a22014887927b07610dee13e81251fc109f60bf837b07f20c420bfd07302fe0cbc7f0849704f905fe0bf907304ca3e4402c832f0e7a0fe47f0905103620cac1978fe1205e1adc714833312d505fe0bf832f1fc11006132802720ed0dee13290770c2e009a0bfd073026e09947c8802b0362059440b87fd06f641dc6fa93f502fe41421bdc26507de07b60f68f90856f0fe483b427d8c2e4142132c3fb08023f84828840320ee0994817827d20f61cb4793427d88023f84132902f026a100c828803920ee16d413e80172b7206b41bd848d092e3f9483986bd05b2024427b84ed00c250449fb82b686f74144981907684fb4144019829d04fa0dea132c265065641ea132d05108023f8420190770b3e00cc250872d06f60a7400b81ad04ca13cc276873288030f940e0840320ee374480491870761015e25d8056872b0e541f2c32f20f50e56016821f10f620d41ca833507630ca48174395a0ee17141f7905e804f0e542ed840520a212340138fe100860cbc83d849b092a41d4839815189b2051c242850d27522bdc817907b0bb6461c8048ee501fa24bc41d85eb09f1009e2ed84051f224144250849720f641cc03c815100b240bc0268027066a40221cac5db1f22414402c802d06f741441ca8fe10b3e0ec483d832b205e04d46068df5035a3e4400b8dd106f640221d8c72d16a90e56828859f077e22044728329065e40bc83d86af1dd10d8610b836c8623100c83d905120e6125c09b872f1f2107b69fa905e83d30a741bd90090552013483b8f91036200ac81781350c2e12340b288170ffa2b4c0bfc3e720bd013683b8f91036240bc09a815520a2167c6fa9177092e12347f2907b20e61af40138333009a417c02880be809b3b9426c93df27ee1112013d02f026a41446fa848d02aa3f940d8917720f6125c83986bd208212740158eab0096057c40a881710a21ff442d8311179e01dc1b1836106fe24c482f81070e464fe401392370729012e0d8802b026a07b40f481f100961fec400885110ba0c441b189d106c1012e03a8077009601340bf437ba05e04d414e833507623e4401581b1009e0dec3fd807487630ab483b902f0762461c83d43b18bb609e4157827d205e0cd414e939b20a21fe41f2427d8b6a09f41539009055a0a749cd9051092e41cc20087232b42008c72083b08803414483b859f205e0cd42e0840111ce179a200c8350b8a0f961f8905e84fb40bc1539009055a41dc0aa827d07ca4e6c7f243e5855a41dc1539009205e09f483a833502aa09a482081f507ca008c37e8b7517264cc423743e5a08209a41539009205e0cd41f2840126620d0c4c58500880310046858b9b13b62c341ae90d28803410413490750ee241e4200841f16ea0e245c7441fa0ea41043b8907904d2276caa9816909a23984328886506e624c41c48cd088032e4c73e89db02d10f96b1886f719c2544c680427d82aa41ec60f827c847f1de411f43b1810a410214ac093052a008c56e87830efa1e141d883fd297e0f9420085eb1de2569c03d93930a9a02442d886530c3e11cc137841f08c111ce5f29391066200543ca4401812213e478e871f15110f961d883fd052a02441f28a7909f10ec653a83b087cb19343228b0487630a542828093052a01ec01187830a9a4e4c1f293290b5e1e848bf928b079a0ec425643e58126049c049840507ca137c54443e580f6008c987939321e625541f243c5812624f422e83d72a450ed612c83b517690c8e146832287871bc460041a5832a06944bf89b12ae50e6e58e8b3714264a0c596436f890e48f49e24325a5e631520a5c7d70fa23702091c123096e129c1f383f9078a0f0c0a58e6b2c2219bc11983251a9e1a82192ce5d00f637ec89089d51a5a0184779414b87ce129c25b812307f2052c09183f90d420f9c02084bd094e12fc25b812307f60fe4192807b00c20e6c1b7883e8737515c33f839b042e14aa1cdd5e520c6408c637906c864b0f0c03d83250d420c74030836f0fc2392c650887325b600643aa80f501b10c96b0889ef08e5048e25b84a7097a0f9c1908a7b078a0f0c94e84010736048ca1b8441187636841928c06880312041f38321008229ec20082ee89030f9c1908a7b080201041808aad0ccd100603087a122fe1102190c04107f6049a0a5c6a11332146c28f8233227243f2020c3fb2ac212041fc83f500821a84994806109e605a406f405da772120c526404187ea1204020805d07ce2f0c05781250b6e185c96189a90802164c0a5404187ea1204020803d07f20f9c09285b725860cc41908a7b1fc241dc7c8907b217241ca240c491008200f41fc83e707ea4c7c09286172ac24b0c278848b129e455424f85110901127e3c7852a8923010401e89e08917147c28e87b5015e1c5c4d444839e8249fa240cff5217e3ea486190b9218911e66c584531b0d11cea1b8123a7024f74091851c88e3194c231861f2c1d11be24893ec8343068475644619ed61e1cadb44578046190a22ac07b29fe1952227ca4f0c850d567678b628613474c18442cda9e60d54166443f810a4112219d1df0661107ea928f008803458c2a2847913b229aa1cdd29d25ad0dee41a88511baa4d721a2c8fb03b21922181c4f509de4712166ca4114ee0d345324245a216509a108c2110ca908fe3bf82428427) (ReplayFast.packedGroup 6 0x2cd21cdcb1d072a2cdc0918b3b0f9a02f4200863315be035450992610736106476883a8883302f4200812316760e5459b863315be03541cd8a13166a1dc46ca83a88737284c59a812316760e5459b8b2d07364c243b8961a880302f41288b1d166a048c59d8395166e100459693350cc2247c76b8f430a66284c1e68b2e880302f41288b1d166a048c59d8395166e499c57a80451426035456f8389108e3b0c588886f11fa368ca2a8b3287db0e3412685370c662ee43ce929286d72cd41ca844b06d62d1a1f2cbe1024d0f460eb831712410f360918b3b07120dfc1c58adf16220db40c08dea87970e1cabc43a9a4ce2bd2091c3cb15be0e5459b8b1d166a048c509802306da0e1c325412387522ce4011836d166a0f2c56f8b1d072a2cdc737887511b249d459783871b8647b4abc8b330a4a2d1c3a9844b07962b7c58e8395166e008c1b68e6f10e222f41d48b39079a023c9a495d30ad21c5c20c8b310792060c26984650246132a1e6c3cb15be2c7437e8b2f166a486c09b43cb84d20ea46bf43b187ae0b2a1d4c0230de60ec453a83a887632c7459a836d15be13c490d8b2e87531f7c2788e0a872b0e541d4883707620eee34b90b687630ea441b8b35163a2cec1348adf071247b40b4931287532cd458e8b2f07522cec29991ed071605a41b643a9965e2cd41ca8b1d00f6008c1b6921b15be018485b43958c0a2c743048ac906b62ce21bdc67d2af2350458e8d352a2a32da1b0c3f500190c86930936706ba4cf433e431187ea0c82172c9b91f590b2e4ec95ce856f162c31183cc84fb56146f1426594c233c42298cf2841f0fd410742358046128c1b6421f89460d82107c00d03e3048c30b40978046025c32a41ef87fe00320f6d0e9250a35420f4cacd1dd62c020bfd42720ad05c657e82cb182105ae8b8834682cb17bca334117855626144be40e1929a0384226811682a312e4107414da866229209bc02306d901c63eb87d3190901667978d13088d014e2258122809b110461d8145180d012e6d084430d7a1afc2dc40278b7e1a1474e40258e761e04a08400d804e00341f78400801b009c8288025065e41ec00682651f22417c02582a920121fbc1d8404b804a0cbc83d802720a209947c8800d053a41dc11a872d0db1009609b8025094a3f84006826503d2121c26c905f099a3e440d8802b053a07b43fd816b0fd20aa48a79008804f4b0c09b4025826e4b0c0128fe1001a0a741328f9120a23f940139077055240240d89382804b009483b81370956051c1328f91004e0f9c82f832f20f6167402591c50d521cb461f88ed11ca354c36d404b865e41ec2ce8265004e0f9c82f8f91099a2a52012c00d0c1241d4305860305d20f9480483f920a200342ed829d04ca3e4424d8394801b003402583f920a20134012907509360f92012c04b009a05941328137001a123402583f9009a009483d814720a20fbc82f8f9100e21b14364902f00a613ac30284f708764ea46cf87ef2012371c8f18f5505dd014e038804b00b2014a038d079009a012c1fc9051001a123409b82651f223c448ef941509da13ec8358d9f2aaa05347e04059809a012c6e390a3009a05ec6bf40258d7a1cf42d48dc900e20092026c04b07f24144006848d026e3f847f284a120f61af439e85a904f9012e025907704ca0f9c013404b80b241dc1328f91009a0a94025404d9fc2003483d82b72005012e006805904ca3e4483b905f1fc200ac24681371d5616d40b581b115a6133440083ed090e1ce4097902f02be41040f881f51f82012c8678335009a402202cd077065e41ec2ce800d091a04dc1328f9102a2417c02c8a9502e240ba0a8d07b008641dc246813707ce414424d815120e90166197907b0d5e099c83b872d04ca01642ce8043026e051c006848d1f22417c11a83a9152a30fc99f84cd11da239436d90411f6e1db49d4907920d6528430c901e801b09940068fe102fe41dc20083e7065e08d483d832900b21cb40f786af205d05fe1328f91001a3f841fc9051005a0cbc83d832902ca410481790790eda2e920b2c9f91b8d01c62e684a90d7a372499085a907c626bc7c0400d84ca3e440d8817f0e7209947c8802b001a0cac0b28135205d00361328f91005641ec0aa82b7043e2214402887b110e1fa401390770b56220c1f7905f03da0144006807082e31334243400d826e41ec8289177205e1b241328f9107de417c02885a5074e05fc39c88e500561194755872f053e058c006800b026604c480482490b9a165c30781711212441c41887cb0e461c9c2e191ff06960b941e880ed000622943a2841285cb119426684d50796121c45c84f311a215c459f417180a215ec35593a107a6135407688bd02e10ade83d826507ce0fe483b80590e5a0b920bfc881100209947c8802b02fe41ec10f83e720be2b4c15b421f843e41420bfc88102fd09f638093f90d462c920bfc2651f2200ac0bf83bb20a105fe09b84a90c2d04de1328f9120e605fc246827d20f6130425e8fe120a200ac09b81b121aa05947f0427da0e61ab4366817f091a09947c8827d20a2009c01685a520ee0c447f084bb20ea41043b7919084fb0fe41328f9102fe12fc7f0802b096e41d483990770b3a1fb4820417f82fe41ec13e8fe104ca0dec8399051092a009c83b8f91005a1ab41f7905f043e))))) (q (q (q (ReplayFast.packedGroup 6 0xfa42d680930122163435c86e50d7a0b0c27c90ad034608a41f14121862203cc064809300f6101409082950eb61dfc3bc86450b9e0b5a14ac12101e60c440648093080a1ba422a412181e601ec18880c9012610142d680910ca2195452a94910eea137c37e84f881e703cc2d88add00f6048445f809305da3ce451693c3052a30f47f78de1083d0a5607985b115ba01ec09088bf01260bb479c8a2d052a4f0ca1283271b4e09f421f43278a96338ca95429589d603cc090807b0b625544327861d278622fc0498add0fca090c1768f3909d2136c516942f0a46369c20f416b81223d8a0a0d4590281048653a80f3812601ec32a80f30242100404884f11e3a0cec0b540f3819201ec0798655052a3002079c07b21e6024427c80c9078a144403d865508020fac879829501224e4c56e85b104de561c4d3861f01e63cd4011837516de4c3c1988327242a0d2400640f38126024478e826f13be03cca9043eb80f643cc04884f901920f147b1807b0caa0a54048807b0c5e16c48f592a1042e209c5688acf1186308a1a4c4f903520fa48568da5086508fe5778fff291d03261fe841907d6023c2d380c90be610ec3d9856081930fac06486fd0a0903261f580c9052a2092064c3fd21f20d241f5808f047e03241fe8add0242024c04883ef09f2024401194b109ce09bc691952506610d26064809111b5032603d929501920fac1fe8093012211043d58349035255cc09084f886930aa41a444418bee03241f582950b4e4f92064c3eb011e169c048807b0efe1bf43bc8b21019213e21f5c07b07d6195220fc52b087d106613491eb21f10e7639e92070739100641282950b95046608c812687c7069c4c043cd8d5e1db448443c3a6620c5ca51828921b21d7464543a9907e0c1c5d48bab23050e4ea2a808486eb024452e94da85f313c461942d381ce03a43f542d1920a210417c428388a625441118e3e849f3ec45fd8fca810342340408fe683a747142439448833f0104202411d8b16282a07fc46314f6003206ecad3237e4b4202ec07b01be05a403d803f01ba02a486d8a0301fe3dcc02e869f04b604742c685871c0255748be411d807e01ec86d80dd01520b4c7b9805d2aca3d248ba941300760c9c198939504e23dcc02e80ff0d3e0f8c25c89da80bb008c02e8283007e01ec34d91eb1de6238c6e990db01ba1ebc50180a902d2096c0cf82d30e41017603d80df1ee61a842688e6123d616c44cc804101fe00fc8ba86a50fc21f2403d86a1251218bc05e941321b63bcc471901d001a0174127809529d903fe7b9807b0cd603fc2db943d06ea0b4207fc66b1ee63ed401180ff23ca1a8207fc07b023a3ed4338949900760cc41c980ff03a645f207fc59313161ed48ba86710b0e09c40b4825b01fe47821c9c07b0076047419887b50ce252647da9175007e263c10590db04720e4c2c38271121e2ddc183819d002d0e4e03d803f1f6a082ca32803b023a0cc43388f7322fa26b418d894925d504767da80230f6a00fc03d803b0b6a4e544d6811d0d7a4a24a1781d383a605a21bac0230cad0dae3c786df192d0c4e2c3836a8247048c9d6400585b20012151c7d317b502ae15180aa8617167461f42e98466145a0a5c7db02950b4603080de849718241c94247848e092a156c5ab05d102d625480b480af08e402b41f9818209240fc41858b3e1b8a0a1c2dd101102de31180b6820b067418940b5847218d202bc229168100de01b84f10982041201bc91100ae00dc0e080b5004606140a184c2816b0ffc20180b5020a51dc321410580ae24441ff84030c42030c4cc830b06523bd496d40b580ae244405a82e280af24441e6837505a200dc0e0837104e20c2c156832f00ae0ffc6a383a9018617ac33282610f8623fc082405786e20ab40e082d106ea015c9e6865507860cbc1ba80c2879b0a9c1b843a989e21304061437586e20a9c1b8860904e20ca401d8037182607041ff94771e390b460e0816908ad02d605a830b10e502d6185862105a202d43da832906e90e6e18b834286e32444a88436b8b221afc9b142e38b5a3bcc32b8b531d050b1629b836c83b3030454086331509075e8978f4283233fdc73282211e8a234a091c71d058901160918b3b166a2c74022836d2626119a022cb35072a01141718b46808b048c59d8b1d03b20e2456f81d706fe2c4415e8af5008a094459a8395166e25144a385fd03220dc450942e382462cec58e81d907122b7c1ca926104ba03e406a8d8083b301140eb82b1163a2cd40918b3b072a2cdc9b58e7324ee21bc5098b47108a097407c8d81017a035456f863305c501160918b3b072a2cdc022863315be1dc459a86b303b214946d38418808b075c58e8b3502462cec1ca8b3706d6284c1cd838906fe107c56f8b11017a0af40228af487370e54200836b84ba0dac58e8b3502462cec2998b2f079a55e20ebc39b083e110412e81d70736094458e8b35072a2cdc48f8b2d01f236043c68663075111060eb8251163a2cd40918b3b072a2cdc5099261088239cc3c6891f07120dfc3318b2d15be2c4499b8af488830e6c20fc12316762cd42998b2f0a4a554a0ebc1d702462cec1ca8b370c662b7c1b8c26903ba2b220ebc12316760e5459b863315be2c7420c837f162209a40eb8371062e521a20cc3950803284c59b8b1d0c96) (ReplayFast.packedGroup 6 0x24c055825d03aa2b9443281811bd24c5c3e0858e83ab032c0688023023602ac04989a3132637a423f41a7815601ec048802303ba070c6ed8c5d14de3cea0c0c09308fd0526a748c90823702aca6640cd81260854048802303ba02ac03d80d10196052408d80cd0122008c0ee80ab0126070c23f8181041a2a446f4852d210e264c0d384f90b1e3fc2066c0cd0293412401180ab089601ec1d640cd81960344048802303ba02ac03d80cd0237376c0e1924f06ba0e246c48a6f19ed033604880230156024c0228f4108fe0ca4b1640ab81262802031c3130126018c50084f109d6155413e80ab012628041fa80cd22e2582c775848706560ca48228a27154902ae189809300c62804278826901221094ac7406386421c8c1fa8093020e0fa40318f9920b200b41884063864a0c4c05581530196046c12e81d500c64c5c0a4406380c618dc7a0414986260c940ea815301a2046c278825d1406323c0a4821d0b023d020eac44b00f60752188d08b1f32419c9b98311169d0c9619083130e460fd4049810707d213c40e8827d0aaa421482a908720c6166c01682a5169d0c8618994cc81570c4c39183f5012601ec08380d9055e0c8432a80aa864301ec6ed40aba1163e6480780ab20b10c4e05d889e8623422c1528f9883ab319416c83ac81e30c9407881d480e31f6c0388c8681df04fc0774303895617acad38b1885ff1b1c9a9919884832a84547824085b70d3c5cd40fb82ee03ea090d41109f23a0c2b640f388060fbc1fe873d05b603cc0908091008a18242d48f1d10f2573c33981a3a96227a2090c0f30c120b6c39e85a902420c842798e83143e068a090c0f30c120b6c39e832101e617dc30482db07de0ff439e85a914f6068c189808305ae52bc20d941b26ad03ce16d83fd0e7a04842a18f3101e635fa090c2db07fa1cf4090834b05fb01ec79842db87fa0032167c97d00bd0b0e2e686090c7e103214ac5f9098d067e0cf812682eb05d44364293a31a26e2146c5c119bd090e50d8a3d0a6e290a033c17700cd017e0c9826900bd064e10d824322a234dc02f86090436112c0c994771ae9064e02f86090486086c2258c8d0e460d7484a8045033a0254aa281931ae2358c8fa91ed0cde09f4421869c848734dc048804504860d746ba424380f6086c22590cd0486024c23e825d01f2017c69b860b012201147fd840507b6323c3de834f19d9090e02f8d3700f6086c6b8860b1ae6024c2258c8d06da47d47378871117a3fec20284eb079247b46b692b519da007413e422588b6003210dcd37191a409c0118d7707124ed20e8c55504fa3e5202fcd37185a017c1ac804480bf13dc02f41c3812201120aac44b00f6358c337824b0d4904be04881d080bf089469b40598526017c02c4025903a058c0198cd5004a125c8188033103a33541468163091a057c0978025094240e481995fb1ed213ac2da94110a8e0db2012c32b103a058c0aa83b712fa070c0128033103a057c0058163091a202c402848705fe136410d91eb04860b9c14a85a309f612840198155076e51bc814907127d64f4a14ac1551f49090e25083b7268a05547cd906915a6020210dc155076e093c10d84a100664bb406282950486423a14ac48d090e13648258f9b20d20b6c5eb8ad320520ce4846421b89420b649768fca8387009440e81630436070a121d04b1f960b84976421b891a121c2768016838705541db897c804b00cc40e815f025e058c2508cd502aa0edc10d8025207225f424686c900ae0a9c1b792e503860112012c21b052a00cc40e815f025e058c24b848d051a335419590312bf60cac6aa8025205657ec6aa90150486008c1348b7505ba40cc3c2903684871af42da9411060609a43dc40259ed2136c2da8039054e1af485e80792bf609a49ee94d5059e2e745958019004a48520e1c1c30162339a10dc805103a058c0198cd5051a057c004829d052a0b0c0978497091a0edc2da807506563e747cf86bd1ed257ec03c80250a1613ac26d840504864f2c4ec89ad04350b0e2509039094212340198155076e01d47d78f770b3e121c26684d91f4e16fc1ea87e910f657ba14ac29d006620740af812f0012058c24b84a1091a3354402807508063e6c14a832b1f390a56154860b0c063da49e584ed247a008c425428d893a058a030c0bb00c1035e5589315154d021e06b80cf010d064629b819084cb47dc7cb4225985a0d6c6ba42138022006414689f683cb16142c8861f1b41048625c85a9164a0e72079c4f309ee0fe4006812101e6079415586bd0401079627b84f3001a0484079809107f206e40d185870b22163418982130d95068e92982250c124cf49b3835104c903ce27684f307f203cc8e5832f0d9504860488d7522a21824616835b1a6d03ce1f783f908060aac2d48d6f295d0356304834a819313cc25940bb812201ec07980c914aa1cd405d80f300f6032437e8654819303cc03d812102a216b456e80c9095213c42748a75117e5094a9995511bfa0bf413487e50f5e1c840d182970682006c14a80d5241a079214ac07b01e603240a884c1043d068e03d8a75117e048406484e9284a13c407995330fca1ebc39083e9012625fca8489b101260cac8b88342819303cc03d80c901221d6c3bf8779034636e45918565011e0f720d1c0f300f604843ad86450efe)) (q (ReplayFast.packedGroup 6 0x69c35292bd0bde26d46838b48834f03d411c801b00f61a4c3388e9f29e20bf432380610036112c002807b053a1a5c1e38405006e02548a981a6814b018447180a5025f16c44d640a581ea006c2258d7905fa006c03080f5089635e47c28239046601ec06f8005053a18244cc95d904c64ee47e885210a563f14831906d06a202942148ceb2a5e3e5207ac0610036112c002866f03ca092c35287e123c9006e11281ef06c2003403d806101ea04bc0f983070d2a1a6c2d887b70baa017400d87630c821a5c01189af0a9a250436080851f76410c82588c72075006e2d887b70f660c1c47186570c3e07540eb942f0aaa065402b801f00363c8c0b441d78baa1ecc27484f10a8a1c847e8847b050e07844f141d58a9615442798168825f018400680f50d3201742d8829d0d361a5418380050cfe075408e81d7025e03ec295412f80c216c418386950d3607540eb8ef30e9e195c4718691251a37f46f0836d04fa119423b823309e213cc46f8c9b1cbe04ba0ebc69b0d2a1a5c01188af00be14bc15586cb24e2051c0ca82e883ab187c87e9457287e195c890801f0d2e246a08ed08520aa3e54016811c81f703ec0b4411da0c63aa482a40f5801a01842d8805d04ee2f940088013002a0184183943f0d361a5408e87b70f6617543b485f501ea249c2c88c9b19fa35fa08ec23511c63bcc18e86570e9e0a5c14c8769193619d419e823319fa1b841bc93871e7626cc5ec400580c20fa400681d51de604741f883e7060e01941f781d703fa15541f494ed000a2bba0fec1d511c604740eb8ef307e20f9c18380651d1a4f6c772807b03f61b2c6b141fb87d200320eec609055d075e1f883e727120c1a08ec3f103aa0f9c1eb8307023a4aec2d8831c823b075c3d583e7060e0f641eb83e900c207542d8831d0cae24ec08e93df03b709bc4ef41d787de0fa458541d58c8e1f8432083e703aa19bc1f8830700ca37147e985f483ab0f9c0ea83f1060d075632087e10c8e01946e2922d13da13843388f2f13d2530a0e8c3710809070e3048dc71575069e03d867f1ad205a45078a248343352467d834f1685062e5ca834f156d06260c4818b0fe506563d584db1551060691e848726aa47120b5c09300c6049a0a9c063001904b6aca8bee82373f7402281b11f1102de05b900a819b19ecacd40ab805a0efa031c0ab00c602441fe8a8a81570ff404982af00c60c4c055809100c61174049844b0476430406682b117d23ce49c7808506f5033603180bb019a09c411d811b2262024409684f8825f3cec159837a825b1e3c25d83308237018c14489a704de09a405d808f01560c6c2cb862d24e642a2066c09100c61bf4379832b09f244c411d4063819a09a4055836d00c6176c05d811a80c7018c0a9411b825a05ac0558091104e04bc08d80cd089606045b381950bf62ff20cad619057a034c3ac81db160d0606048812d02d6054c614812f02360334049844b04a62ff45038715042606847758195063226c419182ee82d7046c22585372b1604b460e4153825a05aa097c0cd025a01ec1348c30825b046c06680ab0126112c03d8153025a04bc6af8bb71cca2344430829d012201ec5848ad10e2a084c0d08eeb2c160c341b48d14825f04b408d807b02a625ec0558091104e0334049844b025e15bc4688861053a024403d8b0915a20d6438a821315722d7c0d08eeb2c160c3458b412f825a046c055809100f60602096c11b02a602ac0488827019a112c22e812d025e0d649899277139a069c557412fa68e27343308d34825b046c05580930896024409681c3054a13c40e8412d825e04b46a041a78cb64a920a9c1a7023602ac225809103864d1c048844b0156046c0a981a7019a070c41387d905b20fd4049856f11ae240c0ee91b106be2be46b081d503ae189a0eecaf305462ca20e1c35b06b25134aa19276834f046c055844b0122070c1ac81a715f652a455541d78cc60d943ec844b0ade273446882a122e6231417d926505ee0884158891528aa141c69d41d59cca234c47e88230a6e0e1470981fd0e8e0734433920f234618c405e81fb10d246720e1ccb7034f112c08d8153034e1f640558091104e15bc46b8903025a45920d3c0ab09e209f20c0c35929062ae20a9c15307fa018a0a9c07b053a0244568411b9a7a046c6178359038504b62ed8062823709a4066c07b019a04b405d80ab1ab64122066c0cd02a602ac225807b06da0fb429b8eaf1a7d033606680ab012230d408d8181157a0d645dd411b80f6046c6af418181560244413815300f625ec225857111ba21dc737807b08ba352492788c282a7325c0558b750896054a066c07b0302360c22e80ab0302356c0668091104e112c69e8f430cc2359a0c0c0ab019a06040d38091104e112c0ea81d7192e112c1e541d7889602ac0488827019a06040d381d503ae3e845c541d781222af486082da83ab0db429b838b03ad069e03d897b0122209c22593470ade1e34469879d0cc223f40d381d50766117463d41d588ba2eba0d3c45d1a91060603d80ab1a7e046e225807b1926046c03d8d8a82370e241629276819b046c0558b75019a112c64b81538a6e562c63c411b819a02ac225807b0386493c1b6835d1d5e0cfc6c440cd80f604b2055c091004602ac08d80cd15be0244011811b019a054c06880cb034e) (q (ReplayFast.packedGroup 6 0x3f9a04bc45b012d0b1e35d875d0b2d0356319812c812f035404b42c58a125054258859109ba3594723953515e224bc36942c3a55a003212ad1f31b5d033612a80cc8583008c06f424187be01d2031c06304810ace0318b268423018c108424380c6090a151c06308a1076603181d88533018c1da429780c611c213fc063089d09ee031935a8113018c044427780c63cc201dc0630075044e031811284d7018c621426380c61082130c0630ccd0976031933c8187018c061425380c65632125c063059908fe03195288477018c51a423580c6291a119c063141908b603187e68457018c53d422780c6525a112c063142908760319236842b018c53341d580c63d220e1c06327b1069e0319406834b018c65341a380c64d9a06dc06301b5037e03180de8343018c130419f80c628ba0c3c063146d060e0318a1a82fb018c528417980c629620b7c06314a505ae0318a4a82cb018c52b415380c62922095c0631465049e0318a448237018c52d411980c62a7a083c063147503fe0318a9881f3018c53f40f780c628f2071c0631441035e0318a0881a7018c50e40d180c628aa066c0631451032e0318aa28177018c540409380c6118a048c06314d1023e0318a6c8107018c542407b81fe018e069809300c6024403d825d0046020c022803707ca3172041c07b01ee024c03180831dee03440658a6f13be268c0d387bb16e61c5c1ed8a0281070974049806302fa05bc7a8407b80f6020c06694e101ee37cc05d889f011e034c04980630122069c02280851f1206c40b58fdd2b920592066c07b011e02ec04180630bba100497f86fd019a551c49b40cd80f6020c049806301ae061c07c4083817601ec0418091222a3c72041c0f70122182c78e407b81ee038c11d807b012603347c480f701a6018c0488083008a06c47ee810702d6059420d81a2820f09c407b40e38c161c8c066807b020e109c07b829d01c6054a083c0d3006d038e82390d702a6041c22c857280f7033403d80d7834e018c04994b101223bac194811a80f7024c06680f701a6054c031809100f6070c07080bb0c1613c406b81a1024e435c05e805f16ae14d44bd88ab2432537206bc06301ee054c03d809101c2182c04980e301ae3fec20240e381ee054c03d809101c2182ca4f40d781ee024c03185d727be4c7c16440cd81a6054c03d823f01ee034c28080630122038c08c80d70f7624dc5d180cd062e18ac1b9411981a6140404980630f6a1d743af811881c704ac07b80d30a02038c3d987a90eba492c3a083d9214d038e07b827101a6140407180630256060c49b8093252e034c031817881c7034c04980630b224c9418f822701c63bd20c1c0f701a6018c3da84390ce619ec8c68ef5063e285a095c0f701a61404031809102561c5c18087bb0f6a1d6406b918d059504ae09580f701a614040a9809300c6024403d84050c16038415493308257034c280815300f608fc04980632a321c5c1808e530f6a4a2c1bb40f981a6054c03d8b5081ef034c0c180f901ee034c048836d008a2fac6178c1d24360d7417c819281f304ac07b815300f603e47be40f781b2024c03181a501ee3cbc0cf41a5834a04ae12e812a834b034c0d28091114d069604981a503a3411c1528f88834b03642a181a50126018c00e89b32962582a0d2c09107ee203c0ea822503a1034e0498063096a09a410e822b0aae08540d2822d23c610e479791591c4e034c135422d80c60b2c38b86f50bd508ae134827b02a508961ac834d02a602445818b08843b09a40a9809104f6521c13482150bfe17cc0498063034a478c8e683b125760b2a10ac0630582518c114895684271f8c54e420d813e4f440f3861110f621fc44388f7082645247404055866a015413f41fd82b604da0f8c1f1000a43940f9c1f1000a18020f8c00501e6274c98641e58ebe528a0f0c19d01ea55120ebc0052709070e0a9809100f6324c0e18ae915ce0d3c84c41d580c64a7402c907d0e2d074604883f702a601ec565843116120d4c53141c398c6113462f41a182a60244163818b089a06845d78c671799062e0c58bb4834f14440a941838b56018ca5c4165a62e060ca6d412b8126018c095415d8eea12e4287415983624d420a2c14521250556002930c825f328c1ad8c8281eb100c1ff809681af140453e94df152e32d2052c0d7236211b204bc0050d41014e002929a806f001432a401b82ba0564169400580c2001401b84f3012d00162d88061006e008c77988e30036112c3a795a9135a35e40028609080626d4161840929925514a0440058036018410780370896001420281d1012a025a01bc20f014a1a4c029801b0896001420281d1012a00da029c0610036112c4fe9480806f01ec00d844b000a02943498405006e1eb4029815500c219ac06f84f901ea238c0978ebd046904be4be945f055503d603d801b089600140528693080a00dc3d6805302aa2a1c9ed947280a70184349801b0896001402981d1045a04ba052c01b089635e405284f300f603d400d93b904c60d741ca40a58036112c05292bd0fc201ec07a8d7904c6182403082e30aaa09f473f40a58036112c00280a503e20742052c06102ca3bcc47183710036112c05285a719360ea20b2c01b00c2112c3f086410d4a070c0b240a580c201ec06f801b089608cc11580a50fc2) (ReplayFast.packedGroup 6 0x95c02788d111ae43dc877802100d201141fa806d1a8201ac65b818b109901ae8b9806a80db023c69e824d003600341fa80971a6a095c02788d721ee43bc03488d122e6056c65b806ba4ca09e4183404f811e34f412693cf01d100860d6829d0036025c69a808f1a7a09344e389c909e613dc276805f1a8234e43ea93cf0e0e4d7c46a88d111ae22f48b990f7261200a40108cb725e2499404e804f08d61faa010c4f71a8213b469c808f1a7a09349e784f3003600341f483f5012a182414e80971a6a03b433f82570ce205440aa81d70eca44a408e8cdd0a96474c101811e8037023c69e824d01ae006c03584f71a8213b469c870709e634f4047824d1a7e1f6412b857111a2062465b8d4321561d9457f812d0d02493c0cc8c79266e343200dc06d00d613dc6a082531a7e023c69e824d00420db41348c7900360304145406d80d613dc6a084f300be34fc0478d3d049a30742f0958902e642aa035c06f031232dc69e8d3f0fb2023c12682570ae2235c46e90f701ce350430580d504420454034947d011e011469e824d1a7e1f6412b857111ae43dc03788dd01ce350406a8221022a01ac0348113013600a430580cd1a72235442b88bd11a20a740c489c71392337438692b521760f2409e87f310724b4c0a786b71ff61014049842700d9039e022872319ea01bc0c48cb7011e34f4126895301ad03360378045031232dc0478d3d049a0034049895319ba0d5c2758d4080370a7463c80691a7a34fc3ec808f049a271c4e481ad09ee35040738d4300420db406084f300be14d4066801b05c5008669e808f09da096c0bb8d3922220fcc3838cdd11aa065c45e84d508ca396c69d802101f1039e27b8d4100d2023c69e824d04ae271c319819106da13b412d81771a7244441f98707118649bc66e88d511ae197432f8197117a240c26b84d5231613cc02885df00be11a4447406f80de01140478d3d04ae09340738d3521de43dc46b91a101d335040478d3d049a095c9bd89350ad634fc6a1852504262dc427887530a4d039e0478d3d049a07ec69e808f183a011404b8d3f06be35040c48cb7049a01bc12b960f080e4dec01b88d511ae088411180e901ce207c87b84eb036a044469c9487005e023c69e824d138e2724278821b00be350c281815712a234ec1b693e103ca367449f40d581aa0acc06b40d5831232dc2138953053a01142758d39031e023c69e82571a7e0acc9bd88d5117a2344410881310b206244e389c919ba42ec95a870d037a379c07480e7029e04fc35b84f100be01b40da811112a200bc24981fd09324f8406a8d4280db34f469f87d9138e2724047806d0fe6003c10d88551122350c18a83d30b8606620c4c2b31a7e023c69e89c71392073402281618cc603ac1cb825726f600dc9778fa1260e033446888dd00d601b48b9919b120a184c04e8161039e07247d54161837a058473681891071072607581c8839b34fc331808f01d634f43ec82b304ae271c4e481ad26f600dc9778fa1260e033446892dd0b3645cc430919b120a17040278254839307340e482d084ab184c04e802900ea1fac3fd87ff221a20cc0a1830f0575094e15981ee82e7023c9e788d7120630743b189c7139234fc2f0893302e6562432e865f0dae1b44418913f11060b64011836106da037c29a80c10e4a233c7de424da3ba025c12e421984321be2123c261012e2bba112c2531921086e01186f30fbe13c400e8e0a84271b9437789ad052a084a0e9d1cb03a5084e002821280ab0a8402a40b78c4602da038c67f00e108460028a9c832b1eec0ca41f9800a08420f5c177116d06be0bb8fec8317218c0c54193800a1a7a0c5c00525c502d611480b482b700146984151800a559208bc48d022d020e23c808280df01bc0474149ac5a2fd209bc5a312bd049e2c282b681130074044410982ee26ea07cc4f300bd038e25090ea81af024c00640d38c52429a066c4532c2a5872061c24704b2033414c403788a6585a00ec01d05b61bf400e800509e2030a00ec061006e0424011806101be034c00e813700be14d490d8fc50182023a00ec0d30046018406f800521e604241298fc50a5e1d4c00e84f709da4df488b915d1286095200ecb5b0cfa141400e40d38046018406f800521e604240a8877d04fe1e0c10784f7138a3bc406980d700be062c0608fbd1f96093c24a83031f85035e069800504fe13dc128806121e61df44e281511de213ac391820f0046153429280df02121d8c06b825d001a15ac04988d511a6235c45e882321ee038c06081f91f7a2df47e540e387d200145588bb3171e0d4c85d8b6908ca2d34ac340d78a4a042401191ed070e0db2069c023000a09fc27b806121e61df44e281511de2042411280f901ae038c1a780d281f303e490d808e8213008c03080050c5e324c5ba810902de0934130800d1f420fa409385b1052d04260118109035a13dc0a4862f00c20014649845307e6235c481868b001a0fa41ff83f516ea09fc0ad85350325056e7ca905520c60144152859f017d05260308c9082130184002826100c23244030821b00c20014649802316ea0924317926f0f4a1f64022815b0a6a0a0c1718109029206bc40c4149804601845ba81eb00c20522171c929044214c216dc061006d0b4eae48f08859b19eca6142cb87e20ffc94e42c38586)))) (q (q (ReplayFast.packedGroup 6 0x4c4099910d057233bc075824902d9013e176802105ce405c309904b00763f7402582d905d63e240158041207644b40c2887b001a013c252904307d2159c2df903c809f008436f93aa809b012c37b8dee80970b9c176803b05b20084027876300963f7480b86130c2e4ecc81d404b85ce012c027804d00460212027c2e700ba018c02783930a9d013e002805500960174027800d0b6a08142a5822b075e13dc76c808700cd013e002804b00ba015419585b505ce00fc176804f019e58b4102820b0126152c1d79267065603cc1f4873b0e6a2d642da82690dce0d144ec8b2a80cf09a4a434063809601749e4832b00be16d401d8fdd2076125c82195a1016a3bac1348ab480bb012c02f82ed05ce00ec30b832b004216d402e405580960cac02f82ed004216d4173803f00760b6492c805500bb080405a92e527963bac134830500ba158c27b817080bb1dc402e849d20324ebc816405d9fb24ebc7ed4055815e14942a5814901b613ec28481e707c20174031805506ce019a02ec05d2031019e0028d2080c7019c816405580aa0174031836700cf40c424b8fda80c7101c05e805680bb408424b8fd880af347c04882ff1b2a346c9338cb280ab406474b8fdf205a414c848861306ce1adc077838f2202215442980f30fb6206c45a90ff2ada1e9c23a82bb0d0a028c0508eed224d014e7ef8fd90b460ee489a940a809f00142aa854d134a1dec04981a7038601f40278f690d7a27644f6404d865645a2025c04b0076185c02f897d01920cc2025c05f0c2e00ec4be833104d2121c2758d7e807b0014025801d007600342d583ef01e60bbc02682ad000a010c194822b188a00f2026c00509ee182c00d804506b2089a025c01d007600342d5804307de03cc194804b16962ab4123404b800a08ac01ecc3b028e013201cc00507d2024c826842707fa05fa010c03900423e6401e81c11ba100f60108f9907f600e401d8fc920b200c4807840321160364146832f0535008601c832f007a008414d403d807a014c81b403d8096423c01e80212116416472a887d11d20a949cf9067007200ec7e4802919be15ec4c8900f110223949b9804327321b6c8f4848d092a1d8c8439081028e0fa426c945d2126003461b93a91a06412404c82151679014e194803880970cbc01c403d80721324010908b054a423c2ce803900763f24014802121160fd461b83e7169e419a010c3fd001a0fe482c802d0bb600e407983ef211e419c2d2805100420ef414e887b110a2144405803b0652371c7e48c37206e0b640e586af018e1f1201cc00500723e6401e82a5053e422c80780f3055a13c41fc909d00bd011e0f38b6f00f100f67f480391f3206c4015803d20b2014c442880527ea01d403b90670012056484780f321164dcc1f48c372656009484081e7034e01e201ec03d07f2422a01ec0471fd200e47cc81b100560f9c83393f5100a23c4185803d211d00e601c801707f6015201cc3fb20b23fa4201908b26e6015c847803907f6416201cc0051fd202541959037026a00e42da81ad00ba1234080849721020ffc1f884f709da1af400693f70096018a02ec3b7181a4dcc201908a80ab41647f4840321164dcc02b908f054e403c1f8906700aa20e4441805280ab0154195903680af44b443e88e900ae005c1538a8d201d015e0d69177206e4cac064908080a741647f48033225a423c079908b26e60ef2010d08b00a2416403480f3211e169405f90fb08fe00ec613401989da5172002c00500320ff40104005800a2ad49294021841e03d40eb8021000a014c3d6866d0ce252d402b8d7f065608da02bc4f300be03242a94053841e075c00281930fc635fc27684f3255e121c2a9805e8033006400283991afd006604b800d000a13dc13b4005800a09a402e40058c1203d4157800501ea056c1408f1d00ce0062002c0f50c1205440ee80050032008c0b480fb09e655140bb825b285e015c2c68c6c8033014c1fa83e90c120a7433f801903e6155413e811c803318241dd8053089613cc02284f106da006c33e835d29523632002c0f503ba18240eb815100a6025c04780230fc2181c1318565083a02dc00c80b30a2601b40d0823d035213e43f0800504322622036c0f503ba023c3f0860902a2075c029809704c60064289833302aa01b414e80050cfe06b495783e909e6185c1949373013a274c04d409d80da0a7433f857311e2217c1b1408f8182023c279809d0fc6025c029844b0d4e101c07a81dd04f200141348aad01e1030604b9179035e05a204ec09701ea07743048151032653dc00c8513013a07840b4409d81ea18240ee815100a6025c0c994f70032144c059801303ae02dc20e808f09e606843a582710c12064c10889d722c1026e5cf872d1f360374834408f812e1a9c07a80050cfe185c2aa827d1901022605780da80db025c304808903de182403680051f2e3f1c014908b041e415c2d183bd10fe23dc33f809705be4094353906f0ec2117c823406d841e017430480050cfe0b64173905721163e5c812802d13d501ae0fb880e809f19cc3164021841e0c1a00dc02100de01b40358d410136013c46a89191a7a006c04b8d35011e1f549af8021183a1c1c0f890ab054a1cc204dc02109e601ba036c4ed1a7101ae01084f700dd0086047801b012e34d469e824d001a) (ReplayFast.packedGroup 6 0x4616c8aad018200f416c8021155a0cac2da832f0de603cc3918097107e56e40088013002a032c06c9631000a18cc6a58a07272e0d52065c6e70dee03cc16c943b05ca034c2c585d7051e0b546aa95fb09ee13ac06f81ab03d20b841f04097807a2ab419780f3053a0abc065907d012d032e556803d01e61c8c01080d30bae13dc06f82e113ba411c7c48fdd207a166c9dd403d807a13dc056403d841e00f419484f109d6121c167403d89ee008410780d729821c8c01082d901d23854073849b0196123416c85ab07fa182c275803d2306045c5568013087630842aa40e78b42039c48988831cc60efc0168f6e81cf168407340e98b421c8c0578eb111022394073d3990dba04a43b5805f094a40ca070c3fd0079037e056832b1f72083c1978fb1026a3eec3178aad0b6a03cc7e3859b1f7a35a409b8fc501be3f0c24b83bf026a21ec4428851103a03bc1c0816681bf12e405a86bd282213ac7b4898503a6007c6ab877481b718bca60832f01b63f2c7e28fbb09360ca47dc83cd1226220c75840db8c5e0cbc36f94c10b460b84018904b208a126c0ff888111ca0ca48c4902a81973f141709044818b109c78b40af8c5e02bc16c8aad01aa03061f883ff06020302057c62f298200b406b849b092a032c24680ad00d20ca40218939015e3eec7e28fc32a4a16046ce40af8c5e2ab416c8bf9074e0b84057903f2056411c3068611013e099c3578885110620c440585bf018a40f41f4912281af3f2c170904a81ab3dbc1708f88818f043403d40ad818e00748eb80c7015a087a063c023018e112c29280d509e2035a06ac0db01aa017a06dc023018e112c29286f301af19f41b68eaf0035035601180d505b2037c2a6875300464f3400e82d9155a0ca40218d552a4a4dba06ac02305b2031c06f801d00420fd4065c24f05c23012063c045001a006c10d835d011d02b616c82c0808f05d4942400981b2031a000c001009607e2000c20f004200ec02580c7001a011c00280bb080a01942eb80cb00023e2c7ef802b036202b482d872d2172539c82988ef11e23b9440d880310be01d41b180090666057c16681e705a502b67c5803b1fbe06c401f804b065640ec16e901917d202b4011810904be280c1648b1a8003008402580470176032c202859b0076035406b8e55005a21ec442887d1d3a13fc428881d11d215ec2de85bb0ae61f2c396810f036202fc9958025000200248418539036e123426c8487062a40e206bcf751f3600cc39684a116a903562cd804b017600ec19580d51f123dd47c380332bde04d474e84ff10f615ec1c18f2081ab16d4366859b1caa00b443d888510fa13fc42888e90ec615cc391941101aa3f7488e8fe3070603ba06ac1b1265600941c69042819700ec7cb90571fce168c46781b1110a411c16e8025184a4092023c0210076012c006826505861a1401581b120ae465c2d18885017e0024028935120ca42349958025008e41fa063c00d055e0014063883f019647ac9ca803b0042099416186850362415c80680812705032e15780c7107e0014006801d00421a1482b85a30195031e1578005001a012c10780c70d0a018401040c785b2001482b8061018d033e1078f8a819b083c82b40cb9f2e3f1c485900c818f00842d1800d0d0a09947e389fb13e22cf2060c0a3001900160028c30817b001407040bb800a324a05bc005054502ce00281ec815f00140ec40ab800a052a041c005010502a6002827a814f001415640a3800a08aa050c00515a102760028226813700147a94097800a3d52049c005282d024600281a4811f00140d14089800a1f92043c005197501f600280ca80f7001405d4079800a2e1a03bc005195d01be0028dbc80db00146844067800a2f7a031c005198901760028ccc80af0014049802300de017402b839f00c6162c2e48d6500da019a037c03f0111019e3c28aad05de019a036c05d0ef610f4ace406781b24bac5f540638b6a008c3c080570eee165c20b840a80bb1e043bd85650dfa0b5c01180052a8e024a02bc005086a024a027c6850041013693d90388097013401f804b00ae1bf4173802303861c24042804e80af0014176803f0096013413680230112036c054805d001a08ac02b883a80bb001401f80230112036c054809304d6015ea8289d880ab0014135404d84d20132029c00501250136020804d009e0bb4010804b091a0b9c01d82d900aa3fac3b6805280ab013402782ed0042012c24682e705b20154031902920b6184c019940500ba0014019848d078221ec44388852052184c02b9071014e1044213807a80af149401f80bd080e02bcad9808922ea079c02b802506fe06b4037405d8b460172031c03f05da0084026804f0eda018c16c82e7009601b406780af00aa019c2a8406d81b6079c246806d0dba244c40d8163035a06c400b8f8a80db13cc20a4067a032413c010876d0b4213ec7a6406385da0084026804f0eda0b6478d857d0fe1015601080550afa184c80c9029204600cc84d40558dbe0084246805520b6168c019805da26e0f0202ac2eb004212342d08f1b20aa3e2c0fa863d11f2206c0d88162809f0bb4010804b05ce00ec16c8fdd2096405c309804f208e0fe481d80550dbe3c6a02ad01700763f7424684030a4a40ec74780bd1f1206c42d080ab02b2038c43d800b0012)) (q (ReplayFast.packedGroup 6 0x239436c90e30e4641a42da84c1065a0a4484a4009803a0084003801300760fa49b980090d02112c02880070b7e00749b9802100020a940058e55005a162436c94f910f6221443e8f290c221cb43f48851100a23a42178329065e0132005c007054a01442df801d26e600ec01080011d2e3ef482980290016239c47788eb0fd2200c47b9427274201d4039863d223e03b40c781b30afe0532005c00706160cbc82d4009800218ec47c88f5110623a40458f8b209a0a94968400780260074070800707ea415c01d80210b46022c44088e5065240d407080030042168c842832f0dbe423424d9188800f038400e8009041e00ec7e389fb008600840068f970002415c2d18b3d000e101404c81452069000e25d80e100020074010801300760ca4001800d0012002c02c859b00be003c1db808b080a21f443f806511d223dc31d86390af2178c2f286d5053a0cbc0358f9b17ae0312007c00f041e3ef2007c013019e0164063400b803a00ec001800d0026038419480211f8e40d44fd80cd000f00ec7e380131f2e00042d18b3d0116001c005887b039643ec428835313ca003a001c4bb0c2e00ec009801d00420384000800320ae3f1c2d1808b010641bc162805f20fe1254007c32f2119000e00e84bb0c2e4dcc194803b0086004c01083e90006014ca6c82c5086a10dc497800f1f163ef401c903b0052222c0a19019286e112460a8d55002e0824042400f80a610d4213805f003a185c9b980130042022c43d887f0fd2003c7c68f930b7e0f3c24a84cd1f3613e402b815c801f014c21a842700be007430b9373004200b4a13903d20c23efc0a18495203641a405c85b500ae05740904003803a4dcc01d8013004212ec1d58003001e022c43d80890fd23e3ca13905c801f413c7c58fbd209a184404f824480070eac00e937309760ca401d80130042000404b8e97209e3e2c7de904d205a1844014809f0b7e0144215842d04ce028440388f3286a4f4489e863d0216079c34187630a9e13ec5e9889d1136003c418813b02721ad435880028143099c02885bf0fd220cc10393a30d52414c26685e8812f12ec01d8013003a0084045887d011223a482e8097065e41c204bc01306163e3a045c60d119e3dba044c01d00421844194803b0026000443d87e901063dbc7dc8fbf04ce16fc9d18833099a1aa435786b7065e17a47ea4083910a202c018820c80b72b8c63e4059803a013a025c0491bde13e427684e90002008c57580a111b608b491e9131159e0224229804b2a9e0032025c0130096029c194827304ea085c73481412256252c029404980260004a25954b1341010658f83f2807f4edc149403d8cc6213c48389050d1e09e42ed803380260aba017c2bd004900ae04a9110804f1f6c33183a5120a0a94424402580960bba00bc0430cf6040c9a583370f82270a00ac0010175004e00981ef04d200041234013802e004c0f783f107fe100c04581bb01460b2c051801500b2036200ac10524760c64ae64013813a07ba008d47b06610006000832f0026083c00e8021007600440e080db015e12ec02f401180020cbc00e8021002624e4107803b2982035401e8025002a014401380db09760042013c1ad017d00460008329065e004c107803b003a004401080af09f244c484a4025800200ec00e802101aa004c01e802507d2009c000803b09760cbc009820f003a008402f817b015d009e0068001065e007436f8082804b0074010800100760354556832f0026083ca608939015a06b40dc81bf016202fc024941a80270384000c01d0002004c01f802105b20094079934505e638541fc83fd053a182c0068331005e00ac7ee8027162500ae0d8802b04821fec40088050fd220d44728885232e40ec826905b200a556489992350666414c21380c9017900be00682d91f120b747c18027a6e20c0401180b6804b004c01f802105b2009416e8027005e0a7441f9395127200cc0208f971f16303c7cd404185b206c41529057204a42349b881e701c500ce7ba82a51fcd00be0138021004a0b7400080130082087458990191f06406c2d18051036202fa013c021004a0b740008013007e0b641fd83ff001a00bc0ea8b132032409480d8033004d00be14e80d9002e45f402d84f7121e0b2c13b40258002004c01082d91fba40f482385bf004a0fec1ff903b10d600cc38280cb1d510096823859b1f12074402881b1008202fc81d400180260fc401283e907de074400040258026008416e83f1007e0b641f483ef000207544db40138042004c04b802f002a0fc406a803d036200ac0608fc71f76166c1f483e7001a530434288cf09fe22141c68024818300841f880d5007a0b84823859b004203541f483e722462634a60402f8042025c00982d9018200bc170845f1ede16fc1fd83ff1ad2530400686851d521c1414e8a83128500be06082d91f76411c7c4802f0b7e0fec1ff94c110d63a5438280cb853a1cb4541904a81830084028803d0362032c823859b01ba383405f80c0819706c401e80510042117c2cd80dd0d0a02fc00680c187ea530204bcfdd05c23ec201ec06926ee0742009c01100420b6470a83ef07f235a4a6085a301aa00541de8885100a029c1f783df07fa003400981b1179e072c14f8fb2802b3efc170903c802701a405383fd07de122498583df00e5) (q (ReplayFast.packedGroup 6 0x4e3c8e34009800e0004010801b002e0024ad7864b002a0df400e938f001d008e27b8011800e008a006c021001a56bc0084005800a04ba010c0050175007e0028b74803b00144d04019800a024200bc005033d00560028bf080230014654400f800a2f9a006c005190d002e0028164801300145f64007800a002c0008007053a0fbc1fe8009001e0032005c005000e13dc000829d001200ec11a955d0062025400191e7017600f4648845300860032003c00500023cec00b8005000202ec0038071047e219401d8021157d001e0028033000213c40088015007600c400c800b000d005600280110e6a0cac10d84f1003a09bc13880030066000405d801f050e0a240ed8eeb002a08a41fa842303be21aa00fc0050002007c05d401580be1cec39a832b00060a2477590a7046202d4093854b0401004627584f10002005401d8007041e000c0084015800a086c00080bb002a007e1198aed15ce1f340104015800a000405d820f0bd613ac278800300661c54143828903b6007c02f82ab005a25f402c84872752003401b823900a9003e01c8aee800f016c002c0070806001c0798003001e09a4002801b000e005c05383311196012c052953706b20d6c18b91ee801f552c003801709e609a413a80a70136024ca9e8045001e0052003c02509ee001c012c2690045001e003806104d2006c025801506b6036413c801309e600940e882b1074200ac33182f7109e236401380ff01a22b1c08c4027802a0d6c04780268057019c02f807d00de2b1c07582f511a1003e00d835b069a2e641258ba700da4bec84a40078006003c0038061007e232a007c06104d2012c2798013004a00bc0158273133e071400780410069003e00d8b65212a2e9c90f800e800f00cc003403f8082009200cc03f003100be0178018802b0bc400a400985e20022022c3090031010e054801880830c8c00c403d8592006201dd0c1003100e694e8018806f0bc433c403591460062018c285003100ae15f8018801f30641ad834d19b1002e12886cd091a02ec119886515ce086c37a84eb0eea0fcc5768743098a0b1c46e8533248621dc005800e8047006c02283590009001e06c8005803600040118005185e061c61a8beb2b5e521c1b680071aba192a003c04507a20274617896f000d008e10d8f62802b01240048061002a0064617801b000a008c325824323d9008e002823b004a0ac402040158012018400c802309e600ac011802505620052015c01b01ee060c083921f0496048c0954015800a006c3ed804123362e9c8b9812310da273c947400980022fac27b84f3002a0004038800900462dd400c866300560674018802102d605940be9275243e23440a9917307364bd413c81c68063006400080150046030c331816f1906328c0758031006a00dc381879b29c22dec0cd804718e100de0008ca3190605bc00a8071003a008c00c8731009e00f440882251ced00d60618917123a45cc43b8905016609e458a819a8063518464f86cd0e5a00b400183f912fa0aa40c0402d841e000c040402b846a01c40184009802a000400c802d012a00ac0bb84f704b6444411a800900630084aab402b800200b400a801909e600ac64481790fb6146465284532332236401e402b803600045ba8019002a00b4279805f1cce21b48b9838b012a198c27b921902de328c482932f005500b60008bea805313dc025402188a63d2c01e40198036006466380290042330a015c7db1cce0e2c36a887110de246447e87310f3608ba014c02b0033086c000801917ee00d466184f70236086c031800100322fdc01895af005a2dd401483c31cb100c6664811b00c632cc00d845306fe55e2015c02b00322fdc1348036805700ac6634021805a00dc00a811b0c9600b400c8bf70042008c00e803700020d445ba8c4d06fa313c3aa94e1271e172c15a8994805b00641348bf68043046c010801917ee32fc02e835d15f6192c1a88cb100722e2c0bb802d006100e600c8bf7070e00d61348c568043046c6638cb7004200ae1ae80448043008400c8bf702ee00ac01683f311ba21dc018803911760e8c1a88c4d195607ac01a403980322fdc01a81bb2a9600de0008c50806305dc12d819d00fe4442015c08702ee096c00c8bf706a200ac03b402d81ca35bc03480368053000456b402180422e2403c8b81005233041ae84f3155500a61c8845304ae1f3c36a939d0a66192c096958911a21ca43b386810119008603195af0035006614e80630036046c5fb8019198656bc1b6804b06b213dc02240198032006c5fb8021199e0d6427b8afa8043006c1ad8bf68033006c5fb821b06b6331a00bc60b003613dc02283fd001a0d6404e400b80161ee2007c79318f9002e45d834f18b10026a8b80ab081e3562003c00512da061c0b08bf68007000c003801d065e1b7a003c1250076004c003800100120074006802126e6013c03d863b0cd223e4441808a801300ec021800307d20074004814709560654194805300163dec01190e7068e33da005c043028e03f4255832f000600040dc81bf003224bc28a81e3031a00941b540098076004c00380030002007401080091f2a3e2c7c98f6f091e00c430693ab110215f447290e3065e3e6a004c003003a00841f4800700020024831904d20c2123c1528e550b1222042bc857d0c1e) (ReplayFast.packedGroup 1 0x1c00880290006004c00891e70046001c000801f0012006c002835b003a00640059579001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34366 : (runProg 6 (evenMask 217) (s34366,get4 s34366 0) p34366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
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
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h82 h88 h90 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R (R Z7307 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z702,Z4708,Z702,Z702⟩,⟨(R u100 Z1863 100),(R Z5236 u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2688,Z6040,Z2688,Z2688⟩⟩,⟨⟨(R u100 Z176 100),Z3637,(R (R Z7555 u24 24) u88 88),(R u100 Z176 100)⟩,⟨Z948,(R (R Z4873 u38 38) u102 102),Z948,Z948⟩,⟨Z2125,(R Z5368 u96 96),Z2125,Z2125⟩,⟨Z2860,Z6336,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1171,(R (R Z4982 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2313,Z5637,Z2313,Z2313⟩,⟨Z3012,Z6544,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z504 90),Z4264,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1508,(R Z5091 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2524 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3215,(R Z6768 u94 94),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R (R Z7405 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z732 15),(R Z4757 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z5261 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),Z6091,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,Z7744,(R u1 Z206 1)⟩,⟨(R u28 Z979 28),(R Z4900 u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2156,(R Z5412 u112 112),Z2156,Z2156⟩,⟨(R Z2908 u88 88),(R (R Z6367 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z394,Z3868,Z394,Z394⟩,⟨(R u90 Z1271 90),(R Z5005 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2345,(R (R Z5677 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3068,Z6580,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R Z4428 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u28 Z1619 28),Z5130,(R u28 Z1619 28),(R u28 Z1619 28)⟩,⟨(R u49 Z2546 49),(R Z5834 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),(R Z6836 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R (R (R Z7515 u24 24) u88 88) u94 94),(R u65 Z68 65)⟩,⟨(R u79 Z755 79),Z4782,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2024,Z5296,Z2024,Z2024⟩,⟨Z2781,Z6143,Z2781,Z2781⟩⟩,⟨⟨Z261,Z3722,Z7822,Z261⟩,⟨Z1053,Z4922,Z1053,Z1053⟩,⟨(R u108 Z2178 108),(R (R Z5474 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2952 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5034,Z1387,Z1387⟩,⟨(R Z2372 u38 38),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3119 u92 92),Z6628,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u108 Z606 108),Z4504,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1737 u38 38),(R (R Z5159 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z5872,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3260 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R (R Z7533 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z4829 u38 38) u102 102),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u100 Z2075 100),Z5345,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3767,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1096,Z4944,Z1096,Z1096⟩,⟨(R u108 Z2224 108),(R Z5601 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2990 u26 26),Z6435,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z481,Z4188,Z481,Z481⟩,⟨(R u28 (R Z1415 u26 26) 28),Z5056,(R u28 (R Z1415 u26 26) 28),(R u28 (R Z1415 u26 26) 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5752 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6695,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4616 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1801 100),Z5191,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2665,Z5992,Z2665,Z2665⟩,⟨(R u127 Z3292 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7313 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z710,Z4733,Z710,Z710⟩,⟨Z1885,(R Z5243 u112 112),Z1885,Z1885⟩,⟨(R u100 Z2692 100),(R (R Z6048 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z181,Z3644,(R (R Z7563 u24 24) u88 88),Z181⟩,⟨Z952,Z4877,Z952,Z952⟩,⟨Z2134,(R Z5372 u96 96),Z2134,Z2134⟩,⟨(R Z2881 u24 24),Z6348,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z354,Z3832,Z354,Z354⟩,⟨(R Z1180 u88 88),Z4988,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2326,Z5650,Z2326,Z2326⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4292,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1515,Z5100,Z1515,Z1515⟩,⟨(R u113 Z2528 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u94 94),(R (R (R Z6795 u24 24) u88 88) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R (R Z7410 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),(R Z4764 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,(R Z5267 u96 96),Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6110,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,Z7756,(R u65 Z221 65)⟩,⟨(R u82 Z1000 82),Z4905,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2165 108),Z5417,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2912,(R (R Z6372 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5010 u96 96),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2351,Z5691,Z2351,Z2351⟩,⟨(R u28 Z3080 28),Z6590,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4448,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5843 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3248 127),Z6865,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R (R (R Z7520 u24 24) u88 88) u94 94),Z88⟩,⟨(R u15 Z760 15),Z4787,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,Z5310,Z2029,Z2029⟩,⟨Z2792,Z6155,Z2792,Z2792⟩⟩,⟨⟨(R Z272 u38 38),Z3742,Z7841,(R Z272 u38 38)⟩,⟨Z1064,(R (R Z4928 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2182,(R (R Z5480 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u113 Z2958 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4088 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1392 u92 92),Z5040,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2393,(R Z5731 u96 96),Z2393,Z2393⟩,⟨(R u63 Z3137 63),Z6638,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,(R (R Z5163 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z5947,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3264,(R (R Z6957 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3598,(R (R Z7538 u24 24) u88 88),Z141⟩,⟨(R u90 (R u82 Z901 82) 90),(R (R Z4840 u38 38) u102 102),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2086,(R Z5352 u96 96),Z2086,Z2086⟩,⟨(R u63 Z2826 63),Z6280,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3794,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1109 82),Z4949,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5607 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z2997,(R Z6496 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R Z485 u26 26),Z4208,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1470,(R Z5062 u96 96),Z1470,Z1470⟩,⟨(R Z2475 u44 44),(R (R Z5793 u38 38) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3191,Z6706,Z3191,Z3191⟩⟩,⟨⟨Z677,Z4628,Z677,Z677⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5197 u96 96),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2672 u36 36),Z6003,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3318,(R (R Z7093 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R (R Z7319 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z719,(R Z4740 u96 96),Z719,Z719⟩,⟨(R Z1894 u38 38),(R Z5247 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),Z6064,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3651,Z7591,(R u100 Z185 100)⟩,⟨Z963,Z4882,Z963,Z963⟩,⟨Z2142,(R (R (R Z5386 u38 38) u102 102) u112 112),Z2142,Z2142⟩,⟨(R Z2885 u24 24),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z3847,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1256 u26 26),(R (R Z4993 u38 38) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2330,(R Z5656 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3049 127),Z6564,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4312,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5118 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z5818,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3229 u94 94),(R (R Z6799 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z7495 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4771,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2002,(R (R Z5282 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2764,Z6120,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7767,(R u65 Z232 65)⟩,⟨Z1023,(R Z4910 u96 96),Z1023,Z1023⟩,⟨Z2169,Z5442,Z2169,Z2169⟩,⟨(R u49 Z2927 49),(R (R Z6376 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3938 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z5023 u38 38) u102 102),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2358,Z5706,Z2358,Z2358⟩,⟨(R Z3092 u44 44),Z6600,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u28 Z579 28),Z4464,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5141 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5849 u112 112),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3252 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R (R Z7524 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u15 Z764 15),Z4792,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2040,(R Z5316 u96 96),Z2040,Z2040⟩,⟨Z2801,Z6163,Z2801,Z2801⟩⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,⟨(R Z1071 u81 81),Z4934,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2204,(R Z5587 u96 96),Z2204,Z2204⟩,⟨Z2968,(R Z6408 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z452 65),Z4128,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1401 28),Z5048,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5737 u96 96),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3152 127),Z6652,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4544 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),Z5173,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),Z5960,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3268 63),Z7021,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3616,(R (R Z7545 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4852 u96 96),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2105,(R Z5359 u112 112),Z2105,Z2105⟩,⟨(R u127 Z2841 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,Z4954,Z1129,Z1129⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3003,(R Z6520 u94 94),Z3003,Z3003⟩⟩,⟨⟨Z492,(R (R Z4220 u38 38) u102 102),Z492,Z492⟩,⟨(R Z1494 u94 94),Z5071,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2479 u44 44),(R (R (R Z5798 u38 38) u102 102) u112 112),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3197,Z6721,Z3197,Z3197⟩⟩,⟨⟨Z688,Z4640,Z688,Z688⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5207,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2680,Z6015,Z2680,Z2680⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R Z7401 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z723 u94 94),Z4749,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1912,Z5256,Z1912,Z1912⟩,⟨(R u49 Z2719 49),Z6079,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3666,(R Z7717 u94 94),Z194⟩,⟨(R Z967 u81 81),Z4887,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2146,(R Z5393 u112 112),Z2146,Z2146⟩,⟨Z2897,(R (R Z6362 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨(R u90 Z1264 90),Z5000,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2341,(R Z5662 u96 96),Z2341,Z2341⟩,⟨(R u127 Z3057 127),Z6575,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4340,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5125,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z5824 u112 112),Z2541,Z2541⟩,⟨(R u63 Z3235 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3505,(R (R Z7500 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z751 79),Z4776,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,Z5289,Z2015,Z2015⟩,⟨(R Z2776 u38 38),Z6135,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7804,(R u65 Z239 65)⟩,⟨Z1046,Z4918,Z1046,Z1046⟩,⟨(R u108 Z2174 108),(R (R Z5460 u96 96) u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2940 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4004,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1367,(R (R Z5027 u38 38) u102 102),Z1367,Z1367⟩,⟨Z2367,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2367,Z2367⟩,⟨Z3108,Z6608,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4480 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5146 u96 96),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,(R Z5864 u112 112),Z2594,Z2594⟩,⟨(R u127 Z3256 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R (R Z7529 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u15 Z768 15),Z4798,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5340,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2805 u102 102),(R (R Z6238 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨Z1076,Z4939,Z1076,Z1076⟩,⟨(R u108 Z2217 108),Z5596,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2986,Z6420,Z2986,Z2986⟩⟩,⟨⟨Z466,(R (R Z4156 u38 38) u102 102),Z466,Z466⟩,⟨(R u28 Z1411 28),(R Z5052 u112 112),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5748 u96 96) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),Z6667,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4600 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1797 100),Z5177,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,(R (R Z5975 u24 24) u88 88),Z2645,Z2645⟩,⟨(R u63 Z3272 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3620,(R (R Z7550 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z917,(R Z4858 u96 96),Z917,Z917⟩,⟨Z2115,(R (R (R Z5364 u38 38) u96 96) u102 102),Z2115,Z2115⟩,⟨(R u127 Z2850 127),Z6312,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),Z4964,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u108 Z2291 108) u112 112),Z5630,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3008,Z6535,Z3008,Z3008⟩⟩,⟨⟨(R u90 Z499 90),Z4236,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1499,Z5081,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3208,Z6742,Z3208,Z3208⟩⟩,⟨⟨Z693,Z4684,Z693,Z693⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5214,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2684,Z6023,Z2684,Z2684⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z4 1)⟩,⟨Z704,(R Z4712 u112 112),Z704,Z704⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5238 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2689 100),Z6044,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3639,(R (R Z7556 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z949,(R (R Z4874 u38 38) u102 102),Z949,Z949⟩,⟨Z2130,(R (R Z5369 u96 96) u112 112),Z2130,Z2130⟩,⟨Z2870,Z6338,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),Z4983,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2317,(R Z5643 u112 112),Z2317,Z2317⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z505 90),Z4268,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1509,(R (R Z5093 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,(R (R Z6779 u24 24) u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R (R Z7407 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z735 15),(R (R Z4759 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R (R Z5264 u96 96) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z6095,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,Z7747,(R u1 Z211 1)⟩,⟨Z980,Z4901,Z980,Z980⟩,⟨(R Z2159 u44 44),(R Z5413 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2909 u88 88),(R (R Z6368 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R Z5007 u96 96),Z1277,Z1277⟩,⟨Z2347,(R (R Z5678 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3071,Z6586,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4436 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),Z5131,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),Z5835,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3244 63),Z6842,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3527,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z757 79),Z4783,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2025,Z5297,Z2025,Z2025⟩,⟨Z2783,Z6144,Z2783,Z2783⟩⟩,⟨⟨Z268,Z3724,Z7827,Z268⟩,⟨Z1057,Z4924,Z1057,Z1057⟩,⟨Z2179,(R (R (R Z5477 u38 38) u102 102) u112 112),Z2179,Z2179⟩,⟨(R u113 Z2953 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4080 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1388 u92 92),Z5035,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2380,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2380,Z2380⟩,⟨Z3124,Z6630,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z609 108),Z4508,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u100 Z1752 100),(R (R Z5160 u38 38) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2606 49),Z5882,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3261 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R (R Z7535 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4831,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5348 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3769,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1100 u24 24),Z4945,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2229,(R (R Z5604 u96 96) u112 112),Z2229,Z2229⟩,⟨(R Z2991 u26 26),Z6438,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4192,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u28 (R Z1418 u26 26) 28),Z5057,(R u28 (R Z1418 u26 26) 28),(R u28 (R Z1418 u26 26) 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5789 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6700,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4620 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨(R Z2668 u36 36),Z5995,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3295 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,(R (R Z7314 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z712,Z4734,Z712,Z712⟩,⟨Z1891,Z5244,Z1891,Z1891⟩,⟨(R u100 Z2693 100),Z6052,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3645,(R (R Z7564 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z953,Z4878,Z953,Z953⟩,⟨Z2135,(R (R Z5382 u38 38) u102 102),Z2135,Z2135⟩,⟨(R Z2882 u24 24),(R (R Z6350 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z364,Z3842,Z364,Z364⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨Z2327,Z5652,Z2327,Z2327⟩,⟨(R u63 Z3031 63),Z6558,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4296,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1516,Z5101,Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3226 u94 94),(R (R Z6796 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4766,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R (R Z5277 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3691,Z7758,(R u65 Z225 65)⟩,⟨Z1006,Z4906,Z1006,Z1006⟩,⟨(R u108 Z2166 108),Z5431,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2914 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5011 u96 96),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2352,Z5692,Z2352,Z2352⟩,⟨Z3082,Z6591,Z3082,Z3082⟩⟩,⟨⟨Z562,Z4452,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5137,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5844,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3249 127),Z6870,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u1 Z89 1)⟩,⟨(R u15 Z761 15),(R Z4788 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2030,Z5312,Z2030,Z2030⟩,⟨Z2794,Z6156,Z2794,Z2794⟩⟩,⟨⟨Z275,Z3745,Z7852,Z275⟩,⟨Z1065,Z4929,Z1065,Z1065⟩,⟨Z2187,(R Z5503 u112 112),Z2187,Z2187⟩,⟨Z2961,(R (R Z6398 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5041,Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5733 u96 96),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3139 63),Z6639,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1782,(R (R Z5164 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z5955,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3265 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z146,Z3613,(R (R Z7539 u24 24) u88 88),Z146⟩,⟨(R u82 Z902 82),Z4848,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2087,(R (R Z5354 u38 38) u102 102),Z2087,Z2087⟩,⟨(R u127 Z2834 127),Z6284,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3795,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1112,Z4950,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5617 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u90 Z2998 90),(R Z6499 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z486,(R Z4212 u96 96),Z486,Z486⟩,⟨Z1471,(R (R Z5064 u38 38) u102 102),Z1471,Z1471⟩,⟨(R Z2476 u44 44),(R (R Z5794 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3194,Z6712,Z3194,Z3194⟩⟩,⟨⟨Z679,Z4632,Z679,Z679⟩,⟨(R u100 Z1850 100),(R (R Z5199 u38 38) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2673 u36 36),Z6004,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3319,(R (R Z7094 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7350 u94 94),(R u65 Z20 65)⟩,⟨(R Z720 u94 94),(R (R Z4742 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1896 u38 38),(R (R Z5249 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),Z6067,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3661,(R Z7705 u94 94),(R u100 Z186 100)⟩,⟨(R Z964 u81 81),Z4884,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2143,(R (R Z5387 u38 38) u102 102),Z2143,Z2143⟩,⟨Z2886,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R Z377 u24 24),Z3848,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1259 u26 26),Z4995,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2338,(R (R Z5659 u96 96) u112 112),Z2338,Z2338⟩,⟨(R u127 Z3050 127),Z6568,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4320,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5819 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3232 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R (R Z7497 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4772,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2004,(R (R Z5283 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2768,(R Z6128 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3703,Z7768,(R u65 Z233 65)⟩,⟨Z1025,(R (R Z4912 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2171,(R (R Z5445 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u49 Z2929 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3984,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,(R (R Z5024 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2360,Z5707,Z2360,Z2360⟩,⟨Z3099,Z6603,Z3099,Z3099⟩⟩,⟨⟨(R u28 Z582 28),Z4468,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5142 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5853 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3253 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3557,(R (R Z7525 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u15 Z765 15),(R Z4795 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2050,Z5319,Z2050,Z2050⟩,⟨(R Z2802 u102 102),Z6164,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z285,Z3759,Z285,Z285⟩,⟨(R Z1072 u81 81),Z4935,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2210 u44 44),(R (R Z5589 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2976,Z6411,Z2976,Z2976⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨(R u28 Z1402 28),Z5049,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2399 u102 102),(R (R Z5739 u96 96) u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),(R Z5174 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),Z5968,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3269 63),Z7023,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3617,(R (R Z7546 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z4855 u96 96) u112 112),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2108,Z5360,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R (R Z6296 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1141,(R Z4955 u96 96),Z1141,Z1141⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z5622 u38 38) u102 102),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u90 Z3004 90),(R Z6522 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4224,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1495 u94 94),Z5072,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2509 49),(R (R Z5799 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6728,Z3198,Z3198⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R u100 Z1854 100),Z5209,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),Z6016,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3325,Z7136,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z7402 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z727 15),Z4751,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1913,Z5257,Z1913,Z1913⟩,⟨(R u113 Z2727 113),Z6080,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3668,(R Z7719 u94 94),(R u1 Z199 1)⟩,⟨(R Z969 u81 81),Z4891,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2153,Z5394,Z2153,Z2153⟩,⟨Z2899,(R (R Z6363 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z383,Z3861,Z383,Z383⟩,⟨(R u90 Z1265 90),Z5001,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,(R (R Z5672 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3061 127),Z6576,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4356 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5126,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5828 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z65 65)⟩,⟨(R u79 Z752 79),Z4777,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2016,Z5290,Z2016,Z2016⟩,⟨(R Z2777 u38 38),Z6136,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z244,Z3718,Z7807,Z244⟩,⟨Z1048,Z4919,Z1048,Z1048⟩,⟨(R u108 Z2175 108),(R Z5461 u96 96),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2943 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4016 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1381,(R (R Z5028 u38 38) u102 102),Z1381,Z1381⟩,⟨(R Z2369 u38 38),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3109 108),Z6615,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4484,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5147 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),(R Z5865 u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R (R Z7530 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),(R (R Z4804 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z2062 100),(R Z5341 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2806,(R (R Z6240 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1084,Z4940,Z1084,Z1084⟩,⟨(R u108 Z2218 108),Z5597,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2987 u26 26),Z6423,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,⟨(R u28 Z1412 28),(R Z5053 u112 112),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5749 u96 96) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),Z6668,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4604 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1798 100),(R Z5183 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2647,(R (R Z5976 u24 24) u88 88),Z2647,Z2647⟩,⟨(R u63 Z3273 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z172,Z3632,(R (R Z7551 u24 24) u88 88),Z172⟩,⟨Z922,(R (R Z4868 u38 38) u102 102),Z922,Z922⟩,⟨Z2116,(R Z5365 u96 96),Z2116,Z2116⟩,⟨(R u127 Z2852 127),Z6323,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),Z4965,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,Z5631,Z2295,Z2295⟩,⟨(R u90 Z3009 90),Z6536,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4240 u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1502,(R Z5084 u112 112),Z1502,Z1502⟩,⟨(R u49 Z2515 49),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3209,Z6747,Z3209,Z3209⟩⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5220,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2685 100),Z6028,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3351,Z7169,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R (R Z7310 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z706,(R Z4720 u112 112),Z706,Z706⟩,⟨(R u100 Z1867 100),Z5239,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2690 100),(R (R Z6046 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z178,Z3641,(R (R Z7561 u24 24) u88 88),Z178⟩,⟨Z950,(R (R Z4875 u38 38) u102 102),Z950,Z950⟩,⟨Z2131,(R Z5370 u96 96),Z2131,Z2131⟩,⟨Z2871,Z6339,Z2871,Z2871⟩⟩,⟨⟨Z349,Z3830,Z349,Z349⟩,⟨(R Z1177 u88 88),Z4984,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R Z5647 u112 112),Z2318,Z2318⟩,⟨(R u63 Z3019 63),Z6548,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z507,(R (R Z4280 u38 38) u102 102),Z507,Z507⟩,⟨Z1510,Z5095,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R (R (R Z5812 u38 38) u102 102) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,Z6790,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3456,(R (R Z7408 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z741 15),Z4761,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z5265 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6100,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3688,Z7753,(R u1 Z212 1)⟩,⟨(R u28 Z990 28),Z4902,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u108 Z2163 108),(R Z5414 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2910 u88 88),(R (R Z6370 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z401,Z3874,Z401,Z401⟩,⟨Z1280,(R (R Z5008 u96 96) u112 112),Z1280,Z1280⟩,⟨Z2348,(R (R Z5679 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3073,Z6587,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),Z4440,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z5134 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z5836,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3245 63),Z6847,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z70 65)⟩,⟨Z758,Z4784,Z758,Z758⟩,⟨Z2027,(R Z5307 u112 112),Z2027,Z2027⟩,⟨Z2788,Z6147,Z2788,Z2788⟩⟩,⟨⟨(R Z269 u38 38),Z3733,Z7829,(R Z269 u38 38)⟩,⟨Z1058,Z4925,Z1058,Z1058⟩,⟨Z2180,(R (R Z5478 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u113 Z2955 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4085 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1389 u92 92),(R Z5038 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2381,(R (R Z5728 u96 96) u112 112),Z2381,Z2381⟩,⟨(R u63 Z3127 63),Z6631,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4512,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u100 Z1753 100),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2610 49),Z5890,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3262 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R (R Z7536 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4836,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z5350,Z2083,Z2083⟩,⟨(R u63 Z2820 63),Z6268,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨(R (R Z1102 u18 18) u24 24),Z4947,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2230,(R Z5605 u96 96),Z2230,Z2230⟩,⟨Z2992,Z6444,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u26 26),Z4196,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,Z5060,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5791 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3185,Z6702,Z3185,Z3185⟩⟩,⟨⟨Z669,Z4621,Z669,Z669⟩,⟨Z1817,Z5195,Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z5996,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7091 u24 24) u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3392,(R (R Z7317 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z715,Z4735,Z715,Z715⟩,⟨(R Z1892 u38 38),Z5245,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2695,(R Z6060 u94 94),Z2695,Z2695⟩⟩,⟨⟨(R u100 Z183 100),Z3647,(R (R Z7565 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z960,(R Z4879 u112 112),Z960,Z960⟩,⟨Z2136,(R (R Z5383 u38 38) u102 102),Z2136,Z2136⟩,⟨(R Z2883 u24 24),(R (R Z6352 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z366,Z3843,Z366,Z366⟩,⟨Z1235,Z4990,Z1235,Z1235⟩,⟨Z2328,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2328,Z2328⟩,⟨(R u63 Z3037 63),Z6559,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4300 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1520,Z5115,Z1520,Z1520⟩,⟨(R u113 Z2531 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3227 u94 94),(R (R Z6797 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R (R Z7491 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z745 79),Z4767,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1990,(R (R Z5278 u38 38) u102 102),Z1990,Z1990⟩,⟨Z2750,(R (R Z6115 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3692,Z7765,(R u65 Z226 65)⟩,⟨(R u82 Z1012 82),Z4908,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2167,(R Z5432 u96 96),Z2167,Z2167⟩,⟨(R u49 Z2920 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3883,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1324 90),(R (R Z5021 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2354,(R Z5702 u112 112),Z2354,Z2354⟩,⟨(R u28 Z3086 28),Z6595,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z565,(R Z4456 u112 112),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z5847 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3250 127),Z6873,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R (R Z7522 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u15 Z762 15),(R (R Z4790 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2038,Z5314,Z2038,Z2038⟩,⟨Z2797,Z6158,Z2797,Z2797⟩⟩,⟨⟨Z276,Z3746,Z276,Z276⟩,⟨Z1069,Z4930,Z1069,Z1069⟩,⟨Z2189,Z5507,Z2189,Z2189⟩,⟨Z2965,(R (R Z6399 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1399 28),(R Z5043 u112 112),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5734 u96 96) u112 112),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3140 63),Z6643,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4532 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,Z5165,Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z5956,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3266 63),(R Z6985 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z152,Z3614,(R (R Z7542 u24 24) u88 88),Z152⟩,⟨(R u82 Z903 82),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2095,Z5355,Z2095,Z2095⟩,⟨(R u127 Z2837 127),Z6288,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1121 82),Z4951,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5618 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u90 Z3001 90),(R Z6500 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4217 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1491,Z5066,Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R (R Z5796 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,Z6715,Z3195,Z3195⟩⟩,⟨⟨Z683,(R Z4636 u112 112),Z683,Z683⟩,⟨(R u100 Z1851 100),(R Z5204 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2678,Z6007,Z2678,Z2678⟩,⟨Z3320,(R Z7121 u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z7398 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R Z721 u94 94),Z4744,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1897,Z5251,Z1897,Z1897⟩,⟨(R u49 Z2712 49),Z6068,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3663,(R Z7712 u94 94),(R u100 Z187 100)⟩,⟨(R Z965 u81 81),(R Z4885 u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2144,(R (R Z5388 u38 38) u102 102),Z2144,Z2144⟩,⟨Z2888,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R Z378 u24 24),Z3854,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1260 u26 26),Z4997,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2339,(R Z5660 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3051 127),Z6571,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4324,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5123 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5820,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R (R Z7498 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z749 79),(R Z4773 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2006,(R (R Z5284 u38 38) u102 102),Z2006,Z2006⟩,⟨(R Z2774 u38 38),Z6131,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7783,(R u65 Z237 65)⟩,⟨Z1026,Z4914,Z1026,Z1026⟩,⟨Z2172,Z5452,Z2172,Z2172⟩,⟨(R u49 Z2930 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3988,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1343 28),(R (R (R Z5025 u38 38) u102 102) u112 112),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2361,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2361,Z2361⟩,⟨(R u108 Z3100 108),Z6604,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4477 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5144 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5858 u112 112),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3254 127),Z6929,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R (R Z7527 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),Z4796,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5325,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2803 u102 102),Z6168,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z287,Z3760,Z287,Z287⟩,⟨(R Z1074 u81 81),Z4936,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2212 u44 44),(R Z5594 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2977,Z6412,Z2977,Z2977⟩⟩,⟨⟨Z459,(R (R Z4153 u38 38) u102 102),Z459,Z459⟩,⟨(R u28 Z1403 28),Z5050,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z5743 u96 96) u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4592 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),Z5175,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),Z5970,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3270 63),Z7026,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3618,(R (R Z7548 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4856 u96 96),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2109,Z5361,Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R Z6306 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1150 u24 24),(R (R Z4957 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2284 108),(R (R Z5623 u38 38) u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u90 Z3006 90),(R Z6528 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z496,Z4228,Z496,Z496⟩,⟨(R Z1496 u94 94),(R (R Z5079 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z5800 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R (R Z6734 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z690,(R Z4660 u112 112),Z690,Z690⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5211 u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2682,Z6018,Z2682,Z2682⟩,⟨Z3326,Z7154,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R (R Z7403 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z728 15),Z4755,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),Z6087,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,Z7733,(R u1 Z200 1)⟩,⟨Z970,Z4895,Z970,Z970⟩,⟨Z2154,Z5395,Z2154,Z2154⟩,⟨Z2906,(R (R Z6364 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z390,Z3864,Z390,Z390⟩,⟨(R u90 Z1267 90),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,(R (R Z5673 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3062 127),Z6578,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4360,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5127 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5832 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),Z6812,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z753 79),(R Z4780 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2019,(R Z5294 u112 112),Z2019,Z2019⟩,⟨(R Z2778 u38 38),Z6139,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,Z3719,Z7814,Z247⟩,⟨Z1051,Z4920,Z1051,Z1051⟩,⟨(R u108 Z2176 108),(R Z5462 u96 96),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2946 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4024,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,Z5029,Z1382,Z1382⟩,⟨(R Z2370 u38 38),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u108 Z3111 108),Z6619,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z602,Z4492,Z602,Z602⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5157 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),(R Z5869 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3258 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R (R Z7531 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),Z4826,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z2063 100),(R (R Z5343 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z2808 63),Z6244,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3764,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1085,(R Z4941 u96 96),Z1085,Z1085⟩,⟨(R u108 Z2219 108),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2988 u26 26),Z6424,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z477,Z4172,Z477,Z477⟩,⟨(R u28 Z1413 28),Z5054,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5750 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),Z6672,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1799 100),(R Z5189 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,(R Z5988 u94 94),Z2652,Z2652⟩,⟨(R u63 Z3274 63),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3633,(R (R Z7553 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z940,(R (R Z4869 u38 38) u102 102),Z940,Z940⟩,⟨Z2121,(R Z5366 u96 96),Z2121,Z2121⟩,⟨Z2855,Z6326,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,Z4979,Z1167,Z1167⟩,⟨Z2300,(R Z5634 u112 112),Z2300,Z2300⟩,⟨(R u90 Z3010 90),Z6539,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4248,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1503,Z5085,Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3211,Z6764,Z3211,Z3211⟩⟩,⟨⟨Z695,(R Z4696 u112 112),Z695,Z695⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5221,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2686,Z6031,Z2686,Z2686⟩,⟨Z3352,(R (R Z7293 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R Z7311 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z708,Z4728,Z708,Z708⟩,⟨Z1871,Z5240,Z1871,Z1871⟩,⟨Z2691,(R (R Z6047 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u100 Z180 100),Z3642,(R (R Z7562 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z951,Z4876,Z951,Z951⟩,⟨Z2133,(R Z5371 u96 96),Z2133,Z2133⟩,⟨Z2880,Z6344,Z2880,Z2880⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨(R Z1179 u88 88),(R Z4987 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R Z5648 u112 112),Z2319,Z2319⟩,⟨(R u63 Z3024 63),Z6555,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1514,Z5099,Z1514,Z1514⟩,⟨(R u113 Z2527 113),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R Z6793 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R (R Z7409 u24 24) u88 88),Z35⟩,⟨(R u79 Z742 79),Z4763,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z5266 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6108,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3689,Z7755,(R u1 Z213 1)⟩,⟨(R u82 Z999 82),Z4904,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 Z2164 108),Z5415,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2911 u88 88),(R (R Z6371 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z3875,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1287 u81 81),(R Z5009 u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2349,Z5686,Z2349,Z2349⟩,⟨(R u28 Z3075 28),Z6588,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u79 Z556 79),Z4444,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5135,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),(R Z5839 u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3247 63),Z6855,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3531,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z759 15),Z4786,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2028,(R Z5308 u112 112),Z2028,Z2028⟩,⟨Z2790,Z6148,Z2790,Z2790⟩⟩,⟨⟨(R Z270 u38 38),Z3735,Z7839,(R Z270 u38 38)⟩,⟨Z1063,(R Z4926 u96 96),Z1063,Z1063⟩,⟨Z2181,(R (R Z5479 u38 38) u102 102),Z2181,Z2181⟩,⟨(R u113 Z2956 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4087 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1390 u92 92),Z5039,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,(R Z5730 u96 96),Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z6632,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R (R (R Z4517 u38 38) u96 96) u102 102),Z618,Z618⟩,⟨(R Z1763 u102 102),(R (R Z5162 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z5939,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3263 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z139,Z3595,(R (R Z7537 u24 24) u88 88),Z139⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4838 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z5351,Z2084,Z2084⟩,⟨(R u63 Z2823 63),Z6272,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3793,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u82 Z1108 82),(R Z4948 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2241,(R Z5606 u96 96),Z2241,Z2241⟩,⟨(R u90 Z2995 90),Z6448,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4204,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1452,Z5061,Z1452,Z1452⟩,⟨Z2470,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2470,Z2470⟩,⟨Z3186,Z6703,Z3186,Z3186⟩⟩,⟨⟨Z671,Z4624,Z671,Z671⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5196,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2671 u36 36),Z5999,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3317,(R (R Z7092 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R Z7318 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z718 u94 94),Z4738,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1893 u38 38),Z5246,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6063,Z2700,Z2700⟩⟩,⟨⟨Z184,Z3649,(R (R Z7566 u24 24) u88 88),Z184⟩,⟨Z961,Z4881,Z961,Z961⟩,⟨Z2141,(R (R Z5384 u38 38) u102 102),Z2141,Z2141⟩,⟨(R Z2884 u24 24),(R (R (R Z6357 u24 24) u88 88) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3845,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1254,(R Z4991 u96 96),Z1254,Z1254⟩,⟨Z2329,(R Z5655 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3045 127),Z6563,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4308,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1521 u26 26),(R Z5116 u96 96),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2532 113),Z5817,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3228 u94 94),(R (R Z6798 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R (R Z7494 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),Z4768,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,(R (R (R Z5281 u38 38) u102 102) u112 112),Z2001,Z2001⟩,⟨Z2753,(R (R Z6116 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3697,Z7766,(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4909,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2168,Z5440,Z2168,Z2168⟩,⟨(R u49 Z2921 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5022 u38 38) u102 102),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2355,(R Z5704 u112 112),Z2355,Z2355⟩,⟨(R u28 Z3089 28),Z6596,(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u28 Z573 28),Z4460,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5140 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z5848 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3251 127),Z6882,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R (R Z7523 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4791,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2039,Z5315,Z2039,Z2039⟩,⟨(R Z2800 u102 102),Z6159,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨(R Z1070 u81 81),(R Z4933 u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2203,Z5508,Z2203,Z2203⟩,⟨Z2966,(R (R Z6400 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1400 28),(R Z5047 u112 112),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2397 u112 112),(R Z5736 u96 96),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3151 127),Z6647,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4540 u96 96) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1786 u36 36),Z5166,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z5959,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3267 63),Z7019,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z158,Z3615,(R (R Z7543 u24 24) u88 88),Z158⟩,⟨(R u90 (R u82 Z904 82) 90),(R Z4851 u96 96),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2104,Z5356,Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6292,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4953,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2278 108),(R (R Z5620 u38 38) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3002,(R Z6504 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4219 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1492,(R Z5069 u112 112),Z1492,Z1492⟩,⟨Z2478,(R (R Z5797 u38 38) u102 102),Z2478,Z2478⟩,⟨Z3196,(R (R Z6717 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z686,Z4637,Z686,Z686⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5206,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2679 100),Z6008,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3321,Z7131,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R Z722 u94 94),(R Z4747 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1911,(R Z5254 u112 112),Z1911,Z1911⟩,⟨(R u49 Z2717 49),Z6071,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z188,Z3665,(R Z7714 u94 94),Z188⟩,⟨(R Z966 u81 81),Z4886,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2145,(R (R Z5389 u38 38) u102 102),Z2145,Z2145⟩,⟨Z2896,(R (R Z6361 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z379 u24 24),Z3858,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1262 90),Z4999,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2340,(R Z5661 u96 96),Z2340,Z2340⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4336 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5124,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5821,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3234 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R (R Z7499 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z750 79),(R (R Z4775 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2007,(R Z5288 u112 112),Z2007,Z2007⟩,⟨Z2775,Z6132,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3710,Z7793,(R u65 Z238 65)⟩,⟨Z1027,(R Z4917 u112 112),Z1027,Z1027⟩,⟨(R u108 Z2173 108),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u49 Z2932 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4000,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1349 28),(R (R Z5026 u38 38) u102 102),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2364,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2364,Z2364⟩,⟨(R u108 Z3105 108),Z6607,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z593,(R (R Z4479 u38 38) u102 102),Z593,Z593⟩,⟨Z1712,(R Z5145 u96 96),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5863 u112 112),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3255 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R (R Z7528 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),Z4797,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5326,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2804 u102 102),Z6236,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z290,Z3761,Z290,Z290⟩,⟨(R Z1075 u81 81),Z4937,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2214 u44 44),Z5595,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2979,Z6416,Z2979,Z2979⟩⟩,⟨⟨Z463,(R (R Z4155 u38 38) u102 102),Z463,Z463⟩,⟨(R u28 Z1404 28),(R Z5051 u112 112),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2401,(R (R Z5747 u96 96) u112 112),Z2401,Z2401⟩,⟨(R u127 Z3162 127),Z6663,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4596 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1796 100),Z5176,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3271 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3619,(R (R Z7549 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z4857 u96 96),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2110,Z5362,Z2110,Z2110⟩,⟨(R u127 Z2849 127),(R Z6308 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1151 u24 24),Z4963,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5624 u38 38) u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u90 Z3007 90),(R Z6532 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z497 90),Z4232,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1497 u94 94),Z5080,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),(R (R Z5801 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,Z6738,Z3201,Z3201⟩⟩,⟨⟨Z691,Z4664,Z691,Z691⟩,⟨(R u100 Z1857 100),(R (R Z5213 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2683 100),Z6019,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3327,Z7159,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z7404 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4756,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z5260 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),Z6088,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7740,(R u1 Z201 1)⟩,⟨(R u28 Z978 28),(R Z4899 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2155,(R Z5399 u112 112),Z2155,Z2155⟩,⟨(R Z2907 u88 88),(R (R Z6366 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨(R u90 Z1268 90),(R Z5004 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z6579,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4424,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u28 Z1618 28),(R (R Z5129 u38 38) u102 102),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u49 Z2544 49),(R Z5833 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3239 63),Z6814,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3521,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z754 79),Z4781,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2022,Z5295,Z2022,Z2022⟩,⟨(R Z2779 u38 38),Z6140,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z249,Z3721,Z7819,Z249⟩,⟨Z1052,Z4921,Z1052,Z1052⟩,⟨(R u108 Z2177 108),(R Z5463 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2947 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4056,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1383,(R Z5032 u112 112),Z1383,Z1383⟩,⟨Z2371,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2371,Z2371⟩,⟨(R u108 Z3114 108),Z6623,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4500 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1736 u36 36),(R (R Z5158 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),(R Z5870 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3259 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3587,(R (R Z7532 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),(R Z4827 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2066,Z5344,Z2066,Z2066⟩,⟨(R u63 Z2811 63),Z6256,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3765,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1086,(R (R Z4943 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u108 Z2223 108),(R Z5600 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2989 u26 26),Z6428,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4176 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u28 Z1414 28),Z5055,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5751 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),Z6691,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4612 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1800 100),Z5190,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,Z5991,Z2658,Z2658⟩,⟨(R u127 Z3291 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z175,Z3635,(R (R Z7554 u24 24) u88 88),Z175⟩,⟨Z941,(R (R (R Z4872 u38 38) u102 102) u112 112),Z941,Z941⟩,⟨Z2122,(R Z5367 u96 96),Z2122,Z2122⟩,⟨Z2859,Z6328,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1168,(R Z4980 u96 96),Z1168,Z1168⟩,⟨Z2303,Z5636,Z2303,Z2303⟩,⟨(R u90 Z3011 90),Z6543,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z503,Z4252,Z503,Z503⟩,⟨Z1504,Z5086,Z1504,Z1504⟩,⟨(R u49 Z2520 49),(R (R Z5809 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3214,(R (R Z6765 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z697,Z4700,Z697,Z697⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5235,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 Z2687 100),Z6032,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3353,Z7304,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34366 ok34366)
