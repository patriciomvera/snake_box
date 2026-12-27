import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s12866 : Store4 := (node (node (node (node (node (lf 57349) (lf 43435743043599) (lf 3391835) (lf 117661435084864)) (node (lf 13892968591) (lf 1843423) (lf 2953019416) (lf 6376063032)) (node (lf 30239724216359) (lf 66528306077785) (lf 1135043453861691416) (lf 909801896486043656)) (node (lf 68723570860077) (lf 3252619) (lf 136352864600104) (lf 93465468403754))) (node (node (lf 13355786375) (lf 63228026216531) (lf 3178857) (lf 1117010368754810966)) (node (lf 5838675991) (lf 7047274567) (lf 131948911853592) (lf 6376063044)) (node (lf 12483674283) (lf 8255135803) (lf 112162400288796) (lf 76970377756684)) (node (lf 11806492703664705601568) (lf 3522845) (lf 100059853537324) (lf 5369266232))) (node (node (lf 5033271307) (lf 1108007568553853078) (lf 3375481) (lf 74773166587912)) (node (lf 14698111115) (lf 1639378441600868396) (lf 100059853537304) (lf 111058459811914)) (node (lf 1966254) (lf 2105595) (lf 131955086458908) (lf 76972793921548)) (node (lf 118211393167559) (lf 3375425) (lf 119860189937708) (lf 7785349176))) (node (node (lf 9887652997285959254020) (lf 68725718605853) (lf 13690495000) (lf 76973599350796)) (node (lf 2214830105) (lf 17181843694) (lf 117661166649368) (lf 120953259155548)) (node (lf 66524279136281) (lf 8658067521) (lf 112162400288808) (lf 91267250225190)) (node (lf 120410416455883) (lf 3162443) (lf 1117015860944044076) (lf 7785480252)))) (node (node (node (lf 155655) (lf 999912930287337614) (lf 3318163) (lf 1117005965339246656)) (node (lf 10035389081661512728588) (lf 106390194929471084095537184) (lf 123151744991256) (lf 14966227000)) (node (lf 11678310534) (lf 113643749955258445950812216) (lf 136347495235612) (lf 891787497708158984)) (node (lf 68723839311901) (lf 3211529) (lf 1117005965339246632) (lf 7248216114))) (node (node (lf 13356032135) (lf 14698602707) (lf 3178861) (lf 1117015866312949856)) (node (lf 14429642887) (lf 66528037642281) (lf 100059182366744) (lf 6980100164)) (node (lf 59927477723179) (lf 2072701) (lf 13690732572) (lf 909804095509299212)) (node (lf 614467) (lf 3424553) (lf 109963645501484) (lf 108857557303352))) (node (node (lf 11476770955) (lf 66526963769369) (lf 3187075) (lf 1004393985764278284)) (node (lf 10478164998020239958042) (lf 7584210991) (lf 1116994970222805016) (lf 120952655151184)) (node (lf 1499191) (lf 2105535) (lf 100059182366760) (lf 765703203097755686)) (node (lf 117661167575174) (lf 3506497) (lf 138551887888428) (lf 5369266236))) (node (node (lf 13691388045) (lf 139103322218715) (lf 1117010363385823267) (lf 1004423674323501094)) (node (lf 2214797329) (lf 1675407239156768882) (lf 113263388508184) (lf 14966227048)) (node (lf 66524279021593) (lf 8657969249) (lf 1116994970222805032) (lf 891806189405798442)) (node (lf 981897982156300426) (lf 3178833) (lf 109963377115190) (lf 7785513064)))) (node (node (node (lf 872488965) (lf 53331750412305) (lf 3473761) (lf 1117024657037197376)) (node (lf 9731940489) (lf 123709958095008) (lf 102258474024984) (lf 108858027065412)) (node (lf 57727112241161) (lf 17181909238) (lf 13690568732) (lf 747674507715854348)) (node (lf 516151) (lf 3457297) (lf 1117015860944044072) (lf 111055640952888))) (node (node (lf 9740061023700435124228) (lf 1761367) (lf 3441009) (lf 1117005970976735310)) (node (lf 10330573015638421454856) (lf 7315742795) (lf 113254932512792) (lf 7785406532)) (node (lf 1433647) (lf 114852675792889672658419772) (lf 119860189937692) (lf 76973062160396)) (node (lf 178125514752004) (lf 3457327) (lf 113254932676652) (lf 111057922768952))) (node (node (lf 13624369291) (lf 104576584825607806998102042) (lf 3416479) (lf 76972189843468)) (node (lf 1319067) (lf 16040714415) (lf 117653516058648) (lf 122609640079442)) (node (lf 135252682399910) (lf 2023663) (lf 13690568744) (lf 91264834273318)) (node (lf 13490503816) (lf 3195205) (lf 1008919572671741996) (lf 108858899480636))) (node (node (lf 5301985295) (lf 16980386013) (lf 79167790219280) (lf 1004423674591936554)) (node (lf 6509830161) (lf 8121147507) (lf 131955086458904) (lf 747672308692598792)) (node (lf 94905178124558541550600218) (lf 17249050865) (lf 117653516058664) (lf 93465736577066)) (node (lf 121509793849485) (lf 3162451) (lf 109963645550650) (lf 121509793849485)))) (node (node (node (lf 2617319431) (lf 1513262256791076880) (lf 3162467) (lf 131955087179888)) (node (lf 5570256915) (lf 876647) (lf 113254932480024) (lf 6375997508)) (node (lf 32438747504683) (lf 8389615731) (lf 123151745122332) (lf 747674510937079820)) (node (lf 1564847) (lf 3424537) (lf 109962840096812) (lf 6979813432))) (node (node (lf 13422895238) (lf 103367511432038939215052822) (lf 3539313) (lf 1135026966556016730)) (node (lf 3959660571) (lf 68727060930605) (lf 138546786959384) (lf 990900776048754758)) (node (lf 16040452263) (lf 16980590812) (lf 113263388508188) (lf 76972793823244)) (node (lf 12027736550504854511682) (lf 3473719) (lf 138546787123244) (lf 115454627168312))) (node (node (lf 15944059559941) (lf 9224371956933029609626) (lf 3383707) (lf 122604942393356)) (node (lf 1269903) (lf 62129722695761) (lf 136347495432216) (lf 122610311200856)) (node (lf 35737953558553) (lf 9445859000902036996286) (lf 136347495268392) (lf 909818389160493094)) (node (lf 12175328519692063694914) (lf 3342661) (lf 1117010363385823276) (lf 6980042812))) (node (node (lf 11745222795) (lf 794719) (lf 1117002668415320080) (lf 14965833784)) (node (lf 319523) (lf 16712130775) (lf 1117010363385823256) (lf 7305676339897124077576)) (node (lf 35738222026797) (lf 17248952545) (lf 136347495432232) (lf 93465468174378)) (node (lf 120960038027404) (lf 3490135) (lf 9150566947541339553850) (lf 120960038027404))))) (node (node (node (node (lf 90117) (lf 100949364644900102929465358) (lf 3490139) (lf 123158993305664)) (node (lf 1187857) (lf 1827035) (lf 4295196696) (lf 14965997624)) (node (lf 88859811084653856798556166) (lf 66528306077753) (lf 2953117724) (lf 74772159856648)) (node (lf 68723570860061) (lf 3285391) (lf 138551887888424) (lf 4026990642))) (node (node (lf 11208351879) (lf 12470512453668972421186) (lf 3211625) (lf 1008926176720978010)) (node (lf 5838659603) (lf 7047274535) (lf 136347495235608) (lf 14965997636)) (node (lf 11678343306) (lf 16980599003) (lf 109963645501468) (lf 76969840934924)) (node (lf 11806492703664705568800) (lf 3359007) (lf 1008906378532012076) (lf 5906137144))) (node (node (lf 5033517067) (lf 66526963769431) (lf 3424633) (lf 74773166686216)) (node (lf 14698373275) (lf 1957999) (lf 112162400288792) (lf 122609103437898)) (node (lf 16107552912) (lf 2105591) (lf 136353133035548) (lf 76972793987084)) (node (lf 113812943986823) (lf 3408193) (lf 123158724870188) (lf 7248609336))) (node (node (lf 112709673787531) (lf 68725987057693) (lf 13690757144) (lf 122604942688268)) (node (lf 2214830097) (lf 7852679251) (lf 123158724870168) (lf 122610311397468)) (node (lf 35737953443865) (lf 8658034801) (lf 1116992771199516712) (lf 91266444984358)) (node (lf 113813212455051) (lf 3195211) (lf 1135030259721961516) (lf 7248609348)))) (node (node (node (lf 77978150488493595035746308) (lf 1071978770998050958) (lf 3375457) (lf 1117010363385823296)) (node (lf 10035389081661512728584) (lf 106390194929471084095471648) (lf 136347495137304) (lf 14965833788)) (node (lf 12215181446) (lf 113643749955258445145505848) (lf 100059182366748) (lf 74773770502152)) (node (lf 68723570745373) (lf 3293449) (lf 1008923970718318632) (lf 4563894322))) (node (node (lf 1122313) (lf 14631485651) (lf 3244397) (lf 1135030264822464608)) (node (lf 14429905047) (lf 1621361844068098150) (lf 4295327768) (lf 14966128708)) (node (lf 59926403964941) (lf 68727329366109) (lf 123151745286172) (lf 76971183112204)) (node (lf 680003) (lf 3162411) (lf 1116994970222805036) (lf 108858631045176))) (node (node (lf 13624254603) (lf 1549304248956297302) (lf 3219847) (lf 1004396184787566604)) (node (lf 85837127663781805736280076) (lf 7449731119) (lf 13422297112) (lf 6980100176)) (node (lf 31339772796967) (lf 2056439) (lf 102258474057768) (lf 765703203903062054)) (node (lf 117661570228358) (lf 3522881) (lf 131955086458924) (lf 6979878972))) (node (node (lf 1140973575) (lf 14832853197) (lf 1117024657037197347) (lf 122606955561002)) (node (lf 4362346521) (lf 204517216788594) (lf 117661435084824) (lf 7785513055)) (node (lf 1531963) (lf 8657969217) (lf 13422297128) (lf 93463857528874)) (node (lf 113263389532298) (lf 3211601) (lf 112162400370742) (lf 113263389532298)))) (node (node (node (lf 4630585349) (lf 62127843434513) (lf 3490145) (lf 1135043453861691456)) (node (lf 10805715085) (lf 1153045214564941984) (lf 4295295000) (lf 122608834625604)) (node (lf 57728185999369) (lf 2040054) (lf 113254932512796) (lf 747674508521160716)) (node (lf 516143) (lf 3490065) (lf 1117024657037197352) (lf 5369200696))) (node (node (lf 9740061028098481635332) (lf 48934106587207) (lf 3457393) (lf 1008923977966157910)) (node (lf 10330573028833030774806) (lf 7315742763) (lf 117653515894808) (lf 14966227012)) (node (lf 11142328850567594852366) (lf 114852675792889672121417788) (lf 123158724870172) (lf 76973599031308)) (node (lf 178125514752004) (lf 3162419) (lf 117653516058668) (lf 5906235448))) (node (node (lf 13624500363) (lf 121510733439179) (lf 3506557) (lf 1004411577950584844)) (node (lf 1319063) (lf 1974385) (lf 119852807749656) (lf 1004423677276291154)) (node (lf 135252682399894) (lf 2023647) (lf 113254932512808) (lf 91265371144230)) (node (lf 13490503816) (lf 3227973) (lf 1117005965339246636) (lf 111056043720764))) (node (node (lf 9731956875) (lf 16980353229) (lf 112159849938960) (lf 122606955954218)) (node (lf 6510092321) (lf 8121147479) (lf 136353133035544) (lf 747672308961034248)) (node (lf 104466155389082) (lf 17249050849) (lf 119852807749672) (lf 93463052255274)) (node (lf 14765629642) (lf 3277139) (lf 1116994970222854202) (lf 14765629642)))) (node (node (node (lf 4764803079) (lf 1513271052884099088) (lf 3195235) (lf 136353133691000)) (node (lf 5570453523) (lf 942187) (lf 117653515862040) (lf 14965932100)) (node (lf 58827831877675) (lf 8389615723) (lf 131948911886364) (lf 765688906225369100)) (node (lf 11806208975238779568160) (lf 3490073) (lf 1008901980485435436) (lf 7248248888))) (node (node (lf 13422952585) (lf 1108007568553951430) (lf 3277173) (lf 1080987069562355808)) (node (lf 6107144219) (lf 1639378441600868458) (lf 95661806960664) (lf 1004423676470984774)) (node (lf 8781505959233624260750) (lf 17181941980) (lf 117661435084828) (lf 76973599129612)) (node (lf 12027664488512300269574) (lf 3359035) (lf 13691846700) (lf 120952453791800))) (node (node (lf 24740957921293) (lf 1810525) (lf 3408255) (lf 1004418175020449804)) (node (lf 1826971) (lf 13577380161132323242088) (lf 138546787123224) (lf 14966128728)) (node (lf 66524816023607) (lf 2105473) (lf 138546786959400) (lf 91264834306086)) (node (lf 12175256455500754599946) (lf 3162439) (lf 1135024762163740716) (lf 7785349180))) (node (node (lf 13892706443) (lf 778331) (lf 963882480107700240) (lf 122609103093816)) (node (lf 352291) (lf 16712130743) (lf 1117012562409111576) (lf 765686710423339016)) (node (lf 35738222026781) (lf 3187075) (lf 138546787123240) (lf 93465468239914)) (node (lf 14765629580) (lf 3211609) (lf 13691846720) (lf 14765629580))))) (node (node (node (node (lf 286725) (lf 100949364644900102929432590) (lf 3244381) (lf 131955086458944)) (node (lf 44531361898505) (lf 1827031) (lf 13422002200) (lf 14966128696)) (node (lf 88859811120682653817520134) (lf 66528305946681) (lf 4295295004) (lf 74772696727560)) (node (lf 35738221912093) (lf 3449251) (lf 123158993305640) (lf 4563861554))) (node (node (lf 11208417415) (lf 12470512451469747699730) (lf 3260777) (lf 1117012567778066522)) (node (lf 5838659591) (lf 6912794663) (lf 138546786926616) (lf 120952655151172)) (node (lf 102266259726474) (lf 16980598971) (lf 1116994970222805020) (lf 76970377805836)) (node (lf 565315) (lf 3490079) (lf 1116992771199516716) (lf 6979878968))) (node (node (lf 9597722763) (lf 53332287348761) (lf 3449251) (lf 74773770788872)) (node (lf 51131384569869) (lf 7584211047) (lf 1116992771199516696) (lf 115455096930384)) (node (lf 1966224) (lf 2105583) (lf 138552156323868) (lf 990868891083964428)) (node (lf 117661570236615) (lf 3440961) (lf 131954818023468) (lf 7785513016))) (node (node (lf 9664831626) (lf 1567320846489067610) (lf 4295295011) (lf 122606687125542)) (node (lf 4362346525) (lf 7852679219) (lf 136352864600088) (lf 7248609375)) (node (lf 66524816023593) (lf 8658034785) (lf 102258876825640) (lf 93462515351594)) (node (lf 120410282221707) (lf 3244363) (lf 1135043453861691436) (lf 108858899759174)))) (node (node (node (lf 1138823) (lf 1071978770998018190) (lf 3408225) (lf 1117012562409111616)) (node (lf 9731956877) (lf 106390194929471083827036192) (lf 2953117720) (lf 14965932092)) (node (lf 31338833174537) (lf 17181909238) (lf 4295327772) (lf 74774038937608)) (node (lf 532543) (lf 3244301) (lf 1117010363385823272) (lf 4563894328))) (node (node (lf 22541666230281) (lf 1810643) (lf 3285391) (lf 1117024662405972080)) (node (lf 117659959222406) (lf 1621357445551800360) (lf 13422133272) (lf 7248535620)) (node (lf 59927477723149) (lf 68727329366077) (lf 136347495432220) (lf 76971719983116)) (node (lf 21743837250) (lf 3457325) (lf 13422297132) (lf 108858899480632))) (node (node (lf 11476787339) (lf 1794139) (lf 3375485) (lf 122604942147596)) (node (lf 188431) (lf 16175194319) (lf 13690732568) (lf 7248535632)) (node (lf 93696104730989123407757334) (lf 2056431) (lf 4295327784) (lf 91263492096038)) (node (lf 1646790) (lf 3547567) (lf 136353133035564) (lf 7785185340))) (node (node (lf 3154255887) (lf 16980353243) (lf 109960826650640) (lf 1004418177033715754)) (node (lf 6509830169) (lf 204517485224050) (lf 119860458373144) (lf 14966227052)) (node (lf 33539064487979) (lf 8657838145) (lf 13690732584) (lf 93464394399786)) (node (lf 119860459298954) (lf 3244369) (lf 1116992771199598646) (lf 119860459298954)))) (node (node (node (lf 4630618117) (lf 62128917192721) (lf 3514795) (lf 113263389507662)) (node (lf 10805715081) (lf 1153045214564941984) (lf 13422100504) (lf 111057050353732)) (node (lf 1333122667058085896) (lf 17181909238) (lf 117653515894812) (lf 7453232280287582666764)) (node (lf 1564859) (lf 3375385) (lf 1135043453861691432) (lf 5906071608))) (node (node (lf 110510650499207) (lf 103367511432038939215151174) (lf 3482023) (lf 1080981572004216918)) (node (lf 84628054252200188107210760) (lf 7181262891) (lf 123151745122328) (lf 945864779774967878)) (node (lf 11142328850567594819598) (lf 140754468946140) (lf 136352864600092) (lf 891789696731414540)) (node (lf 1630279) (lf 3277107) (lf 123151745286188) (lf 6979977272))) (node (node (lf 7453250302387237781643) (lf 121510733373595) (lf 3539325) (lf 1004413776973873164)) (node (lf 1319055) (lf 62129856946281) (lf 123151745286168) (lf 115455701016658)) (node (lf 1107989974220062870) (lf 1958111) (lf 117653515894824) (lf 91266713321510)) (node (lf 1646728) (lf 3260741) (lf 1135020364117164076) (lf 111057654333500))) (node (node (lf 11745239183) (lf 1135030266232520908) (lf 109960826814480) (lf 14966128690)) (node (lf 15100813457) (lf 8121147447) (lf 138552156323864) (lf 765686707202113544)) (node (lf 137451705688218) (lf 17249018097) (lf 123151745286184) (lf 891806189405831210)) (node (lf 120960038027404) (lf 3359063) (lf 112163609329722) (lf 120960038027404)))) (node (node (node (lf 4765048839) (lf 1513271053890756624) (lf 3260771) (lf 138552156946556)) (node (lf 1237015) (lf 13060808272824844697634) (lf 119852807553048) (lf 115455096930372)) (node (lf 90068884532266470469812234) (lf 8389615707) (lf 136347495268380) (lf 7305676342096147333132)) (node (lf 11806492703664705601592) (lf 3391773) (lf 1116988373152940076) (lf 7785119800))) (node (node (lf 1138699) (lf 999917328870719638) (lf 3309941) (lf 1117015866581385312)) (node (lf 6107389979) (lf 1639371844329750572) (lf 112161863352344) (lf 111057050402890)) (node (lf 16174669969) (lf 974959) (lf 119860458373148) (lf 891789699281633292)) (node (lf 12027736546106338197510) (lf 3391803) (lf 113263120072748) (lf 6980042808))) (node (node (lf 9887580933094851559428) (lf 68725987057755) (lf 3506559) (lf 122604942458892)) (node (lf 1237135) (lf 13577380161132323242064) (lf 13691846680) (lf 7248535640)) (node (lf 31339772715033) (lf 8658067569) (lf 100059853537320) (lf 990883183661121574)) (node (lf 12175328513094792527882) (lf 3211591) (lf 1008926169741606956) (lf 120953259130940))) (node (node (lf 11745222791) (lf 778327) (lf 1117004867438575632) (lf 5906096184)) (node (lf 417827) (lf 16577650871) (lf 1117015860944044056) (lf 74770817679368)) (node (lf 68723839311931) (lf 3219847) (lf 13691846696) (lf 891806191687614506)) (node (lf 1695823) (lf 3277145) (lf 136352864600128) (lf 1695823))))) (node (node (node (node (lf 548869) (lf 1071978770998051014) (lf 3277149) (lf 136353133035584)) (node (lf 44531361882121) (lf 1827023) (lf 13690437656) (lf 14966161464)) (node (lf 12215238823) (lf 66527500640313) (lf 13690535964) (lf 74774038904840)) (node (lf 68723839311917) (lf 3178761) (lf 136353133035560) (lf 5906038834))) (node (node (lf 13355901063) (lf 12470512453668770955282) (lf 3309929) (lf 1135026966287581274)) (node (lf 12282159239) (lf 66528037642343) (lf 95660598984728) (lf 122610311200836)) (node (lf 33538124898317) (lf 16846119099) (lf 13422297116) (lf 891789696731381772)) (node (lf 581699) (lf 3162407) (lf 1135007169977434156) (lf 7248314424))) (node (node (lf 10403029131) (lf 66526426882073) (lf 3539321) (lf 74774576095240)) (node (lf 10478164982626875817996) (lf 7584211023) (lf 102258876825624) (lf 122609640030288)) (node (lf 11289920813158002606098) (lf 2105567) (lf 95660598984744) (lf 765703199876530214)) (node (lf 113263121064070) (lf 3473729) (lf 136352864600108) (lf 111055641018428))) (node (node (lf 13691363466) (lf 15101305051) (lf 4496818216) (lf 122606687289382)) (node (lf 6509830173) (lf 7718199347) (lf 138551887888408) (lf 7785480287)) (node (lf 66524816023577) (lf 8658034753) (lf 109963645501480) (lf 93463052222506)) (node (lf 120410416439435) (lf 3490127) (lf 112163609231406) (lf 7248609368)))) (node (node (node (lf 1130630) (lf 62128917192783) (lf 3440993) (lf 1117015860944044096)) (node (lf 9731956873) (lf 140752589668572) (lf 100059182333976) (lf 14966161468)) (node (lf 57728185999399) (lf 17181909238) (lf 13422133276) (lf 891787500258377736)) (node (lf 516155) (lf 3326221) (lf 1117012562409111592) (lf 108856349261880))) (node (node (lf 9739988966106397196292) (lf 1802450) (lf 3375473) (lf 963883583645859918)) (node (lf 10330428900450345598984) (lf 1621361843598311464) (lf 13690568728) (lf 14966161476)) (node (lf 1351139265865949196) (lf 68727329235005) (lf 13691846684) (lf 76972793724940)) (node (lf 178125514752004) (lf 3359023) (lf 13690732588) (lf 111056580591672))) (node (node (lf 11476885643) (lf 104576584825608357357895706) (lf 3391869) (lf 122604942196748)) (node (lf 86441664369572614215221262) (lf 16175194287) (lf 113254932676632) (lf 7785406544)) (node (lf 135801968320663) (lf 2056415) (lf 13422133288) (lf 891803990382542886)) (node (lf 13490503816) (lf 3178821) (lf 138552156323884) (lf 108858631045180))) (node (node (lf 5301739535) (lf 15101305037) (lf 112159849906192) (lf 122606955724842)) (node (lf 4362346513) (lf 2023543) (lf 123158993305624) (lf 630578718380752904)) (node (lf 94905178124558541550665754) (lf 17249050873) (lf 113254932676648) (lf 93465468141610)) (node (lf 119860593516682) (lf 3260753) (lf 1117002670965456950) (lf 119860593516682)))) (node (node (node (lf 1105927) (lf 1513271053890756686) (lf 3539297) (lf 123158994157664)) (node (lf 720655664502898824) (lf 140752589668512) (lf 13690535960) (lf 122609103093828)) (node (lf 1400875) (lf 2097401) (lf 119852807585820) (lf 747674509326467084)) (node (lf 1564855) (lf 3408153) (lf 95661806960684) (lf 120952453562424))) (node (node (lf 9664798854) (lf 103367511432038939215151126) (lf 3506545) (lf 1117010369023246422)) (node (lf 1946378259) (lf 68727060930667) (lf 136347495268376) (lf 122608834773062)) (node (lf 11745452199) (lf 17181942010) (lf 138551887888412) (lf 76971183144972)) (node (lf 56630687948871) (lf 3424567) (lf 136347495432236) (lf 7248412728))) (node (node (lf 1155085) (lf 9224371956933029675162) (lf 3359103) (lf 76972189941772)) (node (lf 1269911) (lf 70926084186217) (lf 131948912050200) (lf 122609640243282)) (node (lf 35737953558569) (lf 1958079) (lf 123151745122344) (lf 91264028999718)) (node (lf 1663051) (lf 3293509) (lf 1008923970718318636) (lf 6979977276))) (node (node (lf 13892722831) (lf 1826911) (lf 1008916277358231568) (lf 14966226994)) (node (lf 15033704592) (lf 7986896983) (lf 1117005965339246616) (lf 765686707470549000)) (node (lf 1126004372998013082) (lf 17249018081) (lf 131948912050216) (lf 93463857561642)) (node (lf 13758972044) (lf 3424599) (lf 1135017069743407162) (lf 13758972044)))) (node (node (node (lf 11208302727) (lf 1728595) (lf 3309923) (lf 1008923977697722454)) (node (lf 3691192343) (lf 7986815079) (lf 123151745089560) (lf 122609640030276)) (node (lf 102816082649227) (lf 8389615675) (lf 138546786959388) (lf 765688907835981836)) (node (lf 96718788228421268288241696) (lf 3490077) (lf 1135002771930857516) (lf 108856349327416))) (node (node (lf 2885787659) (lf 1108007568553951382) (lf 3252619) (lf 1117024662674407536)) (node (lf 12550627467) (lf 1639378441399517228) (lf 1116988373152940056) (lf 1004418179181199434)) (node (lf 1425552) (lf 115457138689183988937637950) (lf 123158993305628) (lf 909804097522712588)) (node (lf 12027736550504384708614) (lf 3350935) (lf 117661166649388) (lf 7248478264))) (node (node (lf 9887652990688889487364) (lf 53332555816989) (lf 3539327) (lf 122604942622732)) (node (lf 8191210140627507527822) (lf 13577380161132323209296) (lf 113263120072728) (lf 14966227032)) (node (lf 66524279136297) (lf 8658067553) (lf 109963377033256) (lf 91266444918822)) (node (lf 12175328519691862294538) (lf 3227975) (lf 1135026961187029036) (lf 7248609340))) (node (node (lf 13892706439) (lf 778319) (lf 2684583960) (lf 12818513976)) (node (lf 1368103) (lf 2039929) (lf 1117024657037197336) (lf 891787497708126216)) (node (lf 33539064438813) (lf 3227907) (lf 123158724870184) (lf 891806191956049962)) (node (lf 44535523139655) (lf 3359067) (lf 138551887888448) (lf 44535523139655))))))
set_option maxRecDepth 524288 in
private def p12866 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1dc260443388660b7a033c04b00cd11261e58438852b03d414a4445886e0a321cdc39b079110fe16382de886f089c21b4435859604d21f9c3f307a90e8e1698144871b0e341d14415859a0652201c065001a00da1e6c2cd05c10e9e0e08240870301bc045431386be098c14442c1834a2052063c0e7018d00be0d2802e85270634160428b85020a4a039c28300e5051e1d38146837f06941c041a384f60c4a0c9c18d034504ce0c98132837309e414541a7834e06e20c8c1a7037d05360c8814c820b03e4082410381f2040a09ac193026907760d481dc833f06340cf419d831a06720cdc18d033508960d582248377069c0dd41bd834e06f2111c1ab0445093e13d824e840709fc10143cb879a0f2a067c415019d0e7e20a839e87cf10541f343bf882a100a1c9c41507250e6e20a839a871f0efc1c74433886a10ca1d8c43507610eb621a83ac87ef11141fb443b88a2113a200c45108010ef622883bc8837116420d437f88b20dfa1ffc45907fd0fd622c83f4877711641dd442d885a10ea203c42d080d0ff621683fc880b10fc20243ed887e0fb21f2c43f07c90fee22583fa87d7112c1f543a588920e921f8c44907e10cfe22f833e883f116c19f441d88ba0cfa20dc457067d0a7620e829c8833106c14e43a588320a721d1c41f0539033e1d280ce86ff0e8c067400b86fe002a0b7c18f02dd05c60c7817084a309ec128423584fa08d211bc27d046d08e613e8238840b09fc10241db8352076a0efc1a903bd07660d481d8851309e4144442381e6108a14bc28310050836140829683930db40e4413b833204ea104c2870411081e1438206832b0a1c1064151832e05420aac19702a905ce0ca817284830a14120423f850a08fa0a9c19702a508ee142823a847b0a1411e44c1859a1fb212bc28304ad0966141825885230a04148428f85020a3a14ac2810529123e142880688f3065c4074443816610f62078399888a0e621d4c44507510fe620a83f8876f11141db442785d6205c1c6843c80fb00a40e5407980fa01e4007442384f20db4144429384e20a4a039c0c100e6037a209c0e7082e03241d0c3cd07410ebe07983ae851b09e41464409881e0f5e2228442874f0e9c1eb849302b6123a1ebc16702c215721d3c16902be05942604147874e051a1cec39d0a5a14940bc851c876713940168478875f09e41b68289049a18f21cec39d0b6e05ec2d54175832a05d21d3c3a702c605642b143a78af205742f64147898a128c0ab84d881fb03f40a3439d82fe06142f9438b884e10241c54177832a05da08ec0fb007e047214bc379052d0e5612382450c5106be00a81ae871b10241eb4389869a0d0417041a186be0634079818703410e1622483b2805f004c0d7802f0707028c1e841c9831a07221c0c013035d0df61e0837b88b20eba063c2790516031c206831788a20e720f5c04b03d50c4e05d824e84170a1c040820a85db012c0f642c184f203cc0e4828b049b0f24113c4150825072607981a283670a7440d82be8263058c0ae85ea8147112c1c440858f7a0b0438280a3010a1ebc0d487a30f7e06bc1e783d106f60df41d384190712108c0d981310ea6089c0e487a90542093440c41c9805207540e4424d81fa1e1a113c80b0f8104c607c82a302220064081803102620ab20d9c2c10e0a1e8c05180850f5e06a43df81af079e0dec20c87c10cfe1e1c40780fd05ca206415082a30f521fbc3a941b1862e0d0c18940a380261e8a042c085034a1e8a042c7a3010a1eec0d983d5070610ec3e087bf0656202c176409987ea11641ca40858f820b0438281b307a20df41f58389079e0dec1f8867d0d0206c412682530f720b8c11382230012028c04c826b0f66075412d826d04ce14bc30e861701ce0d7c1448805081e02141c2802f073202ca0d8c1b105821c140f681ef03e207f43df87b30e5a021c16c821a83630b04382804b0e5a00443d181a503620f4c1c0838d05821c14025872d00a61db4406803d103e1eca410c32b057d207e008808700bd202e172878685831efc16087a3103e1ebc029804b0eda1cb400a812b101506b60d281ac903f0ac43d187c10f660b6421582bb065a1e52215c1a508560e041e981ac903b0a7440dc4290892106240cc1a905620a7240bc1a503652026159812b05790b0600782c10f460054396809100c90b0640b876d05821cb404887fc85831e8c3df80210f52069c160812d0f290b063df81af07a60e0421587c10f2a0cb440482c0902f1e8c3df82b300421ea40d387c10f2a04a41968815835e0afc409c3d3028710fc21541318262020c169814290230e0c21d82ec901f0bf40558152901b04ac3df43e187c211241e7480b8f7e0acc3d181a50f7a06bc1e9838108560af4404c2d90f65201e17e80ab047d201607380cf05120e8c22c840a90070c8c12b47fd809201923fcc281052d0cee3fe83a684170b44105433986720d0419d4003800e000c3fc4801850e082a3ffc44907c10f6e1bd83da8ffb112421043ab88920eaa1eec3dd07c50fce1c183f28003001c00082a103791fee1be8422876b0e0c1da43dd86fa0f723fcc2b103b91fde22483a68feb0a8c15747f388220e4621a8390815302a400747f1814e003a3f7c02902151fb614181e1041518f60c681a08c6f13cc31e82450c6d1fae3cc82d90f35) (ReplayFast.packedGroup 6 0xe9421082aa807f0a9400283e50cbe08b432d81ab0c9e018432480f90546043c33183030c9a1fd421083a5007e0ac432588410ca90186327865f07ca0d1c1a9830f00c20b6432c40618cc619341f28303050e0a1403e8653054208b432d81ab050a197411982ab08d210841ed83f103220e9201fc0fb0c6500161f282bf000a210406d822d037a00fc33586650d3e03ec09582b30356207434d403f87ca001415f80db037a06cc01f88410ce600541808426807f0f9415f8015000a036c40b83d302860f641c783cf075606940de825b068e09dc1a9828301f600fc09582b30652047402f82c100c20af41d2830d031e05ac22a80b90306038c16a82d7053e03241d0833e837b08b414d81bd04560b8c17386768457005440b83d302862104336812b106a1b1a0d9c22d03661b4417186de837b08b434f82e30d6506ce35188410cde069407d82b3035e0f3c1d282a30542199a06dc841065a06cc33580150ce2205c1ea842d01b619cc19582e881b708ac33682e301b506ce1f28841045606cc06dc0db0dc506ce15980fb0366069421b81bd0da60b8c1c681ae83670acc09580fb0d3e199435381ab06560b8c0d9432d90820f9419683010cde1a8c36c8437834a208440981ae865b1b8c42080da86530acc07d81a5102e0f3c1e983a502860a9c15e40db8d6619cc00a881702560acc1ec82c1071e036c03042bf857e005435742bf87ca0afc40b86ae8207040c17542bf87aa10b411586d7057e1bb417182ea857f1bb4081c3030d0d036e140828304c2145c2ee401d83fe0072002c2a5086e00141f280db045a040c40b82bf07aa1afc361842d05c619ec18182ea857f0a9421b80db0562040c002805705020a0c40b83d302860afc194866882070f941a7834706a61acc33c830f06060cdc416868a800f0a8c00c81110205001600a8697002a036c1588007000a0f9411686650d3e1acc17181b3065a1a2a06dc68707ca0d1c1a986ed061e0c0c1a780db0c0a1a3a21bc3e5069e0d1c06d8353086e1a3c3768687061e0c0c302c175073910de096868d054a096c02b83e506aa0d1c140828505b20b840fb86350c7610dc12283af0c09108e079836d03260934211466983ee09d214cc6750cd21b7a0c8c29b0532064233ec21100de03c433e808a8ccb0a1414382a30542199403e86928ceb0c0c18086828ccf0a14143866700fa1ada334c3070d110a96117822b850a0a0c11541bd850a0a1c15182a10cd201f435d401d803a0a940de43e58cea1aaa005c00b07ca077233ac6db0dd206b41ea842d0d0a0c1433a484586ca0a24204c4090615110e05080ed048a0d7c221828890870f8440b482182562082420c283050e014c0f7483f801a019233ac2eb05ca19d221bc355068e0a04170843709de20a610784f0886f0a1c274413380e204ca1fdc3fb07a1031e05d80c688670dac16380ef04260f1e1e3819285bf10dc16f43c788660f1a212c42d08491936172864c8feb0a1414388290ca601f43fa86488ea70d8418e8752862b0dd418a483d8f760ab2260c0d10981206607a881890770dd441cc30d044b0d441704191844a00240c8481d903a20d241bc301049520d616c82bc83bb010415881dc90670a8400d81bc823b0acc095811c90630d2c1a18336838b07140e5802103a90dfe262837f07811e8e07287a284a707c4129482f86ce064a410c2b3104106661ab834903310f76018838b055900060ff800307ba0002413c2a1055920361ee81dc8707004c40b8383006100ce00d80328c6f00fc02f463385660e92118c2310c66203427542ed856a0772118c2310c6e090c12384ee834f0a840d3425384a60bb20ccc199104d20b619685e480c300fc030416d82da0acc08e482b8542006c0c8482985420aba413c2e1028120960c7831f0835208e1b585ab81de16aa40fc37905290c461b78310875b0eb40c9481b81720c7c0b7481986ee1fe240ac049001d05360b0809f05ea05323f4c2a90f85187e30f87c3060a1fa230fc301060e1f121cac4e3072a187a2efc5170bbe097c28f451784ba098c28b443f855210fa33fc0ed0cfd188607680b489c3203c310824909c1203e121824509c920361248636901713d41318486900f0b4404081948fe705c42aec3bd07851146079845084b30c842ae40c384b2030c09181768edb01bc07182110eda1fcc0444805845208fa199c31d066517e60558240819b0334045425983ca030412c40d984b203644004455863e0c742fc40cb88aa032a229c31d0346114c1994803802a205c02f87c1871e0f623ddc7fb07a117b62f68192841b03d410647b9817603223d9c379051d1ebe07a828a8f5303d4148440d880210323d1c63d01960e7c1e4478784e607ea099c2cb02650a2e1b9828a898b0624262476d84c60d7c0dc444f8312113a3a9c63d066610ec1e14681888a0b7233fc28d087a02d2101c1d7040519f63f9828c833f067c2f6c39b016917ae3f88154889f0394131844e816f02dc064444f842a113a2d5c63d075a022222ac3a108a9158e05e832102e1157605e824e803f007c08442cf859e0b82292c0a1016913161b0863c8983036404b445f8176098422ec31d049d114e1df845288b7039422cc36b0c79115e07a87f8875b0e4c1e4412f8c7a04bc1d683c688a30db431e444f86da18f412681b88897)) (q (ReplayFast.packedGroup 6 0x39c12f81b881e303c4194400985ca00221f8c54f08ea00b425643ef8382088a101c053024507e60bd845a81130f241f38213058e01bc101806f04260f241c9808900ae07e21f6c2130891073e0e081ce87d313bc1f1c82909d10f7e1b080bb04c21e8a15fc06f057d093e0dc840d049d0e160bd845b01721fca186c10d02220c2a173c1650391026e04d82e6815b02b406f4299802a205c3e0805c8297059414c411d89fe058c308410582c6140207ec11d00520af2004c2a30296043c15784210fee0e14082800901f90b8e0c58810849b148c126840881830304007427f84de1ea2138c3450686157a11dc23d047603741a8819484a70dcc138424b859a2002111c077032908660108038842f04dc01441db87da0f7a0ddc015108606ea0d6c3eb07c5069e1ba82e0810f0dd4186401783820642001c1ad002e000c13f82790d5a021c0d383e9042e0b6435441a78ffe0fc40ec869504a6076a043c0170ca2005c001827904fe021c10c83ef07fa1aa40d386a083b7088c34e41a784fa09e441b4087802e1ab413f82790106021c32086a905b2085c1f483db034e1a440dfc021006d06b600b86a9002e000c35286ad04fe09e416c821707de101c13240178006005c0df827d04f20c040d683fb049506fe13f8279035a0f441f5821705b21b720ddc27f04f6076a00bc003002e19140dd86e1037e0f5420382650dc906ee00983f3045a1b5200bc0030dca09fc13e82e3002e00840d683cf07aa0f6c1f884070376088c13286b5045a1ae2171c037010609fc13c82190bb206b2111c2e304f609f4111426584f609e413243f384f609f417183f3102d0996195826487e70fcc11145e9808a012c40041d984fe09ec15881d8834f09fc13e81a683b701040ed40038d6217a432386e70bf2198413f827901221bac16c821707d20fac3ff83d1102e000c360804b00c917e600a827f04f21bac40b83d107d6085c16c86e68bd309fc13c86e7037e0f441f5821705b21baa173c2e701f9077e15881de83db014c0f640e381c2038c23745dd843a17661f683d28b5303bc0c3863c886b01c421a458b8142059c1b680f303260f141cc8102811703bc045458185e6091c185427184e20a3a186c2f90619158617c855f83820e9c06e8194875b03bc016808b875a022a160c0a1048e0b02291c3690a4514d61b783348a570704403452381e20854146451782ce0722270c377051d1256154879885bf0eb404442bf8426208a065c0e30316016c06542bd85fa0af2120c24101090a0e16882cd02810a0616f82be82bf1254140815f02ca17a2140c5ef02ae17f213bc27705020a0a22ac4550a2e1384303451782ca05a426644fd86ca0a22215c42b057513860b184f280cf07c403344c58b22162c123849e873702d41cd819a880b099420283d28967059427e42dd81ca0b7224ac56b0b02056c2af44898ad616040b3849485af0b5c251824309350b5e12482d685bb0b74204446b875e16420acc4970ada05642b044598a9a12340b385588893116416ec44905b90bb602182ec88d3146c107851288ab125c2c381670ad908ae009822a827304e408444278026109a228c7b50ea2044438144418b0215fc124849486ab110429385ad02fe17c21a7c355069d0b7e1b482de888311040c2817b0b51110628781790a4510de3f58792885b0da40768680871703ac0b38408869f0e2c1a740c78176097c063440986d6064a16ec36b05b90fd61b4868087cb03cc1b6828d049a11421dcc36b05b6112422c406380c61fc2069c0d301ba025a11ac2f304690e562e1824909590d561c580eb01ca1222092c35706aa04941ca804d01bd0ec6136833487430ec41dc424184820d4a1a3c0f3051909d61b282f3048609d20bac34702e90ab615687f8872b013c092438d84be18321c5c0f301ce03b4241435389c20e521a7c4d501c214aa023c047008a037a1a3c0d702a50cfe07882110519029e0a98151014e04220dec1bd02e90cee19d8154852f035c14b433b81ae05da120c0a904810cce026812281330264310419f8142067a196c1890a310ca61b2828c864f0d141a8830c85d3104c0dc42d7848a163216ac26f051d0b061798238857f0da41464031803600c441342bd81560552156c0d304810a061408276819702ec0658332854b0d341a2833685371eec0d6429982d2135a149c0250215067e075819e850f0ae430e402980520422003c2a3000e0cec156428586ca03b4124828c850712d412184b28503092412385d684ef12dc2f082450bb100c61c5803084eb1024146423383e207aa115c2e5084d0716050867e837b013c09140c3864e030a07dc0e701f505b6094816c8367061422d41838306206a0d7c26f052106ae07284c4834b06940d7419180ee105208ec2fd0bf1040e07580b281f7097c14440f986da0a4a06dc2b906ba0b72064c34d0669031e07380c880fb105c1e581c880c3097427a404987ea110201fc04902450016152834f068e0a041418005066e09d2002c3e5054a00fc1168061000a1b5c37682e3035a0f542168102800b0d541a382e1068e0d4c18782a504b600141f28285050e0a6403e81c5039901f614082830c5a14d4314862505ae0b64063406186aa0d1c17081f107ca08b41a986af0cca19e434f86970d360b640d582b1061e1acc18182e308d6) (q (ReplayFast.packedGroup 6 0xd341a8801102120c3c01182a501ea0462008c0f30022034c1a88155003207c2008c0d30256048c1a8808302aa004400cc32702bd00462f8874700220062091c0830df61dec3a4801b070604343b740f3822e080c19981f7012e0a9407a812e803b03cc09e800105c20d44169801d03fe0c3c0dd401d803e080c193801c824317740d240f381e604f400082e1064e0482079c20d00020b84193813d0322000417080f305a60d4400f8133037617dc091812b03b9048e38d81230edd04ce08b820303ee0734097c61702661852079c001054a0b82000c13d05a60d6c1a1837106ea0de4000809102ea04bc38787e500ae1eb408981d101e504be100817681e715ac2bf858301e6061c09742018106041e0e8801b0402029c0af81070f4e0a843aa42018fc600bc3e1417783a208043834175800202441ba837106820d0c09e82d3007e05dc120806383a2020c14d817508861e3c03181428537057c08387ab0f3e1d3c12ac0130031090637c81290e1105de169813d03220d0c1a0834906e20dd41bc80010122023601f808304aa074414d8177011a08040c581db8eca1e743c682b3035a10ac3c881db0f2d05de04180d704020904006810902ee0d543cc878d0e9a0a86088803085370744100876b02521e4a12ac21d03a2062a10ec1d10dfa0806053815e80c7018c22a401982220062000c13d06860dd416980010402034c0e8821b02861eb210dc0d3010607440a9815f0e0e1cc43e187a70f6e06941e783d107b60fac415821d101e1efa100c01f003a080c0dd81ff8ada1cc200ec08303ee11543d687b70f6200743aa4001827a06441a1834106e20dd41bc8001023106f609587688233130408c820303a2034c0de814303e106f610181d101a615b40a1c15302bd04660e881f70bce185c30a8133022e04640bb85f4800304f41ba80010243048410181430e3a04a439a4143825604b43ba412183ee1154393812d0f1d013e0de812080030b4c09e834906ea0de41a1835b009e00041018143037607c638d81dd82521c8a0ddc0a7028d068614d82aa828704f410182d3025604b400f87790ee6048e150812b034a0d641e887fb055615b4181810f0e95000604181f70246007c0a1800108aa1ca2000c001003a07c20a1c083025a050c2c287c6828704b41f084550f2104ce2f385fb0c3a04cc1be81a08247007c0918719003a1cfa091c01f025a1f541f0801d0ec5013e0ff804f040617fa027c08f012a07dc00f8531009e1c5c087872a809f07dc09685ff0106048c01e804f01be02743e987c9002a205c0dd83cf07b20f4c3ff838f028601741a782b103ba077c15d820101760c6413082e90c0507fe3a0812d0fad07c638983dd0e2906b60ff821b035a0bb20f4c16902c614b20edc04b03e209540f4401d803a07fc0ed43dd87ba205a2b3c1190acd00be1c1802f056b05a40b185fc80870ad4021442b865610aa021c04303fe203400e45ff8bfe04b4094871e8bff1cdc09587768bef1e9c392812b0ecd17c637a870702561bba2c2c1ff03ba06b410d44b3896613522b6c56d025a049c3b8456d8f3604ac3b24531892e16142c380e70ad9110e22185ff030217c219bc371066d110e0c381790bed0c2e1b1830a860f078c400426384c6110a180c72d06021cba182c531060e1f8418287d8860f0c0c18387da8063004c01845318f3a1e64180879480130c0c0044527801a048a023c0ab008e003a212c36f066d062e212818b0a4d10960c381850a6d104e0ff883303b7076c10d43dd87a207fc319418b831617fa1acc83d0349006600c82a307b90236049808d01bd079606081e500a90976131825d0a61039e31d828480f3039c12484fd0176104a012c0790275008e012802301bd0bde02780de850f16ec056c2870c31001600280ac808f001402342eb800a0d6206fc00501bd0abe1758425055d08de16c88088443088417b82368c8b03b417988448c8707541a9463982ca141a030c06109d910b6122842c852b0a542a2825d0a790a5612f82630c7109a61348294876309cc118426d87620d0c136419f848e067a320c0d50ff1032e13080ca8b57016c2d5463b882e0f2c28b429780fe003a136c229100a09b414b424f8176039c127439b81d60e6a319c3eb0435148e0b2852287630c8c1d8424d81e60932001c0030d3118b600186428c57000c365462580061b22311c0030cad188600186cc8c0b000c35e45f980061b122ecc0030d9d0ba607382e88b5301dc40041a384be068a2c0c37905a9157e1b085a88abb0dc4170408b80de022a23ac47507910c6e0b282a906350fb607783ec875b058c1d6444981e61122299c35d05720cc2291c2a90a450d2e073826309f90c461a583108a4703cc10782c7063501262c080490581040e1228102883304dc0a043c78c5614cc130862286ff09c41e6431b86d60f1a03ec36d00f90c660c680bb06fd0c2618d83190831056e17a815b06110d1e075840880fb01f41a344ff86e60a5207dc36501f510f621e84fc8207028408144c5855216021f6c2c707d90f7e0c483de88eb0e7c22dc0e50f71060e2ae818287c307fc0d283e103b90fd616383f4884305a40b284da82c3092404f81610c410b5e16b84c4881b014c0fb4099848605a4050809905810ff61ba8087079a072a1fdc2cd0395092e03b824a8653) (ReplayFast.packedGroup 6 0xd74065412786021cca092c3b3005a092423b4123891e1fbc149823c8227044c09f411d8c0213341238606823318c4317824709d1044e0008140821f07b4105410d8a9e171c15485c4820f13c431a82470c7d041626784d7041e1352081c209040e201c06a80dd0249040623784f1042a13ba064c101094203242bb41018296047207ec1050c25005e00b815881e7150429c820f0a7d03260b38592818700bc24440b58a820aa42a140a988de11f4123847a814f06142d5409f84be093a049c0e50125025e1b98268812709ec18c408d86c610fa03cc2470b15017e02f82110c620924274405f88de092423e403f81261162013c1f703de09ac0fd40178262005a00ec027003900c60b2816309ed009e259816302d2183a00ec5750b22059c24f4017899a055c2614007815208fa002c25f00f1000600280010a9a001c00b850302f6152c1928336802f0004002854d000e156c0c48502800b000400b85ad041a005c000883b0126041c018834f002e20ec08380010126001c09e8097014e00740c98423078a0f041eb837b000a005c0838001012616ec22580268063170c02a8422803b017c0b180a703920f2411380c30b920c4c2874017841a04f4000883b012600742db84ab0b2e16d412480ed0a1a02342dc805509fa00c42058017007e0dec21a85b0806300042d984ab0b6a03b42db8249027a165c27e8031081e16c41fb8191036a0b02046c249027a00042cb834b04c6103c2d983b708f200fc0a685a080ab096c0464031895616cc05085b501da16dc124809309fa00c4207840b07320dec05a8111086900fe07f8101057a168200ec0011076024c00e803f0846096c02a808d86e203242ae40558002024c0e483c106f60f141eb839908460db4003813d00be040c04f8017000b03f404680550b3e175400285a680ab0624197815b0a1500fe0008093027a17842cd84b5007e0d9c0758017032617441e082cb00e20dec09a80ff02020af42d1401d8002024c09e827701fa005c00e85e10b3612d42d185d1020201540a6401d83920f041bd808d04920074253408d8b3a1694080808c814f0cb42f1409f8a2a06242ed409786ce0d842f2403f807e04f400085e10b3612d42eb809706ce03ac1798193078a0f041fb83d706f60b0418681b5086a06442e840978bc212d42eb836701d602842f6405f89720624240401d89620014254400780be0004246800100be153441d855906ce001c169808301d6059c31e83c106f6025c00e40078002017c246800710761562003c02b0002017c2a68167014e0d9c079819f000e0f042aa854906f6025c15e405f80be04f41698083021e027a02fc091000220ec0498723027a020c3c68015034a0f641c7805f0c6e01043b282030f21027e00082d3010616b408684ad02c6027a087c10d00520742086c01d021e1c2c086875e821f044c08786f2803b1e6400e86fc820f0004106806281e70d9c0ce40c3895a170c12285be813f04f400080ff005206442de84ad0b5a027c2cc4097800204f404b8546814f0004124820d0aad027e075843506fa066a04bc0ff005210d40c885528127024c2db8163096d024e0b28169095502362ce84350ba5018e1ca85c680ab0e8421a4027804e16b421185c2809f17242d6850f07be170201fc001041a09da018c2770b6a16cc2db8645095500be15a84cb02ca1392013c3c704ba14dc12f8626804703d404b401b81ae01543f8401982ce11aa008c2a30341001e04f839a800b040421a400180320c5400380050122006409e800100520b4c041801b028e0044017401b857a05542f580270096092c0e540118022008c00d402f8eaa1f0c38382550f4d008e00e81290e8e09543b3401d8e9a09543c6401b8ede04a43cc40118dea04a437e4007800a04f401f40059076001c0028019027a000401481ff02a2051a002c019062a00140698019027a00040148155002100661a182248023004400281d5027a080c12580010a4e071a002c001012a023c010801907f6072c170824b0692001406f8051001d0016000802100320fec1708343011e025409e80a701ae00041fd82e10692001200cc00100420ff4003813d00520af4008c1470ada07c2003c389027a013a000c00105c20044048800700320744152818b0fa100660088091000e0004170813d05a6020c0e8801906a20c9c0834019854a062c386400780020b8409e801101220d341a882d303a20a94003801902521c241878062803300fc0c58774800f0b4c09e819100020b8400880910126006415281d1007e0d5c1a68351010600740798129000e042418780230062006c119881f0119006e209801b0f8e00bc0ed40318f9200c40898792800f04a415981190826048c025823303d607bc06181270222159c00341278ec21d5c215875c82471d6412a87c682331f24150875a81e704f400082e10022024400e801b054a074401f835101060c3c0c58773005e1d9200ec1d1007e00740948351064e087200ec2a503161bda00cc1d1007e00643be81290f9d0066152803f0106062c3bc87d70f961f8415981ad08561f5411987dc802300041708191027a0b4c00e801103a203cc00c873d0efe049c3e8401986a20c3c10d4011803a00041708191027a0b4c069835103a203cc008830f054a050c0c581bd0e6900460e884c106ae)))) (q (q (ReplayFast.packedGroup 6 0xaa40b48165084218ac268831f05e6010c20d842f05b60ae401f404382ca05a416182c70592008c25d820b0102079c021409980f600bc0d880fd0362115403d80cd03620254089803f0302000406482b90186008c04c80f1858e083c22440cd800206c40648113007e0ae403d8147057a136430580cd0186008c16380f1003a042421640f1819a02540d740cd8362115204cc1af003901ee0d88147006a003c012802f00f6165404c8568804b00940894099894615e40758147057a163413e800101920d7418f817d0c7a0f041e1843b007e0ae4299807d01620ee416182c7025202642c440b186ba0abc162829f104901f6172810d0a1101ee0d88035001e00bc03d857b028e0af42b882f304fa00040648113007e0ae405880250aca060403e4025804a047c1a8834d067502c600082c3058e04a42b7809980a616a203ec31f06c62094217844d05b60c0c198407b800206c40648147006a003c0178167094a044c03d8129004a045c248831f070a11fa03dc35102a100be1528001025206c401a800f00a60244017406580020412027c1af05ad009608f80248093049409840478902011c28c80490a0614340b18511009e019403e80f9048a096c2ef851500ef08a4117404f808e1464076804f0a36012428f850306be143409a83c90726058c28780f108e2026410a802d0702092412285130a3a158428a40658a1e013c28d8049008e1464078820f0a2602c403b87ed0bbd013e027851d01e2069a027c04700f614340b380470a32092403e40498a1e011c28c80f1025e1474024851500ca013c00083ef08d10196097851d0a0605a4023851906ca0194076828d081e0f5c066851b05520c2c19e8280819b011c28c812f0a3a0d9403280ed051a10441c8850302d20004238802d019a19fa024c50302d2011c28c836500ca03b40248275038a0aa401681108093140c0b480470a320d94078804f0002146c154820f009104be188853504e61442032c0470a3203c412482450a3a14541b7831105f20664175404f88e2011c28c80f10a1e085402785110a3602c4032812e826b058c0c940498092144c0da8222808f011c089408984b61382023c0890746011c28d40898a1a022428a80010a360dac2818163068e0f141eb8819098a1472044c13b0a36022428e850f103211c407881310a26084c037850d06d604d209dc0890a3a03c41bb82e08113022428d85810a2104d61d68502811302242884131838209c43208194811314340b3834701d6143c16a827f04de09c423880890a2503c624080f1068a0b5428840f181e20c9c28e40f18a320924078851b059a04c428940f1826a11c410a80f0826b03b400083270a3614742818249026a0a0c289413586d2083c222808c824b070409240f181e2092424040f181e2105c1e5850d05ce140a099c1d703ed04c6000847106ca19f40168502824b0d141a882ac8163146403d851b06d2085423883ef09021454076824501420a242078399024a02c203dc07b0901042e085840a80f70004027850f0a3201ec28a81c1039901ee0e68503059a000423881b500f6069c28e4065859a020c2f48064825f096c09781e103e904be3c385de824b00ac00341118a36000423840b3849203b421e80b2821f065c0a3410d830606aa085c3ff04b10426084860e81a7034c28441098c12083c308400980121ce409687ca8013042409687250e761c4c004872082131d5c3e6878b00121e3207bc311084903d61c6852c8033058c00c40d38b1e097c2c840c385a2020604080638386018a056c01b02a5026628685190a3609342384043821e010a036c1cd037e0752014c20b005201b2031c063032902060078063060d01fe30b86190c3617ec2be85230c2901ee016809880db082403f810880c701ec14b40318fde0732011c0310c1205a4011404d809a0bda02bc4f3097a1334243836700da029a027c51908e20844289401b81ba006a011c031099d001e04081d5028a044c031800701ea0a2c01187a900ae099c02740818096001a031c00700c60ddc040845702890206031800706ee20e203ac4f108de084c274402380ea008a031c00700c61ebc000808108aa07540c580ad0f350206003827f00c7001c0a2804b8226011e1bc82ce808b10340074007836201140238007007e075408687bc808f06c40038001008a00fc38281d507e101160d8800703aa018a021c2d10085001e0d881d5000e030c0424043810204ea017c1f708a9001e0d881d5088200bc00380010332010c0d881d506a6011407b8122808b20fc023810a808706c40ea8353057a051c02181b103aa1104069812e808706c40ea83530362001c15e800100d20754220805700021ff441f8065008a012c0f9827300860d14098404380020f340e38135024a010c0b481330c51010e08884510dfe1c0402186f0826b11b424284e309be1db427341318276044a07bc1370225011e07b8046800f001c0d88130800f06c40a38006826709240ae85ee826311e432141298226051403a813a82231dbc37a81110e8d034e069812d025104be39786ef02221c42091c56d03e21cc2003c00701a607540c540d38f1a1e7437e830504561e0a003c1b106720a94418822d0762048c003823f001a03740a281130276205406941298c3e1c1c3d387c5084e0b943c440cb8572) (ReplayFast.packedGroup 6 0xd1c24340138a5218e400d40118a5e006c0088473002614fc294848702ce0924073824d0422150429c8015003e148200ac1c1082a037400a401f802211cc009853f0a52006c24380e7042214e40e08517078a0e640b0802b03a5005617e83a68027094c00a401180020044009834507de03cc3d780158a8a005402340138022000422b80f307de0d3400d84870a7e0924018854106c6007c27e825b0a520cd4009401f890e006c20b83cb0a2e14a2008c01b000215041b18487003e14fc142841707960044283401f803e00042a080490f5e14e42a282c701b6011a00fc4870002150400d843907960e2c294401b8362150a00ac0150a8200043d9837908e614a4133855f031a0d8429e83c1063a006c00182c305c1006e043854305ea11e42904015809214e42948487057203ac0c383ed08e61ea412d82670ea614f2009c0eb02ce10241e482270a7e092400f8289052a01e429785390a760704114823a8023006c29440038836000c01e80150c461884008862d0026205c1e787ff03b2019c3024011802a0044311403d8bb2188400a86230c4a000c132840707aa205c009862d0023024400840158bb2188400a8625065600f400140158bb2005411685f8802b000c00a83f2807b09ec13c84050349005e22a801705f60c5201bc0ef05bd00d610a83e4806303b4070853e805f0394266402984c211d2012c4ed09e2121c23780cb09e9002e0d480410015008601082190047001401b401f841e0a1200ec1690fd1006e0758134803300140e740118806001a004c007000b0244002801900121cac397873105b20042004c091000a00740918005003a06640488019012a00d4007803d00a601340fb809d0036007c00487a6803f000427880050056020c00a8817079e0f643ff838f00ba038405781b1072e18fc18b801f0f361e4c3c881df018e048200fc12d018a1edc05981208037020c00d8437002a04b440b87890f8a0f5414c82e505c5007600280350122007c00e80010106200c00d80450b95007e041801d10061e843d387850ece1e9411b8429075605b43c6401d807a003a00dc7a10f4e0b643d240118e5e1c4439281270021006600084190362024400280310032048c23c82770109006600c8091000a048c0d88001003a07ec00d8046803b06c40028001008e09bc00dc5cf0aa216bc2e585cd0312125200cc095051500160d8803f0362051c0028479003500160d88095000a007c0b480290032000422a81af0211006e0d88019000a007c0b4860b003206c4002801f02d200d404a808f021e006c06f80c10c1a0244012804303d200040648023003a06bc22a402386420da404f813308a9006e00f81b1000a07a4070803501220094021816b02d20e7400084190052008c00c80c9028e006c0eb802f003a09141fa845505721e1c309402f84a61ea4133807a8053001400f8169003200d404781b1004a010c09c83ef0052182c01f81d702d205ac00080c903d20e74017801d0f5e013c03d402f81c20da412284550fda03d4306810b0511007e00c8005006a02440d880250086000406484d90552120c089803f083205fc00f852b04161344017801d04861e043a1812b0fcd00be0eb87af005e013e0f3800e803f009400081b1000a032400c84d901fe00ac011801f08aa09fc032401f8552023421883a9022900660d8800502ca058c2458035001e00040d880c9006a023c04a8091004a010c0fc83c9077e0f040bd80e5017200140b28163021e051c23c84f904fa0dac0b5818f003213ec039809d019e007c09b821700a6040c25f80710045007e0f2845480330eec13e818f028e0c842b181170032006c0eb81a308be007412985008033051c08780df02a60144177802908360b1c01140058362051c002801908f2126a00cc0010362032400284a3006a023c0488025008609f41798113026e003c23f849303f20f0400c84990186115200cc4a306c6063c163841b08aa0c840f2849c800b06c401f81b1003200d40128043000a05fc2824005804a000420c81b1019200642bc836308ce119401a808f0122010c0c781470292001404e87f10156006c2b881d704fa091c179845503ca078c2b9856f017a0c84163841f083a0ef420083f902e205bc12882c10442046c04d81b7076a0a72002c1b108aa00640d88035012a023c08780df0a0a03042b9857904fe001400e4019806a02540d880250086063c00080c9028e059c1b5801901ae03042c7850904f60c840fc83c507820fdc23c81530b1a0bbc050841b003e0b1c2c488070b0e06d402782388033059c04881b10002032400c803f057216543c38586803306c401a8025007e051c04a808f021e037c055814f0fe203ac00080c906d6059c048804302f2106431e80ad0792075c1df807d0b2a02040b382590b1e025c16b801881030004064825b09fe007406980f103ce162203ec00101920dac07581790c7a0f0c21d83c102ce051c04a808f021e037c055858d04fa0c7c299807d01621f7a021c043010215a42b281670921010e0218081801e000405f841902e500be26c84db0906134c1b1802e80f7058c0b481e90c2618341ae802f8572098422940258362051c01a800f004a01ec01780438086058c0b485f2808713240b284c6805f01ec0d88147006a003c01782bd000203240c7809906c6)) (q (ReplayFast.packedGroup 4 0x13d426681ab07920efc0eb845f09da005c00740258022005427a84cd03560f241cf818904b6099c22d84ec8047004400a84f5099a06240d587a90052006613384ec800707f401784cd002a13d400b84f108c2118c237807500de0b1c1ae818d0356022c21982dd063600dc1e483c1054e0adc02c83e7040a00cc1c380a3074a0c241788002802b137412980f7095e005c27884cd09de0064237810100ae00440c2805b006a00542958230803313bc07b84af002e13c4266836b002206cc1e48227004608c400c83e9065209b4276402381ee13cc00884ef095e133400b84f103660f24113818501f60ebc1f284ed04b60f8c19182a501b2018c0274017802e133402584ef06da000423781c90792089c011833f09d20b342ae804b09de1334011880b0845008e02584ef099a07241e4822709ba0db4000846f01de20ec1188023004a06e41bf805e804b096c03b80608047012c41d84ef099a008c02a80f880470dc400083cd00bd007e03780a70021006e0118038801f02a4083811d0866003c0f38118802b1334278846f057e13a2009c025095d004600d8013002a0004239848701d2004429d82470a0e00b42928399078a20bc2944015802214ec00d8015048e121a00ac01b05fe141c05a85410026004429d82f30616111c1e585290026) (q (ReplayFast.packedGroup 3 0x440118015002e11bc00184f109ea12bc00980690572016c13387448007022422a801509ea1334001881908de005c278835d001613a403a801f095d002e00a84f5002213340d583c9077e0e7c0c484dd00062064071846f08c207f402484e109d6096c05b800f04ce13b41ef80bb08ba006402c806b001500660d583c9077e0f7c05d845d01260164052800a801f096c008801509ea13340c480031032038c3a98018800713cc00884dd002a13d400b84f1099a06ac1e283c907ee0efc011800309d201242758025051e0a441a0834501a203540318801032a075c0da845f09da095c10f8235001e0aa424b400f802a) (ReplayFast.packedGroup 2 0x70002000c0364001800200ea001c007000306c4048800103f609bc0044001800a15f400280010c32000c30d801d050e1ebc004c0050002024400481130042201c013807e8013003400d4003802e13c400a84f5000613bc2668011089e11bc00484dc8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12866 : (runProg 6 (evenMask 217) (s12866,get4 s12866 0) p12866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84) u86 86)
  have u114 := (R (R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84) u86 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u122 := (R u90 (R u82 (R u74 Z1334 74) 82) 90)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u73 := (R u106 (R u90 (R u74 Z495 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z501 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z504 74) 90) 106)
  have good : Claims4 f s12866 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1990,Z3735,(R (R Z5719 u38 38) u96 96)⟩,⟨(R u79 Z346 79),(R u127 (R u79 Z2437 79) 127),(R (R (R Z4905 u76 76) u78 78) u86 86),(R (R Z6475 u92 92) u108 108)⟩,⟨Z922,Z3085,(R Z5056 u76 76),(R Z6821 u92 92)⟩,⟨Z1509,Z3322,(R (R Z5275 u36 36) u84 84),(R (R Z7480 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z118 65),Z2095,Z3793,(R Z5777 u36 36)⟩,⟨(R u15 Z519 15),(R u49 Z2597 49),(R (R Z4934 u76 76) u84 84),(R (R Z6551 u98 98) u108 108)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R u63 Z3140 63),(R (R Z5118 u38 38) u78 78),(R (R Z6961 u89 89) u98 98)⟩,⟨(R Z1630 u24 24),Z3458,(R (R Z5341 u86 86) u96 96),(R (R (R Z7645 u92 92) u98 98) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z2240 u108 108),Z3858,(R Z5991 u98 98)⟩,⟨(R u79 Z659 79),(R (R Z2779 u38 38) u50 50),(R (R Z4980 u76 76) u96 96),(R Z6627 u122 122)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R u127 Z3248 127),(R (R Z5162 u38 38) u78 78),(R (R Z7019 u104 104) u116 116)⟩,⟨Z1796,Z3614,(R (R Z5377 u36 36) u86 86),(R (R (R Z7681 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z272 u38 38),Z2358,(R (R Z4085 u38 38) u76 76),(R Z6099 u122 122)⟩,⟨(R u15 Z759 15),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z5015 u36 36) u76 76),(R Z6691 u116 116)⟩,⟨Z1404,(R u63 Z3268 63),(R (R Z5238 u38 38) u84 84),(R (R Z7352 u94 94) u122 122)⟩,⟨Z1899,Z3661,(R Z5413 u86 86),(R (R (R Z7731 u94 94) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R Z2025 u104 104),Z3756,(R Z5730 u96 96)⟩,⟨(R Z377 u24 24),Z2477,(R (R Z4917 u76 76) u78 78),(R (R Z6492 u92 92) u122 122)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),Z3094,(R (R Z5071 u78 78) u84 84),(R Z6830 u94 94)⟩,⟨Z1516,Z3352,(R Z5290 u84 84),(R (R (R Z7576 u89 89) u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z130 65),(R u106 Z2110 106),Z3810,(R Z5784 u36 36)⟩,⟨(R u79 Z556 79),Z2665,(R (R Z4939 u76 76) u86 86),(R (R Z6559 u98 98) u116 116)⟩,⟨Z1085,Z3177,(R (R (R Z5139 u38 38) u78 78) u96 96),(R Z6974 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3510,(R (R Z5353 u36 36) u86 86),(R (R Z7655 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z2261,Z3866,Z6040⟩,⟨(R Z694 u10 10),(R u63 Z2815 63),(R Z5000 u76 76),(R Z6639 u104 104)⟩,⟨Z1341,(R u127 Z3252 127),(R (R Z5195 u84 84) u86 86),(R Z7304 u116 116)⟩,⟨(R (R Z1815 u97 97) u115 115),Z3618,(R (R Z5381 u36 36) u86 86),(R (R (R Z7690 u94 94) u98 98) u104 104)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),Z2377,Z4685,Z6280⟩,⟨(R u15 Z763 15),(R (R Z2986 u42 42) u50 50),(R (R Z5021 u38 38) u76 76),(R (R Z6708 u116 116) u122 122)⟩,⟨Z1414,(R u63 Z3272 63),(R Z5256 u84 84),(R Z7425 u92 92)⟩,⟨(R Z1919 u97 97),Z3689,(R (R Z5598 u36 36) u96 96),(R (R (R Z7852 u116 116) u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2039,Z3761,(R Z5750 u96 96)⟩,⟨(R u88 Z391 88),(R (R Z2502 u104 104) u108 108),(R (R Z4925 u76 76) u84 84),(R Z6535 u98 98)⟩,⟨Z980,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z5079 u38 38) u78 78) u86 86),(R Z6920 u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3395,(R Z5308 u84 84),(R (R Z7635 u92 92) u94 94)⟩⟩,⟨⟨(R Z164 u36 36),Z2189,Z3828,(R Z5794 u38 38)⟩,⟨(R Z587 u10 10),(R u49 Z2706 49),(R (R Z4944 u76 76) u86 86),(R (R Z6567 u98 98) u122 122)⟩,⟨Z1129,Z3199,(R (R Z5152 u36 36) u78 78),(R (R Z6980 u92 92) u118 118)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),Z3540,(R (R Z5365 u86 86) u96 96),(R (R Z7665 u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z2321,Z3875,(R Z6063 u98 98)⟩,⟨(R u79 Z742 79),(R u127 Z2852 127),(R (R Z5006 u76 76) u96 96),(R Z6656 u108 108)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u127 Z3257 127),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R Z7336 u92 92) u104 104)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z3633,(R Z5393 u86 86),(R (R Z7703 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R u106 Z2386 106),(R (R Z4752 u78 78) u86 86),Z6336⟩,⟨(R u15 Z767 15),(R u63 Z3019 63),(R (R Z5026 u38 38) u76 76),(R Z6767 u92 92)⟩,⟨Z1471,(R u127 Z3292 127),(R (R Z5262 u84 84) u96 96),(R (R Z7432 u92 92) u118 118)⟩,⟨Z1959,Z3697,(R (R Z5653 u36 36) u96 96),Z1959⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2052 u36 36) u38 38),Z3765,(R (R Z5758 u36 36) u38 38)⟩,⟨(R u1 Z424 1),(R u49 Z2514 49),(R (R Z4929 u76 76) u84 84),(R (R Z6543 u98 98) u104 104)⟩,⟨Z1025,(R u63 Z3125 63),(R (R Z5084 u78 78) u86 86),(R Z6929 u116 116)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3434,(R (R Z5317 u36 36) u86 86),(R (R (R Z7640 u92 92) u94 94) u116 116)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z2214,Z3832,(R Z5810 u38 38)⟩,⟨(R u15 Z621 15),Z2768,(R (R Z4951 u76 76) u86 86),Z6587⟩,⟨(R u88 Z1162 88),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z5157 u38 38) u78 78),(R (R Z6998 u98 98) u116 116)⟩,⟨(R Z1786 u36 36),Z3577,(R (R Z5372 u86 86) u96 96),(R (R Z7673 u92 92) u108 108)⟩⟩,⟨⟨Z258,Z2345,Z3881,(R Z6076 u104 104)⟩,⟨(R u79 Z748 79),Z2871,(R (R Z5010 u76 76) u96 96),(R Z6676 u108 108)⟩,⟨Z1400,(R u127 Z3263 127),(R (R Z5206 u84 84) u86 86),(R Z7345 u94 94)⟩,⟨(R Z1892 u38 38),Z3641,(R Z5406 u86 86),(R (R (R Z7724 u94 94) u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R u63 (R u15 Z2411 15) 63),(R Z4866 u36 36),(R (R Z6456 u92 92) u98 98)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3050 127),(R Z5045 u76 76),Z6784⟩,⟨Z1502,(R u127 Z3298 127),(R (R Z5266 u84 84) u96 96),(R (R Z7441 u94 94) u116 116)⟩,⟨(R (R Z1974 u104 104) u118 118),Z3722,Z5700,(R (R Z1974 u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z2001,Z3739,(R (R Z5721 u38 38) u96 96)⟩,⟨Z353,(R u127 (R u79 Z2443 79) 127),(R (R (R Z4910 u76 76) u78 78) u96 96),(R (R Z6476 u92 92) u108 108)⟩,⟨Z940,Z3086,(R (R (R Z5057 u78 78) u84 84) u86 86),(R (R Z6822 u92 92) u104 104)⟩,⟨Z1510,Z3324,(R (R Z5276 u36 36) u84 84),(R (R (R Z7567 u89 89) u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z126 65),(R Z2104 u42 42),Z3794,(R Z5779 u36 36)⟩,⟨(R u15 Z525 15),(R u49 Z2598 49),(R (R Z4935 u76 76) u84 84),(R (R Z6552 u98 98) u108 108)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R u127 Z3153 127),(R (R Z5128 u36 36) u78 78),(R (R Z6971 u92 92) u94 94)⟩,⟨(R Z1631 u24 24),Z3460,(R Z5348 u86 86),(R (R (R Z7647 u92 92) u98 98) u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z2248,Z3860,(R Z6003 u104 104)⟩,⟨(R u79 Z660 79),Z2806,(R (R Z4982 u38 38) u76 76),(R Z6628 u122 122)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u127 Z3249 127),(R (R Z5163 u38 38) u78 78),(R (R Z7028 u108 108) u116 116)⟩,⟨Z1798,Z3615,(R (R Z5378 u36 36) u86 86),(R (R (R Z7685 u92 92) u116 116) u118 118)⟩⟩,⟨⟨Z277,Z2364,(R (R Z4087 u38 38) u76 76),(R Z6100 u122 122)⟩,⟨(R u15 Z760 15),(R u49 Z2920 49),(R (R Z5017 u36 36) u76 76),(R Z6700 u122 122)⟩,⟨Z1411,(R u63 Z3269 63),(R Z5245 u84 84),(R (R Z7359 u98 98) u116 116)⟩,⟨Z1901,Z3663,(R Z5414 u86 86),(R (R (R Z7766 u98 98) u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R Z2027 u104 104),Z3758,(R Z5741 u96 96)⟩,⟨(R Z378 u24 24),Z2478,(R (R Z4919 u76 76) u78 78),(R (R Z6496 u94 94) u98 98)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z3096,(R (R Z5075 u78 78) u86 86),(R (R Z6836 u94 94) u116 116)⟩,⟨Z1520,Z3357,(R Z5299 u84 84),(R (R (R Z7578 u89 89) u94 94) u98 98)⟩⟩,⟨⟨Z141,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3813,(R Z5785 u36 36)⟩,⟨(R u79 Z557 79),(R (R Z2668 u36 36) u50 50),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z6560 u98 98) u116 116)⟩,⟨Z1086,Z3194,(R (R Z5144 u78 78) u96 96),(R (R Z6975 u92 92) u104 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3517,(R Z5361 u86 86),(R (R Z7657 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z2263 u36 36) u42 42),Z3868,Z6044⟩,⟨Z695,(R u63 Z2826 63),(R (R (R Z5002 u36 36) u76 76) u96 96),(R (R Z6643 u104 104) u116 116)⟩,⟨Z1343,(R u127 Z3253 127),(R (R Z5196 u84 84) u86 86),(R Z7306 u122 122)⟩,⟨(R (R Z1817 u97 97) u115 115),Z3619,(R (R Z5387 u38 38) u86 86),(R (R (R Z7694 u94 94) u98 98) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R u106 Z2379 106),Z4721,(R Z6312 u98 98)⟩,⟨(R u15 Z764 15),(R (R (R Z2989 u26 26) u42 42) u50 50),(R (R Z5023 u38 38) u76 76),(R (R Z6711 u118 118) u122 122)⟩,⟨Z1447,(R u63 Z3273 63),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R Z7427 u92 92) u104 104)⟩,⟨(R (R Z1920 u97 97) u117 117),Z3690,(R (R Z5599 u38 38) u96 96),(R (R Z1920 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2040,Z3762,(R Z5752 u96 96)⟩,⟨(R u88 Z393 88),(R Z2503 u108 108),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z6536 u98 98)⟩,⟨Z990,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R Z5080 u78 78) u86 86),(R Z6922 u98 98)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3397,(R Z5310 u84 84),(R (R (R Z7636 u92 92) u94 94) u104 104)⟩⟩,⟨⟨(R Z165 u36 36),Z2191,Z3829,(R Z5803 u38 38)⟩,⟨(R Z588 u10 10),(R u49 Z2707 49),(R (R Z4946 u76 76) u86 86),(R (R Z6568 u98 98) u122 122)⟩,⟨(R Z1153 u24 24),Z3201,(R (R Z5153 u36 36) u78 78),(R (R Z6981 u92 92) u122 122)⟩,⟨(R (R (R Z1737 u38 38) u42 42) u50 50),Z3553,(R (R Z5367 u86 86) u96 96),(R (R (R Z7668 u92 92) u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z2326,Z3878,Z6068⟩,⟨(R u79 Z743 79),Z2859,(R (R Z5007 u76 76) u96 96),Z6660⟩,⟨(R (R Z1390 u89 89) u92 92),(R u127 Z3258 127),(R (R Z5200 u84 84) u86 86),(R (R Z7338 u92 92) u108 108)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z3635,(R Z5395 u86 86),(R (R Z7705 u94 94) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),(R u106 Z2391 106),(R (R Z4759 u38 38) u78 78),(R Z6348 u122 122)⟩,⟨(R u15 Z768 15),(R u63 Z3024 63),(R (R Z5027 u38 38) u76 76),(R Z6768 u94 94)⟩,⟨(R (R Z1494 u89 89) u94 94),(R u127 Z3293 127),(R (R Z5263 u84 84) u96 96),(R (R Z7434 u94 94) u98 98)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z3703,(R Z5661 u96 96),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2053 u36 36) u38 38),Z3767,(R (R Z5759 u36 36) u38 38)⟩,⟨(R u1 Z426 1),(R u49 Z2518 49),(R (R Z4931 u76 76) u84 84),(R (R Z6544 u98 98) u104 104)⟩,⟨Z1032,(R u63 Z3126 63),(R (R Z5085 u78 78) u86 86),(R Z6934 u92 92)⟩,⟨(R Z1627 u24 24),Z3437,(R Z5323 u86 86),(R (R (R Z7641 u92 92) u94 94) u118 118)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R Z2236 u108 108),Z3847,(R Z5811 u38 38)⟩,⟨(R u15 Z622 15),(R (R Z2774 u38 38) u50 50),(R (R Z4955 u76 76) u96 96),Z6588⟩,⟨Z1181,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z5159 u38 38) u78 78),(R (R Z7000 u98 98) u122 122)⟩,⟨(R Z1787 u36 36),Z3589,(R (R (R Z5373 u36 36) u38 38) u86 86),(R (R Z7678 u92 92) u108 108)⟩⟩,⟨⟨Z261,Z2348,Z3882,Z6080⟩,⟨(R u79 Z750 79),(R Z2881 u24 24),(R (R Z5011 u76 76) u96 96),(R (R Z6680 u108 108) u116 116)⟩,⟨Z1401,Z3264,(R (R Z5207 u84 84) u86 86),(R (R Z7346 u94 94) u104 104)⟩,⟨(R Z1893 u38 38),Z3642,(R Z5407 u86 86),(R (R (R Z7726 u94 94) u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z341 79),(R u63 (R u15 Z2417 15) 63),(R Z4870 u38 38),(R Z6464 u92 92)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3051 127),(R Z5049 u76 76),(R Z6790 u116 116)⟩,⟨Z1503,Z3318,(R (R Z5267 u84 84) u96 96),(R (R Z7450 u98 98) u116 116)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z3726,(R (R (R Z5708 u36 36) u38 38) u96 96),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2002,Z3745,(R (R Z5722 u38 38) u96 96)⟩,⟨Z360,(R u127 (R u79 Z2446 79) 127),(R (R (R Z4911 u36 36) u76 76) u78 78),(R (R Z6484 u92 92) u116 116)⟩,⟨Z941,Z3087,(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R Z6824 u92 92) u108 108)⟩,⟨Z1514,Z3333,(R (R Z5281 u38 38) u84 84),(R (R (R Z7568 u89 89) u92 92) u98 98)⟩⟩,⟨⟨(R u65 Z128 65),(R Z2107 u42 42),Z3797,(R Z5781 u36 36)⟩,⟨(R u15 Z530 15),(R u49 Z2610 49),(R (R Z4936 u76 76) u84 84),(R Z6555 u98 98)⟩,⟨(R (R Z1075 u81 81) u117 117),(R u127 Z3154 127),(R Z5136 u78 78),(R (R Z6972 u92 92) u98 98)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3465,(R Z5350 u86 86),(R (R (R Z7649 u92 92) u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z2249,Z3861,(R Z6019 u116 116)⟩,⟨Z691,(R u63 Z2811 63),(R Z4989 u76 76),(R Z6631 u104 104)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R u127 Z3250 127),(R (R Z5164 u38 38) u78 78),(R Z7032 u118 118)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3616,(R (R Z5379 u36 36) u86 86),(R (R (R Z7687 u92 92) u118 118) u122 122)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R (R Z2369 u38 38) u42 42),(R (R Z4209 u84 84) u96 96),(R Z6256 u98 98)⟩,⟨(R u15 Z761 15),(R u49 Z2921 49),(R (R Z5019 u36 36) u76 76),(R (R Z6703 u116 116) u118 118)⟩,⟨Z1412,(R u63 Z3270 63),(R (R Z5247 u84 84) u96 96),(R (R Z7423 u92 92) u94 94)⟩,⟨Z1906,Z3665,(R Z5417 u86 86),(R (R Z7794 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z2028 u104 104),Z3759,(R Z5745 u96 96)⟩,⟨(R u88 Z382 88),Z2479,(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z6508 u94 94) u104 104)⟩,⟨Z978,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z5077 u78 78) u86 86) u96 96),(R (R Z6837 u94 94) u118 118)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3375,(R Z5301 u84 84),(R (R (R Z7633 u92 92) u94 94) u98 98)⟩⟩,⟨⟨Z158,(R u106 (R u74 Z2169 74) 106),Z3823,(R Z5786 u36 36)⟩,⟨(R (R Z562 u73 73) u76 76),(R (R Z2670 u36 36) u50 50),(R (R (R Z4942 u36 36) u76 76) u86 86),(R (R Z6563 u98 98) u118 118)⟩,⟨Z1096,Z3195,(R (R Z5146 u78 78) u96 96),(R (R Z6977 u92 92) u108 108)⟩,⟨(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50),Z3531,(R (R (R Z5363 u36 36) u86 86) u96 96),(R (R Z7658 u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z2295,Z3873,(R Z6052 u89 89)⟩,⟨(R u15 Z735 15),(R u127 Z2840 127),(R (R (R Z5003 u38 38) u76 76) u96 96),(R (R Z6647 u104 104) u118 118)⟩,⟨Z1366,(R u127 Z3254 127),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z7332 u92 92) u94 94)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z3620,(R (R Z5388 u38 38) u86 86),(R (R (R Z7696 u94 94) u98 98) u122 122)⟩⟩,⟨⟨(R u15 Z308 15),(R u106 Z2380 106),(R (R Z4741 u36 36) u76 76),Z6328⟩,⟨(R u15 Z765 15),(R (R (R Z2990 u26 26) u42 42) u50 50),(R (R Z5024 u38 38) u76 76),(R (R Z6712 u118 118) u122 122)⟩,⟨Z1452,(R u63 Z3274 63),(R (R (R Z5259 u38 38) u84 84) u96 96),(R (R Z7429 u92 92) u108 108)⟩,⟨(R (R Z1922 u97 97) u117 117),Z3691,(R Z5606 u96 96),(R (R Z1922 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2050,Z3763,(R (R Z5753 u36 36) u38 38)⟩,⟨(R u88 Z396 88),(R Z2504 u104 104),(R (R (R Z4927 u36 36) u76 76) u84 84),(R Z6539 u98 98)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z5082 u78 78) u86 86),Z6924⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3432,(R Z5312 u84 84),(R (R (R Z7638 u92 92) u94 94) u108 108)⟩⟩,⟨⟨Z174,Z2210,Z3830,(R Z5804 u38 38)⟩,⟨Z590,(R u49 Z2719 49),(R (R Z4948 u76 76) u86 86),Z6579⟩,⟨(R Z1154 u24 24),(R (R Z3224 u118 118) u122 122),(R (R Z5155 u36 36) u78 78),(R Z6983 u94 94)⟩,⟨Z1765,Z3559,(R (R Z5369 u86 86) u96 96),(R (R (R Z7670 u92 92) u104 104) u116 116)⟩⟩,⟨⟨Z244,Z2330,Z3879,Z6072⟩,⟨(R u79 Z744 79),Z2860,(R (R Z5008 u76 76) u96 96),(R Z6663 u116 116)⟩,⟨(R Z1393 u89 89),(R u127 Z3260 127),(R (R Z5202 u84 84) u86 86),(R (R Z7341 u92 92) u118 118)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z3637,(R Z5396 u86 86),(R (R Z7709 u94 94) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z2398 u78 78),(R (R Z4789 u36 36) u86 86),(R (R Z6440 u89 89) u116 116)⟩,⟨(R u79 Z793 79),(R u63 Z3025 63),(R (R Z5028 u38 38) u76 76),(R Z6781 u92 92)⟩,⟨(R (R Z1496 u89 89) u94 94),(R u127 Z3295 127),(R (R Z5264 u84 84) u96 96),(R Z7435 u94 94)⟩,⟨(R (R Z1972 u98 98) u104 104),Z3716,(R (R Z5663 u36 36) u38 38),(R (R Z1972 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2056 u36 36) u38 38),Z3771,(R (R Z5760 u36 36) u38 38)⟩,⟨Z512,(R (R u49 Z2524 49) u50 50),(R (R Z4932 u76 76) u84 84),(R Z6547 u98 98)⟩,⟨Z1048,(R u63 Z3127 63),(R (R Z5086 u78 78) u86 86),Z6937⟩,⟨(R Z1628 u24 24),Z3452,(R Z5325 u86 86),(R (R (R Z7642 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z194,(R Z2237 u108 108),Z3848,(R Z5812 u38 38)⟩,⟨(R u15 Z634 15),(R (R Z2776 u38 38) u50 50),(R (R Z4957 u38 38) u76 76),(R Z6603 u104 104)⟩,⟨(R u88 Z1218 88),(R u63 Z3241 63),(R (R Z5160 u38 38) u78 78),(R Z7007 u118 118)⟩,⟨(R Z1788 u36 36),Z3591,(R (R Z5374 u36 36) u86 86),(R (R (R Z7679 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z2351,Z3885,(R Z6084 u108 108)⟩,⟨(R u79 Z751 79),(R Z2883 u24 24),(R (R (R Z5012 u36 36) u38 38) u76 76),(R (R Z6683 u108 108) u118 118)⟩,⟨Z1402,(R u63 Z3266 63),(R (R Z5236 u84 84) u96 96),(R Z7349 u94 94)⟩,⟨(R Z1894 u38 38),Z3644,(R Z5408 u86 86),(R (R Z7727 u94 94) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R u63 (R u15 Z2420 15) 63),(R Z4874 u38 38),(R (R Z6473 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u127 Z3063 127),(R Z5052 u76 76),(R (R Z6818 u92 92) u94 94)⟩,⟨Z1504,Z3320,(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z7458 u116 116)⟩,⟨Z1977,Z3729,(R (R Z5715 u36 36) u96 96),Z1977⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2024 u104 104),Z3746,(R (R Z5723 u38 38) u96 96)⟩,⟨Z366,(R u127 (R u79 Z2447 79) 127),(R (R (R Z4912 u38 38) u76 76) u78 78),(R (R Z6488 u92 92) u118 118)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),Z3091,(R (R (R Z5064 u38 38) u78 78) u84 84),(R (R Z6827 u92 92) u118 118)⟩,⟨Z1515,Z3351,(R (R Z5283 u38 38) u84 84),(R (R (R Z7573 u89 89) u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2108 u42 42),Z3799,(R Z5782 u36 36)⟩,⟨(R u79 Z555 79),Z2652,(R (R Z4937 u76 76) u86 86),(R Z6556 u98 98)⟩,⟨Z1084,(R u127 Z3166 127),(R (R (R Z5138 u36 36) u78 78) u96 96),(R Z6973 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3498,(R Z5351 u86 86),(R (R (R Z7650 u92 92) u98 98) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z2252,Z3864,(R Z6027 u122 122)⟩,⟨(R Z693 u10 10),(R u63 Z2814 63),(R (R Z4991 u76 76) u96 96),(R Z6632 u104 104)⟩,⟨(R Z1259 u26 26),(R u127 Z3251 127),(R (R Z5193 u84 84) u86 86),(R Z7295 u92 92)⟩,⟨(R (R Z1814 u97 97) u115 115),Z3617,(R (R Z5380 u36 36) u86 86),(R (R Z7689 u94 94) u98 98)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R u106 Z2375 106),(R (R Z4211 u84 84) u96 96),(R Z6276 u108 108)⟩,⟨(R u15 Z762 15),(R u49 Z2932 49),(R (R Z5020 u36 36) u76 76),(R (R Z6707 u116 116) u122 122)⟩,⟨Z1413,(R u63 Z3271 63),(R (R Z5248 u36 36) u84 84),(R (R Z7424 u92 92) u98 98)⟩,⟨Z1912,Z3686,(R (R Z5464 u36 36) u38 38),(R (R (R Z7846 u108 108) u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z2038,Z3760,(R Z5748 u96 96)⟩,⟨(R u88 Z385 88),(R (R Z2501 u104 104) u108 108),(R (R Z4924 u76 76) u84 84),(R (R Z6528 u94 94) u118 118)⟩,⟨Z979,(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z5078 u36 36) u78 78) u86 86),(R Z6854 u118 118)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3380,(R Z5305 u84 84),(R (R Z7634 u92 92) u94 94)⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z3826,(R Z5790 u38 38)⟩,⟨(R Z586 u10 10),(R (R Z2671 u36 36) u50 50),(R (R (R Z4943 u38 38) u76 76) u86 86),(R (R Z6564 u98 98) u118 118)⟩,⟨(R (R Z1102 u18 18) u24 24),Z3196,(R (R (R Z5148 u36 36) u38 38) u78 78),(R (R Z6979 u92 92) u116 116)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z3536,(R (R (R Z5364 u38 38) u86 86) u96 96),(R (R Z7662 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z237 65),Z2319,Z3874,(R Z6056 u92 92)⟩,⟨(R u15 Z741 15),(R u127 Z2841 127),(R (R Z5004 u76 76) u96 96),(R (R Z6651 u104 104) u122 122)⟩,⟨Z1387,(R u127 Z3255 127),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z7334 u92 92)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z3632,(R (R Z5389 u38 38) u86 86),(R (R Z7702 u94 94) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R u106 Z2385 106),(R (R Z4742 u38 38) u76 76),(R Z6332 u108 108)⟩,⟨(R u15 Z766 15),Z3018,(R (R Z5025 u38 38) u76 76),(R Z6719 u92 92)⟩,⟨Z1470,(R u127 Z3291 127),(R (R Z5260 u84 84) u96 96),(R (R Z7431 u92 92) u116 116)⟩,⟨(R (R Z1923 u97 97) u117 117),Z3692,(R Z5615 u36 36),(R (R Z1923 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2051 u36 36) u38 38),Z3764,(R (R Z5757 u36 36) u38 38)⟩,⟨(R Z401 u104 104),(R (R Z2505 u104 104) u108 108),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z6540 u98 98)⟩,⟨Z1023,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R Z5083 u78 78) u86 86),(R Z6925 u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3433,(R (R Z5316 u86 86) u96 96),(R (R Z7639 u92 92) u94 94)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z2212,Z3831,(R Z5805 u38 38)⟩,⟨(R u15 Z619 15),Z2755,(R (R Z4950 u76 76) u86 86),(R Z6584 u108 108)⟩,⟨(R u88 Z1156 88),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z5156 u36 36) u78 78),(R (R Z6985 u94 94) u104 104)⟩,⟨Z1782,Z3575,(R (R Z5371 u86 86) u96 96),(R (R (R Z7671 u92 92) u104 104) u118 118)⟩⟩,⟨⟨Z247,Z2344,Z3880,(R Z6075 u104 104)⟩,⟨(R u79 Z747 79),Z2870,(R (R Z5009 u76 76) u96 96),(R Z6668 u118 118)⟩,⟨Z1399,(R u127 Z3261 127),(R (R Z5204 u84 84) u86 86),(R (R Z7343 u94 94) u98 98)⟩,⟨Z1871,Z3639,(R Z5404 u86 86),(R (R (R Z7715 u94 94) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z2401,(R Z4864 u36 36),(R (R Z6448 u89 89) u122 122)⟩,⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R u63 Z3030 63),(R Z5034 u76 76),(R Z6782 u94 94)⟩,⟨(R Z1497 u94 94),(R u127 Z3296 127),(R (R Z5265 u84 84) u96 96),(R (R Z7437 u94 94) u104 104)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z3719,(R Z5671 u36 36),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2083,Z3773,(R Z5775 u36 36)⟩,⟨(R u15 Z518 15),(R u49 Z2596 49),(R (R Z4933 u76 76) u84 84),(R Z6548 u98 98)⟩,⟨Z1063,(R u63 Z3128 63),(R (R Z5087 u78 78) u86 86),(R Z6939 u104 104)⟩,⟨Z1629,Z3456,(R Z5326 u86 86),(R (R Z7643 u92 92) u98 98)⟩⟩,⟨⟨(R u1 Z200 1),(R Z2238 u108 108),Z3854,(R Z5814 u38 38)⟩,⟨(R u79 Z658 79),(R (R Z2778 u38 38) u50 50),(R Z4964 u76 76),Z6608⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R u63 Z3247 63),(R (R Z5161 u38 38) u78 78),(R Z7013 u116 116)⟩,⟨(R Z1789 u36 36),Z3613,(R (R Z5376 u36 36) u86 86),(R (R (R Z7680 u92 92) u108 108) u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z2352,Z3886,(R Z6096 u118 118)⟩,⟨(R u79 Z757 79),(R Z2884 u24 24),(R (R Z5013 u36 36) u76 76),(R (R Z6688 u108 108) u122 122)⟩,⟨Z1403,(R u63 Z3267 63),(R (R Z5237 u36 36) u84 84),(R (R Z7350 u94 94) u116 116)⟩,⟨(R Z1896 u38 38),Z3645,(R Z5411 u86 86),(R (R (R Z7730 u94 94) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R u63 (R u15 Z2421 15) 63),(R (R (R Z4904 u76 76) u78 78) u84 84),(R (R Z6474 u92 92) u108 108)⟩,⟨Z917,Z3071,(R Z5054 u76 76),(R Z6820 u92 92)⟩,⟨Z1508,Z3321,(R (R Z5273 u36 36) u84 84),(R Z7459 u118 118)⟩,⟨Z1978,Z3733,(R (R Z5716 u36 36) u96 96),Z1978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12866 ok12866)
