import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s40915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 765693306419363860) (lf 57349)) (node (lf 121506840682637) (lf 1008923977362178134) (lf 103359999148092) (lf 121506840682637)) (node (lf 1564855) (lf 1116992774421282870) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 936853736860024868) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907719) (lf 3375485) (lf 828752495148154916) (lf 9731907719)) (node (lf 1351717) (lf 6715398548333900709904) (lf 1351717) (lf 1351717)) (node (lf 1712331) (lf 9150566940944269787182) (lf 1712331) (lf 1712331)) (node (lf 16712130803) (lf 122610311200816) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 107212585173016) (lf 8117414160427787976742) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 864783497632940056) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787605) (lf 9150566950839874437184) (lf 14832787605) (lf 14832787605)) (node (lf 909407) (lf 1004423676739420234) (lf 909407) (lf 909407))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 1044949469739221040) (lf 14429642887)) (node (lf 4362543159) (lf 981877088213221404) (lf 4362543159) (lf 4362543159)) (node (lf 1567305453124927516) (lf 1044957718224109576) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3473689) (lf 7305577262904345001996) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335431) (lf 3424599) (lf 81369766445076) (lf 1335431)) (node (lf 188431) (lf 1117015863829921888) (lf 9002956967253887303740) (lf 188431)) (node (lf 1153027620231119008) (lf 105564391571520) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016103) (lf 122606686961702) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885902347) (lf 878285499884830736) (lf 9002839860469435924516) (lf 2885902347)) (node (lf 127005875364007) (lf 819734305340571664) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 8043744286519220420662) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305946681) (lf 134155384815666) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88520417976457) (lf 963877533110681628) (lf 93463052173354) (lf 88520417976457)) (node (lf 1369155863667154990) (lf 6863008534118911098904) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 47834326425623) (lf 9150593980134220103758) (lf 47834326425623) (lf 47834326425623)) (node (lf 1827007) (lf 1099005867393450088) (lf 1827007) (lf 1827007))) (node (node (lf 101715094462613) (lf 1116999922186387510) (lf 936852081955274802) (lf 101715094462613)) (node (lf 106115288604825) (lf 819740901605031964) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 122604942295052) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 765688908372852748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 7453376399873705295892) (lf 4630683653)) (node (lf 1826959) (lf 6862873421732043227152) (lf 120952453791812) (lf 1826959)) (node (lf 12027664488512300269574) (lf 123156577615968) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084153393) (lf 1004423674323501094) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1206980094170578948) (lf 963877532305375248) (lf 7674737337554715590692) (lf 1206980094170578948)) (node (lf 128105521160329) (lf 8043708236831480463376) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 864793390553235514) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410315284712) (lf 1004411581171810364) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 82814444134824463330082835) (lf 107214598897718) (lf 5905989680) (lf 82814444134824463330082835)) (node (lf 4094107669) (lf 7896071238244798824472) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769369) (lf 9150593986731289870426) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303889002688) (lf 6936714436824497684488) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3959644179) (lf 1116994970222878778) (lf 120952453791794) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 8043708243428550230044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714698912) (lf 122605479018516) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 7674674273965792755724) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 6789167521225479897124) (lf 10134560903)) (node (lf 15100813469) (lf 8043483056850111528976) (lf 15100813469) (lf 15100813469)) (node (lf 127557309087880) (lf 837765196524503086) (lf 127557309087880) (lf 127557309087880)) (node (lf 16443662547) (lf 1044957720505810986) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 878297595049787416) (lf 9003056033251550101540) (lf 1171471)) (node (lf 837765199679471754) (lf 79173159616528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 1008908579434659898) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020102025499227619420) (lf 14965997636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537345173) (lf 136352529449080) (lf 1044938474622779440) (lf 10537345173)) (node (lf 30239992635415) (lf 963853891463200792) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 860277697908342792) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178765) (lf 6936804508817045258248) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069837) (lf 105564056027200) (lf 990893079265837112) (lf 51129237069837)) (node (lf 68723570860061) (lf 85770229383196) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 1004396186398179364) (lf 1892515) (lf 1892515)) (node (lf 3473729) (lf 1098955282677694476) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3359055) (lf 81368424251412) (lf 548869)) (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 7453376421863937851452) (lf 6936696433977169445004)) (node (lf 96716463925156082222497824) (lf 963872586113663034) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257863) (lf 105014367027236) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907717) (lf 3506557) (lf 936838887815659556) (lf 9731907717)) (node (lf 1368103) (lf 8043564121643404345360) (lf 1368103) (lf 1368103)) (node (lf 1663117) (lf 1116988373153480750) (lf 1663117) (lf 1663117)) (node (lf 16577880279) (lf 105015708942386) (lf 16577880279) (lf 16577880279))) (node (node (lf 44533509398543) (lf 107212585271320) (lf 1044926379994939430) (lf 44533509398543)) (node (lf 96218744414351) (lf 1008898685709058072) (lf 96218744414351) (lf 96218744414351)) (node (lf 14765670548) (lf 1116998268758130752) (lf 14765670548) (lf 14765670548)) (node (lf 2105583) (lf 1044957723055947856) (lf 2105583) (lf 2105583))) (node (node (lf 48929945346057) (lf 864791194952532022) (lf 127550328864816) (lf 48929945346057)) (node (lf 66524816023607) (lf 92369446731804) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 1004392886252634124) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440925) (lf 738667308058443788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3211609) (lf 7674674278363839266836) (lf 1335443)) (node (lf 1319063) (lf 136347495825443) (lf 9003002003250161090620) (lf 1319063)) (node (lf 614467) (lf 113260972965966) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 1004403883113906214) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 107213659176976) (lf 846766895805202468) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 8264979093723850162192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 8265123229802647207990) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445950943288) (lf 1004411580903374904) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7674566190327676371080) (lf 1008913529384468508) (lf 846770194340085802) (lf 7674566190327676371080)) (node (lf 7718002739) (lf 8264961083723387158552) (lf 7718002739) (lf 7718002739)) (node (lf 103366625961301253300994070) (lf 1117005965608026190) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658067569) (lf 6936606350433440595976) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094446217) (lf 878307492936286266) (lf 1044938474622779442) (lf 101715094446217)) (node (lf 864792845495894168) (lf 8043618171436002656284) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827023) (lf 122604942458892) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 76970377740300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 9002947938064399990804) (lf 11074084997)) (node (lf 2214830097) (lf 8043465042451602014224) (lf 9002956972751445442630) (lf 2214830097)) (node (lf 15503843527) (lf 6863008546213539004462) (lf 15503843527) (lf 15503843527)) (node (lf 13577312605488242360368) (lf 1099000915765919782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 7748542328248197529636) (lf 9731940491)) (node (lf 8560118005452542083208) (lf 8043744265628499492880) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1513271052884099088) (lf 9150512904345811009594) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153058410180968632) (lf 1004423675799896124) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161207443) (lf 107215269986368) (lf 101159633616944) (lf 14161207443)) (node (lf 7852204053) (lf 9150449835259330035736) (lf 7852204053) (lf 7852204053)) (node (lf 1549304248956297240) (lf 1117012562677792858) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3219847) (lf 9002749773083725561864) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 1099005860212703282) (lf 10537361547)) (node (lf 138001394393243) (lf 8043744272225569259548) (lf 138001394393243) (lf 138001394393243)) (node (lf 843877) (lf 105013293121556) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 7674692288364302270476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 765702102512386084) (lf 13355835527)) (node (lf 12953329809) (lf 702640715028725776) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 864786793483468846) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 122607894986800) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 878304192119652376) (lf 91264028901414) (lf 5301723147)) (node (lf 12684976269) (lf 6715317487938654404632) (lf 12684976269) (lf 12684976269)) (node (lf 12470512453668770955282) (lf 7896134310629814681664) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14020088513050675216444) (lf 134153237332036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1237015) (lf 837765199141748782) (lf 114354578554928) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1008889886931681304) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 105012487667720) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7453331357280361742344) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 981897979403911246) (lf 909828285704781880) (lf 51131384569869)) (node (lf 8389107741) (lf 864786797241565230) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 105014366715940) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 738671706104954900) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 1044916484390125588) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 9002902924058358759484) (lf 8117414155484147122316)) (node (lf 96718788228421268019740704) (lf 1116994973444538426) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 1044940127917113380) (lf 16577781959) (lf 16577781959))) (node (node (lf 92919001391241) (lf 3408255) (lf 1044925280483164196) (lf 92919001391241)) (node (lf 10847144907794593103878) (lf 783705508321542160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810573) (lf 837769593765707830) (lf 1810573) (lf 1810573)) (node (lf 16577650871) (lf 14965833778) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398537) (lf 819744752848519196) (lf 828755793683021866) (lf 44533509398537)) (node (lf 1071961176664260774) (lf 6715398552731947221016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 1044957723190165586) (lf 2056431) (lf 2056431))) (node (node (lf 48930482233353) (lf 963870386754863158) (lf 101159633616946) (lf 48930482233353)) (node (lf 8120639513) (lf 8043564128240474112028) (lf 8120639513) (lf 8120639513)) (node (lf 1843421) (lf 122604942131212) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 7305649320498383061004) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3391835) (lf 846758099712180244) (lf 872488965)) (node (lf 1269911) (lf 10939760752) (lf 1098987168514752580) (lf 1269911)) (node (lf 1728707) (lf 1117010366607327318) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 122606687125542) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 878301992559493136) (lf 891802890871013412) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 7600923328666862616592) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 9150593966940080570422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955257345633878072) (lf 101160975851576) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 936836693155217544) (lf 1116982328255512604) (lf 936842186887659562) (lf 936836693155217544)) (node (lf 7852204083) (lf 7084387477402337886232) (lf 7852204083) (lf 7852204083)) (node (lf 1108007568553951430) (lf 981902374833176662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034785) (lf 6051198663690790535176) (lf 8658034785) (lf 8658034785))) (node (node (lf 828750302635278484) (lf 981886984287633466) (lf 5906137138) (lf 828750302635278484)) (node (lf 9150449853405433495704) (lf 837755300919853084) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 53332555800609) (lf 1099000914021089292) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 990868890009862156) (lf 3309867) (lf 3309867)))) (node (node (node (lf 738671712145571973) (lf 3342691) (lf 6272640672762163413028) (lf 738671712145571973)) (node (lf 4362346521) (lf 684626316519211024) (lf 1098989367538155594) (lf 4362346521)) (node (lf 15503777927) (lf 8264961095818015064110) (lf 15503777927) (lf 15503777927)) (node (lf 1990771) (lf 1004403883382341674) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 1116999919636250640) (lf 8117504231320823922724) (lf 9731940485)) (node (lf 32438747488267) (lf 963849493416689680) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027448465) (lf 963872582355566650) (lf 14027448465) (lf 14027448465)) (node (lf 8389615707) (lf 108864469516356) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 117660831776854) (lf 101160975794224) (lf 1946329107)) (node (lf 7852040213) (lf 8265069170114444247064) (lf 7852040213) (lf 7852040213)) (node (lf 51133398278171) (lf 136347764326512) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 828737101985349640) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 981890282822516800) (lf 7674692312553558081592) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 8265123215508996046876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 1004417076045676564) (lf 942183) (lf 942183)) (node (lf 3391803) (lf 936825693676273676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3309943) (lf 90164517273636) (lf 7305658333200028598407)) (node (lf 1335331) (lf 864783497096069136) (lf 1335331) (lf 1335331)) (node (lf 12175328519691862294538) (lf 9150512897748741242926) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681444) (lf 12818350128) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 927848735823216664) (lf 828753594659782694) (lf 9731956871)) (node (lf 1548453) (lf 8043483061248158040088) (lf 1548453) (lf 1548453)) (node (lf 16309248211) (lf 9150512907644345892928) (lf 16309248211) (lf 16309248211)) (node (lf 1056879) (lf 1004418178912763974) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 963865988708352046) (lf 127550328700976) (lf 5838921751)) (node (lf 101717107859607) (lf 83571206127640) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 860290892048072712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522833) (lf 9002857859474782650376) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736230924) (lf 113262784806990) (lf 9002947957855609290808) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 95668786823214) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 860290893927120932) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 7674584206371291693076) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 81368424267796) (lf 1335429)) (node (lf 778273) (lf 1117012567442522202) (lf 7748569363040101335100) (lf 778273)) (node (lf 869299194305118368) (lf 981890283158061120) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908841) (lf 1099000915631702052) (lf 1908841) (lf 1908841))) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 7674674287159932289060) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 8043600150440423374864) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028331806795) (lf 864791191529979958) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926621122665) (lf 12818513970) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82209907429036952849072136) (lf 864780749122306076) (lf 936842186350526506) (lf 82209907429036952849072136)) (node (lf 35737416622097) (lf 8264925054926368129048) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254343) (lf 8265123242996786741326) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023647) (lf 127558314950744) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210772) (lf 1008913531129298998) (lf 990893079265738802) (lf 84628054252200188107210772)) (node (lf 136902151184567) (lf 783712105391308828) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 846753702135431180) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 8117306059743079727116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 909808493555908628) (lf 1409392645)) (node (lf 1237135) (lf 5756068777307456864272) (lf 1044949469739221060) (lf 1237135)) (node (lf 1459221259480481796) (lf 1117012565630582874) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 1004417077253636134) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 878307490117713936) (lf 90165859614756) (lf 9887580933094851559428)) (node (lf 128104447402121) (lf 864770300809052176) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 1116992771468492854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283625) (lf 1099000916973879352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 107212853706780) (lf 4563812400) (lf 5570207763)) (node (lf 3422855189) (lf 837753101091291160) (lf 3422855189) (lf 3422855189)) (node (lf 9076798001593970114710) (lf 1117010363386036310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657838145) (lf 8117233999950018412552) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269787) (lf 102265521045562) (lf 114355115524146) (lf 1269787)) (node (lf 32439015923739) (lf 864776897878818844) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 1004393986301149204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522863) (lf 76970377756684) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 15637995657) (lf 7084387489496965791790) (lf 15637995657) (lf 15637995657)) (node (lf 8255332435) (lf 122606955561002) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246853) (lf 878287699444989976) (lf 990882084149723172) (lf 10537246853)) (node (lf 12550791339) (lf 1008885488885170192) (lf 12550791339) (lf 12550791339)) (node (lf 1712273) (lf 9150566947541339553850) (lf 1712273) (lf 1712273)) (node (lf 16846315707) (lf 122609505796164) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321931657363) (lf 123158389915744) (lf 103358656905264) (lf 86321931657363)) (node (lf 11363716799950965997588) (lf 8043744270026546003992) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 67626072629275) (lf 134155384815679) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178761) (lf 1098953083654111240) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 105564055928896) (lf 8560136028093227171896) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1008892085954936860) (lf 35738222026781) (lf 35738222026781)) (node (lf 876579) (lf 1099000914557960212) (lf 876579) (lf 876579)) (node (lf 3350935) (lf 9002902897670079692812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 90165859450916) (lf 9739988966106397196292)) (node (lf 417827) (lf 1008898685172187152) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 9150548926545760272430) (lf 14698504331) (lf 14698504331)) (node (lf 8121147479) (lf 114355585286192) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 981891931351760920) (lf 828753596807315494) (lf 13892706443)) (node (lf 1433647) (lf 702645113075236888) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 963875880890449984) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007711) (lf 1099000917913403462) (lf 1007711) (lf 1007711))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 936859778536783920) (lf 14429659287)) (node (lf 1107989974287310998) (lf 837761900137103388) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326229) (lf 1098953083654438920) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230797) (lf 113262784905294) (lf 1098979471933505592) (lf 121506572230797)) (node (lf 516151) (lf 927841590071377974) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 891817740586237988) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 6936723450620822208532) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 81367216291860) (lf 90117)) (node (lf 103914386137229) (lf 117658683834454) (lf 990895278289092668) (lf 103914386137229)) (node (lf 1564847) (lf 100066833432630) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1004417077119418404) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325703) (lf 3391869) (lf 846766893926072356) (lf 92919001325703)) (node (lf 1315106069256880132) (lf 6862972500923845558288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14027415693) (lf 1008901981559586862) (lf 14027415693) (lf 14027415693)) (node (lf 16712130791) (lf 127558314950704) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1116982327987077144) (lf 9002857875967457067046) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 927833892416241688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443400341) (lf 1008911877164236864) (lf 16443400341) (lf 16443400341)) (node (lf 115457138689183988937637950) (lf 1044957722653294666) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 95668451377198) (lf 1098992666072973360) (lf 14429905047)) (node (lf 3825655833) (lf 1008898685977493532) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287716380) (lf 1099000913752653832) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3490073) (lf 7748299120674179547148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1044916484390141972) (lf 1597575)) (node (lf 778263) (lf 1117015865977405536) (lf 990895278289256508) (lf 778263)) (node (lf 1597507) (lf 963883581229940814) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 105014500933670) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 846766894463025188) (lf 5033517067)) (node (lf 127005338427527) (lf 7084387473004291375120) (lf 127005338427527) (lf 127005338427527)) (node (lf 100949364644900102929465358) (lf 8265105215404137693238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621024345) (lf 1004406083345154104) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 114908697043081) (lf 981874339434151964) (lf 936842186350542890) (lf 114908697043081)) (node (lf 3959873587) (lf 7084369463003828371480) (lf 3959873587) (lf 3959873587)) (node (lf 65426781003799) (lf 1008919574550937678) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445859000902036996286) (lf 5460866824533992112136) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101715094462601) (lf 100066497888310) (lf 945859281344233522) (lf 101715094462601)) (node (lf 136902151184553) (lf 9150404801462079504412) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843423) (lf 1004411577950584844) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 76969169780748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 9002902902068126203924) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 7084234350616960499728) (lf 134148203937860) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 136350717116528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454063665) (lf 1044940128051331110) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206980094371930116) (lf 981874338628845584) (lf 7748524313849688014884) (lf 1206980094371930116)) (node (lf 828755251310133384) (lf 8265069165716397735952) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192721) (lf 9150449853951027707962) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153058410315284664) (lf 1004417078730031164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 102265857007674) (lf 127550328553520) (lf 10134659219)) (node (lf 7852236857) (lf 8043645190834743672856) (lf 7852236857) (lf 7852236857)) (node (lf 1549304248956297302) (lf 1008926171620704346) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3162371) (lf 7674584199774221926408) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 1116999922454822970) (lf 127550328864818) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 860288693830090772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506485) (lf 828739303156154380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 10805780625) (lf 8264843985735028801552) (lf 10805780625) (lf 10805780625)) (node (lf 15570878600) (lf 7896071250339426730030) (lf 15570878600) (lf 15570878600)) (node (lf 16577880275) (lf 1098971775352168490) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 819744752580083736) (lf 91262820941862) (lf 3154255887)) (node (lf 12684976293) (lf 1116971880747565072) (lf 12684976293) (lf 12684976293)) (node (lf 12470512453668972421186) (lf 1116994970223247418) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 14020102025499227619388) (lf 122610311200836) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10268876933) (lf 11275624572) (lf 1098981670956531760) (lf 10268876933)) (node (lf 65424633258023) (lf 8265123213309972791320) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 1004392885984198664) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 7674674271766769500168) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 107215269625920) (lf 1044936275599589432) (lf 33537050976269)) (node (lf 4362575901) (lf 1116978477817331740) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 105014366699556) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 8560280119092047478796) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 936830091722620948) (lf 90119)) (node (lf 8117288054694580748428) (lf 117658683932758) (lf 7748524327043827548220) (lf 8117288054694580748428)) (node (lf 96718788228421268288241712) (lf 981886984623177786) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257831) (lf 122606553071652) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 3539325) (lf 945846087204618276) (lf 92919001325701)) (node (lf 30239724199943) (lf 8264925050528321617936) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810641) (lf 95665834033198) (lf 1810641) (lf 1810641)) (node (lf 16577880247) (lf 122607894986802) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175837705) (lf 92369916755996) (lf 936839987864404006) (lf 26939175837705)) (node (lf 131403384971431) (lf 92369178198040) (lf 131403384971431) (lf 131403384971431)) (node (lf 16376283284) (lf 105561438683200) (lf 16376283284) (lf 16376283284)) (node (lf 2105567) (lf 1099000918584492112) (lf 2105567) (lf 2105567))) (node (node (lf 31337759285257) (lf 878307492667850806) (lf 134148203937840) (lf 31337759285257)) (node (lf 66524279136281) (lf 6715398554930970476572) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810651) (lf 860278797688422412) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 6789140486433576091660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3227993) (lf 846758098370002964) (lf 1597587)) (node (lf 1319055) (lf 136350381572208) (lf 9003056046445689634876) (lf 1319055)) (node (lf 680003) (lf 981902377785966678) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 860290894061338662) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 783715955024183312) (lf 8117414159328276348964) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 837748703044780048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 981884781841825846) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950812216) (lf 1004413779926663224) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 936828446616682632) (lf 89620667564060) (lf 9002857878166480322602) (lf 936828446616682632)) (node (lf 4094107699) (lf 819738702581776408) (lf 4094107699) (lf 4094107699)) (node (lf 103367511432038939215151126) (lf 8265123247394833252438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067553) (lf 630578719186059272) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715631349897) (lf 927843788759089210) (lf 1098981670956531762) (lf 101715631349897)) (node (lf 1116998273120780456) (lf 8264979100320919928860) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843297) (lf 1004423672578670604) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 909804095509233676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 1044916484390453268) (lf 10000375941)) (node (lf 4362346525) (lf 8264825971336519286800) (lf 990900775847395398) (lf 4362346525)) (node (lf 13893165191) (lf 7084369475098456277038) (lf 13893165191) (lf 13893165191)) (node (lf 13577380161132323012656) (lf 93464864096298) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537246859) (lf 89619862257680) (lf 909817290588504100) (lf 10537246859)) (node (lf 1044936279962468488) (lf 8265105194513416765456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396716473473078771728) (lf 927843786141843514) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056315) (lf 1044940129527726140) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 113260973285454) (lf 891813885987192880) (lf 14161240211)) (node (lf 4093943829) (lf 864774699660869656) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 1117015860944175200) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 747672310840082440) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 927848738507571264) (lf 846777889579302968) (lf 12550643867)) (node (lf 855787295844155546) (lf 8265105201110486532124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 876645) (lf 122605479165972) (lf 876645) (lf 876645)) (node (lf 3506487) (lf 7748479264659274694668) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 90163309314084) (lf 11208417415)) (node (lf 15100813457) (lf 783718703803252752) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 9150449847353957941294) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389566579) (lf 105015977410608) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301723143) (lf 864780748853870616) (lf 936839987327270950) (lf 5301723143)) (node (lf 1548459) (lf 6862891440528599253016) (lf 1548459) (lf 1548459)) (node (lf 14698602707) (lf 8043708263219759530048) (lf 14698602707) (lf 14698602707)) (node (lf 14020102025498824769596) (lf 134148203995204) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3691192343) (lf 864786796906020910) (lf 115454224400432) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 9150593950447406153752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 122604673712136) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375377) (lf 7674692286165279014920) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 936849883469054008) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 927837192024866862) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 122606552760356) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 6936714443421567451156) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1098959680723877908) (lf 1106053)) (node (lf 8117414157133615890572) (lf 119857707090010) (lf 7748542341442337062972) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 102265856688186) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 1044957720103157796) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268844169) (lf 3441023) (lf 1098968476816916516) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 6863008529720864587792) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120960239353996) (lf 9150422830154240180278) (lf 120960239353996) (lf 120960239353996)) (node (lf 2039929) (lf 122608834625586) (lf 2039929) (lf 2039929))) (node (node (lf 82208726765350394861289480) (lf 878301993364799516) (lf 846770192460939306) (lf 82208726765350394861289480)) (node (lf 1071961176664260750) (lf 6862972505321892069400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 963883577471844430) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056415) (lf 1098993765584617535) (lf 2056415) (lf 2056415))) (node (node (lf 48932092846089) (lf 963877534855512118) (lf 891813885987192882) (lf 48932092846089)) (node (lf 66524816023577) (lf 8264925057125391384604) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 122604942147596) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 7674584201973245181964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 8117414150532183326740) (lf 1409359877)) (node (lf 1269903) (lf 13087244400) (lf 111056580591684) (lf 1269903)) (node (lf 178127595151426) (lf 117659019477078) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584210991) (lf 1004411579695415334) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 837759150552727568) (lf 909817289648930852) (lf 1155085)) (node (lf 128104447402149) (lf 7896071233846752313360) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 1008906380411404342) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775554793) (lf 105015709204536) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 1116978477548462108) (lf 1098971775352111146) (lf 1204243)) (node (lf 4094058533) (lf 7896044216647034552344) (lf 4094058533) (lf 4094058533)) (node (lf 999917328870719638) (lf 1008923971792142422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034753) (lf 666607514862911496) (lf 8658034753) (lf 8658034753))) (node (node (lf 828746454143238280) (lf 981891933633462330) (lf 120952453627954) (lf 828746454143238280)) (node (lf 1116998273120665752) (lf 7600923335263932383260) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 70925010280529) (lf 860277698713649172) (lf 70925010280529) (lf 70925010280529)) (node (lf 3326251) (lf 1098955282677366796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3178857) (lf 747687701318516772) (lf 1105927)) (node (lf 6509830169) (lf 756690508969115664) (lf 1044949469739286608) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 819750797209681966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 860290894329774122) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 89619862355984) (lf 8560226089090658467876) (lf 10537279629)) (node (lf 10994520702000933650442) (lf 8265123208911926280208) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206735) (lf 963872583160873018) (lf 15101206735) (lf 15101206735)) (node (lf 8389615675) (lf 122608834625604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 119858043052122) (lf 990893079265738800) (lf 1946361877)) (node (lf 11363716799950966112292) (lf 927825093638864920) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 67626206978123) (lf 122606687084582) (lf 67626206978123) (lf 67626206978123)) (node (lf 3318163) (lf 846751500763267080) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 981891934036115520) (lf 7748479288848530505784) (lf 12550627467)) (node (lf 1126004372998013082) (lf 981870488190664732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843843) (lf 122605479329812) (lf 843843) (lf 843843)) (node (lf 3440955) (lf 76971720081420) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3375481) (lf 891802890870849572) (lf 1122313)) (node (lf 303139) (lf 927833891879370768) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 927837189072076846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114419) (lf 6375899184) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745239183) (lf 963859940656201752) (lf 846767993437700134) (lf 11745239183)) (node (lf 1351821) (lf 8264843990133075312664) (lf 1351821) (lf 1351821)) (node (lf 14698569875) (lf 927847084676726848) (lf 14698569875) (lf 14698569875)) (node (lf 1056863) (lf 122608834773062) (lf 1056863) (lf 1056863))) (node (node (lf 10268893331) (lf 963877534318641198) (lf 134148203774000) (lf 10268893331)) (node (lf 135802102669479) (lf 1116976278794076184) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1004406080123928584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391763) (lf 74772696825864) (lf 3391763) (lf 3391763))) (node (node (lf 86322065875085) (lf 1117005968225271886) (lf 945857082723811384) (lf 86322065875085)) (node (lf 105565801365660) (lf 1116988376374771758) (lf 105565801365660) (lf 105565801365660)) (node (lf 6778560549) (lf 1004406082002976804) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 738671708655091732) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 891794094777843732) (lf 1597573)) (node (lf 221207) (lf 119859854671962) (lf 936852082492309564) (lf 221207)) (node (lf 1153027620231151800) (lf 1008911880922333248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044900) (lf 860280998456541222) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1138699) (lf 123158389325859) (lf 828752497295687716) (lf 1138699)) (node (lf 100616656707719) (lf 8264961079325340647440) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139599) (lf 9150449851752004452406) (lf 44535523139599) (lf 44535523139599)) (node (lf 70926621122649) (lf 14965997618) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 82209907429036952849055752) (lf 878307490923020316) (lf 93464394334250) (lf 82209907429036952849055752)) (node (lf 62126769446959) (lf 783709905562746904) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106488855) (lf 981897975981359182) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023615) (lf 134155384815704) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252196339615170568) (lf 100066497790006) (lf 1098979471933243442) (lf 84628054252196339615170568)) (node (lf 101717107875993) (lf 6863008536317934354460) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 1004406080392364044) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 9002749775282748817420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 936830091722784788) (lf 2483134469)) (node (lf 1564823) (lf 756688309945827344) (lf 1098992666072973380) (lf 1564823)) (node (lf 1459221259480481796) (lf 119858042732634) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 990882084149559332) (lf 9887580933094851559428)) (node (lf 101716168319113) (lf 9150449830861283524624) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712209) (lf 7600923351756606799930) (lf 1712209) (lf 1712209)) (node (lf 141303956283577) (lf 105015977476156) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570224147) (lf 95668787241006) (lf 108856349179952) (lf 5570224147)) (node (lf 7852154917) (lf 9150422813661565763608) (lf 7852154917) (lf 7852154917)) (node (lf 66526963769431) (lf 117656066588758) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 9002677715489687502856) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946378259) (lf 107214866874426) (lf 1044949469739221042) (lf 1946378259)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 1004396185324437524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211569) (lf 990868890009878540) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 747687704002871332) (lf 4764917767)) (node (lf 10805813401) (lf 7084252365015470014480) (lf 10805813401) (lf 10805813401)) (node (lf 15638077577) (lf 8043618181331607306286) (lf 15638077577) (lf 15638077577)) (node (lf 7718199347) (lf 1004413778987139114) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 92369916723224) (lf 1044925280483475492) (lf 10537246853)) (node (lf 11745452171) (lf 9150593946049359642640) (lf 11745452171) (lf 11745452171)) (node (lf 15101206673) (lf 981886981670387770) (lf 15101206673) (lf 15101206673)) (node (lf 16846119099) (lf 115461539381316) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876947) (lf 11275624560) (lf 936852081955274800) (lf 10268876947)) (node (lf 1499191) (lf 8265105198911463276568) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 860264503768612872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 936823494652870664) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 107215269527616) (lf 9002857885863061717048) (lf 1286173)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 860278799299035172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 936825694213242892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 990882084149395492) (lf 1188959098322862084)) (node (lf 1351843) (lf 92368641327120) (lf 1351843) (lf 1351843)) (node (lf 120410416439435) (lf 963865986091106350) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147447) (lf 6376063024) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 1008895936929988632) (lf 8560118003799113007142) (lf 11745222791)) (node (lf 26941189349415) (lf 783718704340123672) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361344659) (lf 9150548936441364922432) (lf 133605361344659) (lf 133605361344659)) (node (lf 1007679) (lf 1004418179181199434) (lf 1007679) (lf 1007679))) (node (node (lf 12282159251) (lf 95668451278894) (lf 111056580591664) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 864783497901375516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 1004413776705437704) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375385) (lf 6051198665889813790732) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 981902377450422358) (lf 891816085010546748) (lf 88521223348365)) (node (lf 516143) (lf 963870387090407478) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 1004411579561197604) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 747678907909849108) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 828743699055116308) (lf 155653)) (node (lf 121506572181645) (lf 117660831318102) (lf 1044938474622844988) (lf 121506572181645)) (node (lf 1581121) (lf 864793394311331898) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 945860936114782244) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778631) (lf 3416479) (lf 90164517290020) (lf 10268778631)) (node (lf 11342749829) (lf 7084333429808762830864) (lf 11342749829) (lf 11342749829)) (node (lf 1810635) (lf 9150593962542034059310) (lf 1810635) (lf 1810635)) (node (lf 16712130775) (lf 134148203995184) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175854093) (lf 1116999920173121560) (lf 936839987327434790) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 963862689435271192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482261) (lf 9150593972437638709312) (lf 16443482261) (lf 16443482261)) (node (lf 2105595) (lf 1099000918181838922) (lf 2105595) (lf 2105595))) (node (node (lf 7896026202252887867526) (lf 107214061666350) (lf 115454627168304) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 92369446633500) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 1004384090159480844) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 666609716570521612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3539287) (lf 1098959680723894292) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 123156242071648) (lf 1044938474623008828) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1008919577503727694) (lf 565315) (lf 565315)) (node (lf 16712016041) (lf 122606686978086) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624254603) (lf 878287698908119056) (lf 7305757420083579682852) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 7600896307069098344464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 963870383332311094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500640313) (lf 105015709040696) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 114909770817673) (lf 981891931620196380) (lf 6936804527508742930474) (lf 114909770817673)) (node (lf 3691405331) (lf 7600878297068635340824) (lf 3691405331) (lf 3691405331)) (node (lf 65426780905495) (lf 1117005965339525198) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105473) (lf 6051162634893771505672) (lf 2105473) (lf 2105473))) (node (node (lf 88520954912905) (lf 107214598537270) (lf 103359999082546) (lf 88520954912905)) (node (lf 136902151184537) (lf 819740902410338332) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827035) (lf 1004418175020449804) (lf 1827035) (lf 1827035)) (node (lf 3162407) (lf 828739301008605196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7748542319452104507412) (lf 9463472261)) (node (lf 1318945) (lf 7600743184681767469072) (lf 1098999263142838340) (lf 1318945)) (node (lf 12027736550504384708614) (lf 11275305072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323209296) (lf 1044957720237375526) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720907) (lf 981891930814890000) (lf 891802892078989348) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 9150512881256066826256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513271053890756686) (lf 864793391358541882) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1121531563521933496) (lf 1004418178241675324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 107214867333178) (lf 134148203626544) (lf 10403094675)) (node (lf 3825508373) (lf 8265006119719660945432) (lf 3825508373) (lf 3825508373)) (node (lf 1549291054346977304) (lf 1117012562409291866) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3187075) (lf 738665111585325064) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 102265521143866) (lf 134148203937842) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 927827292662120476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 1004403881905946644) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359031) (lf 846753700323491852) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 765702101170208804) (lf 13355786375)) (node (lf 12953329817) (lf 702640714223419408) (lf 12953329817) (lf 12953329817)) (node (lf 15570960520) (lf 8043645202929371578414) (lf 15570960520) (lf 15570960520)) (node (lf 16846315731) (lf 14965686320) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 878301993096364056) (lf 828753594659766310) (lf 5301739535)) (node (lf 11476967565) (lf 756690509505986584) (lf 11476967565) (lf 11476967565)) (node (lf 12470404365078690807826) (lf 102262903799866) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 114852675792889672658288700) (lf 127556167467076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312389) (lf 13087604860) (lf 108856349327408) (lf 10537312389)) (node (lf 65424633258007) (lf 9150566928849641881624) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139035) (lf 860278797419986952) (lf 138003542139035) (lf 138003542139035)) (node (lf 3244301) (lf 828737104132898824) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 963883580894396494) (lf 1098979471933341752) (lf 51129237020685)) (node (lf 8389140541) (lf 819750800967778350) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 90166329212964) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 9003001976861882023948) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 81369766428692) (lf 155655)) (node (lf 8117414157133615939732) (lf 117660831416406) (lf 891816086218522684) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 1008908582387449914) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 990896932388569124) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 3359103) (lf 90165859467300) (lf 10268778629)) (node (lf 56628540203047) (lf 783705507516235792) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771213) (lf 1116988373421981742) (lf 14832771213) (lf 14832771213)) (node (lf 16577781975) (lf 122608163455026) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 107213659275292) (lf 1098969576328855590) (lf 44531361882121)) (node (lf 131403384938639) (lf 1116985076766146584) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184259220) (lf 1116998269026631744) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105535) (lf 122609640079442) (lf 2105535) (lf 2105535))) (node (node (lf 48929945329673) (lf 927841589735833654) (lf 1099005860212703280) (lf 48929945329673)) (node (lf 4362543129) (lf 6862972507520915324956) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 1004393985764278284) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 6936714439023520940044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7305757411287486660628) (lf 7158066364012550996100)) (node (lf 1564833) (lf 136347495825475) (lf 936857579513495620) (lf 1564833)) (node (lf 1630403) (lf 1008923975550238806) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1004406082137194534) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 878297594512916496) (lf 8560136017098110894116) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 9150422809263519252496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 9150566945342316298294) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643491687329514818043960) (lf 1004417078461595704) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 936836693155233932) (lf 107212853608476) (lf 936842186350690346) (lf 936836693155233932)) (node (lf 3825623077) (lf 9150404799263056248856) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215052822) (lf 981902374027870294) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067521) (lf 630578720528236552) (lf 8658067521) (lf 8658067521))) (node (node (lf 6789122479188201341064) (lf 927848738104918074) (lf 111055641018418) (lf 6789122479188201341064)) (node (lf 1116998273120780440) (lf 837755300114546716) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555800657) (lf 1044957718492545036) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162411) (lf 936825693676109836) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 1098959680724205588) (lf 11074117765)) (node (lf 6509830173) (lf 684626315713904656) (lf 9002956974950468698186) (lf 6509830173)) (node (lf 15503909063) (lf 7896026214343152943150) (lf 15503909063) (lf 15503909063)) (node (lf 111225898279995991730552880) (lf 122606955397162) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537246859) (lf 107212048302096) (lf 7748569349845961801764) (lf 10537246859)) (node (lf 1044936279962452104) (lf 963849492611383312) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712335) (lf 8043744288718243676218) (lf 1712335) (lf 1712335)) (node (lf 8389615731) (lf 1044957721713770556) (lf 8389615731) (lf 8389615731))) (node (node (lf 945840594210685075) (lf 113262785265742) (lf 909828284765110320) (lf 945840594210685075)) (node (lf 7852236837) (lf 7896134288639582126104) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 123153624727648) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 765686709349597192) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 963875884313002048) (lf 7305757431078695960632) (lf 14698127515)) (node (lf 1126004373065261226) (lf 963856089681149980) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 942181) (lf 1004411578487455764) (lf 942181) (lf 942181)) (node (lf 3522871) (lf 846753701665669132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 828752495148138532) (lf 13355901063)) (node (lf 15101075617) (lf 819747500822282256) (lf 15101075617) (lf 15101075617)) (node (lf 12175256455500754599946) (lf 864786794288775214) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389599349) (lf 103360468844592) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301985295) (lf 878307490654584856) (lf 91265371078694) (lf 5301985295)) (node (lf 1400973) (lf 7084252369413516525592) (lf 1400973) (lf 1400973)) (node (lf 16309215443) (lf 8265069192104676802624) (lf 16309215443) (lf 16309215443)) (node (lf 1056891) (lf 134155384815684) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5906137136) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 1008889887736987672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 860288693024784392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 846751502642413576) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 8117504242315940200504) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 963865989043896366) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 860288694903832612) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 738671707312914452) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 828743699055132692) (lf 1138821)) (node (lf 270363) (lf 119859854573658) (lf 909830484728037436) (lf 270363)) (node (lf 141300197728441) (lf 927847087629516864) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 1098983323445657636) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342585993) (lf 3473791) (lf 6936804524210208047140) (lf 11342585993)) (node (lf 100617059377319) (lf 7084369458605781860368) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 7896071254737473241142) (lf 1695823) (lf 1695823)) (node (lf 66528440295513) (lf 122609103093810) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82209907356971112272592904) (lf 837759151358033948) (lf 93463052156970) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 7084333434206809341976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254355) (lf 9150548944137946316878) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056383) (lf 1099000918718709842) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 936849882931986482) (lf 84626873552489231146975240)) (node (lf 106115288719529) (lf 783712104586002460) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101304989) (lf 1004403881369075724) (lf 15101304989) (lf 15101304989)) (node (lf 3473695) (lf 7748371178268217606156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 8560136008302017871892) (lf 2483101701)) (node (lf 1564827) (lf 136350381604984) (lf 114355115524164) (lf 1564827)) (node (lf 178125514752004) (lf 1008926174573494362) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449731119) (lf 909832139229970470) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 878304191582781456) (lf 936838887815807012) (lf 15944059559947)) (node (lf 101716168335497) (lf 8043645186436697161744) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297806) (lf 1116992771199991862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775554745) (lf 122607895248952) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 1116999920441557020) (lf 101158828261424) (lf 1812111379)) (node (lf 4094058517) (lf 8043618169236979400728) (lf 4094058517) (lf 4094058517)) (node (lf 1108007568553951382) (lf 9150593984532266614870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8657969249) (lf 666607514997129224) (lf 8657969249) (lf 8657969249))) (node (node (lf 828750302635278472) (lf 1008908582051905594) (lf 134148203774002) (lf 828750302635278472)) (node (lf 1531963) (lf 8043645193033766928412) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1004392886789505044) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359023) (lf 828739301008621580) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 6936723459416915230756) (lf 2617319431)) (node (lf 4362346513) (lf 6420169578360718196752) (lf 990907372917162066) (lf 4362346513)) (node (lf 15638077639) (lf 9150404811357684154414) (lf 15638077639) (lf 15638077639)) (node (lf 7852679219) (lf 1004406082405629994) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537279629) (lf 107212048400400) (lf 9002947946860493013028) (lf 10537279629)) (node (lf 10994736874783047434250) (lf 981863891120898064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085573265) (lf 8265123232001670463546) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255135803) (lf 111063492804676) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893637) (lf 119859855032410) (lf 1044936275599491120) (lf 1677893637)) (node (lf 11363716799950966112276) (lf 9150512885654113337368) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398212635) (lf 14965792818) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 74771354484744) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 1008911880586788928) (lf 846777890921480248) (lf 14698111115)) (node (lf 1548349) (lf 9150566931048665137180) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 1004423673115541524) (lf 843811) (lf 843811)) (node (lf 3506491) (lf 990868890010025996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 909817289648767012) (lf 13745036271623)) (node (lf 319523) (lf 963862688898400272) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 8265105211006091182126) (lf 14698537163) (lf 14698537163)) (node (lf 16645005554) (lf 14965833776) (lf 16645005554) (lf 16645005554))) (node (node (lf 13892722831) (lf 963877532842246168) (lf 936839987327287334) (lf 13892722831)) (node (lf 1548429) (lf 702645112269930520) (lf 1548429) (lf 1548429)) (node (lf 16309182611) (lf 8043744292016778559552) (lf 16309182611) (lf 16309182611)) (node (lf 1007735) (lf 1004423676470984774) (lf 1007735) (lf 1007735))) (node (node (lf 10268893319) (lf 981880387217866798) (lf 108857557303344) (lf 10268893319)) (node (lf 855785096552431766) (lf 783718704608559132) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9224371956382669815962) (lf 105012487815176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 990866690986770440) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 1117005970372755534) (lf 990893079266000952) (lf 103914386186389)) (node (lf 532543) (lf 95668786921518) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 105014366863396) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8560027921910960783380) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 936830091722637332) (lf 1138823)) (node (lf 221199) (lf 123156241973344) (lf 9002947960054632546364) (lf 221199)) (node (lf 9445602264933595545760) (lf 105564391473216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551800420) (lf 1004396186532397094) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2885787659) (lf 123156241842243) (lf 8117396144929766834212) (lf 2885787659)) (node (lf 127005875314855) (lf 819734304535265296) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 864791192335286326) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077785) (lf 122610311200818) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 1098971775351783466) (lf 79724190736521)) (node (lf 62125695688721) (lf 9150368770466037219352) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254295) (lf 9150566958536455831630) (lf 65426915254295) (lf 65426915254295)) (node (lf 1958111) (lf 1044957723861254236) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107210760) (lf 107214598438966) (lf 103358656905266) (lf 84628054252200188107210760)) (node (lf 136901614297257) (lf 7084369465202851627036) (lf 136901614297257) (lf 136901614297257)) (node (lf 778331) (lf 105012756250636) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 747674509863337996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 81369766592532) (lf 4630618117)) (node (lf 1826967) (lf 6420151563962208682000) (lf 115454627168324) (lf 1826967)) (node (lf 1630279) (lf 123156577517664) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 122606687289382) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1206973497100812292) (lf 927848735286345744) (lf 1098968476817063972) (lf 1206973497100812292)) (node (lf 128105521160357) (lf 864770301614358544) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192783) (lf 7896071256936496496698) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641238713) (lf 122608163520572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570256915) (lf 107214062026798) (lf 111055640870960) (lf 5570256915)) (node (lf 7852154901) (lf 837753101896597528) (lf 7852154901) (lf 7852154901)) (node (lf 53332287348761) (lf 1117010363654537302) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018049) (lf 738665108900970504) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959660571) (lf 1116994970222805027) (lf 1098992666072973362) (lf 3959660571)) (node (lf 67623924883483) (lf 864776898684125212) (lf 67623924883483) (lf 67623924883483)) (node (lf 106390194929471083827036192) (lf 122605479002132) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375413) (lf 6936804511016068513804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 8560036937906308562980) (lf 4765048839)) (node (lf 10805813393) (lf 7600761199080276983824) (lf 10805813393) (lf 10805813393)) (node (lf 15570960582) (lf 8264979110216524578862) (lf 15570960582) (lf 15570960582)) (node (lf 16577896691) (lf 1004418177033715754) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155205) (lf 107213659242520) (lf 1098968476817227812) (lf 1155205)) (node (lf 12550758539) (lf 1008885489690476560) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 1008908578629353530) (lf 15101206673) (lf 15101206673)) (node (lf 138004951417018) (lf 122609640030276) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 10537312403) (lf 13087604848) (lf 103359999082544) (lf 10537312403)) (node (lf 31339772796967) (lf 963853890657894424) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004379691844468744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 74772696678408) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 1116998271643877440) (lf 936849882932084792) (lf 15944730714125)) (node (lf 4094124061) (lf 1008892086760243228) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 1004393987374891044) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 9002956940865608237068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 1044925280483147812) (lf 1188963496369373188)) (node (lf 1368227) (lf 1116985076229275664) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 8265123225404600696878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 14965997616) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 1008913529116033048) (lf 846767993974652966) (lf 13892706439)) (node (lf 61026184060971) (lf 819747501359153176) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206034056095482002) (lf 8265123235300205346880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 974959) (lf 111057050468426) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 107214061568046) (lf 1098989367538040880) (lf 14429642899)) (node (lf 1107989974220062870) (lf 927833892684677148) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 122604674023432) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 666609713886167052) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 981902379597906006) (lf 936852081955340348) (lf 103914654638229)) (node (lf 1581247) (lf 1008906383364194358) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 909832139095752740) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 6936741465019331723284) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 846758097833033748) (lf 286725)) (node (lf 121508719730837) (lf 1117010366271782998) (lf 1098981670956597308) (lf 121508719730837)) (node (lf 35738222010417) (lf 927843789094633530) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 1004418176631062564) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342520455) (lf 3441021) (lf 891802890870865956) (lf 11342520455)) (node (lf 92370051022980) (lf 7895990169053459496976) (lf 92370051022980) (lf 92370051022980)) (node (lf 14832722061) (lf 1008901982364893230) (lf 14832722061) (lf 14832722061)) (node (lf 16712130743) (lf 134155384815664) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854089) (lf 89620399226904) (lf 91265371242534) (lf 26939175854089)) (node (lf 91277957943849737030778894) (lf 981877087944785944) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16376365266) (lf 1008911877969543232) (lf 16376365266) (lf 16376365266)) (node (lf 2105591) (lf 1004423677142073424) (lf 2105591) (lf 2105591))) (node (node (lf 1253401) (lf 878304194132918326) (lf 120952453791792) (lf 1253401)) (node (lf 35737953558553) (lf 1116985077034582044) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 860277698176778252) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 738667307924226060) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3178841) (lf 6936804515414115024916) (lf 1335435)) (node (lf 1319067) (lf 123158389555296) (lf 1098981670956761148) (lf 1319067)) (node (lf 581699) (lf 113260972867662) (lf 581699) (lf 581699)) (node (lf 136355080093864) (lf 860288695038050342) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11476787339) (lf 92369916657680) (lf 7674692301558441803812) (lf 11476787339)) (node (lf 8486322024707362447522) (lf 7896044212248988041232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967751) (lf 9150548930943806783542) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445950943320) (lf 122607895085112) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 720655664502898824) (lf 1008895937198424092) (lf 828755795830571050) (lf 720655664502898824)) (node (lf 3959840787) (lf 7896026202248525037592) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 113258020077646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8658067577) (lf 6789032397843495747592) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715631349909) (lf 864793393975787578) (lf 990895278289027122) (lf 101715631349909)) (node (lf 136901614182553) (lf 7084387479601361141788) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827031) (lf 76972190007308) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 846753699786522636) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 909808494495481876) (lf 10000343173)) (node (lf 2214830105) (lf 7895891089861657165840) (lf 9002920943954426413126) (lf 2214830105)) (node (lf 14430101703) (lf 136350717149304) (lf 14430101703) (lf 14430101703)) (node (lf 13577380161132323209264) (lf 1098983323579875366) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9731940491) (lf 1008895936393117712) (lf 9002902910864219226148) (lf 9731940491)) (node (lf 1044928033423917192) (lf 927820696397660176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513262256791076880) (lf 8265069188806141919290) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153058410315186360) (lf 122608163684412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 105564391891008) (lf 846777889042399280) (lf 14161191059)) (node (lf 7852204069) (lf 864774698855563288) (lf 7852204069) (lf 7852204069)) (node (lf 1549304248486510616) (lf 119855089844314) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3195139) (lf 8117306057544056471560) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 107214866972730) (lf 1098999263142838322) (lf 10537361555)) (node (lf 94905178124557991190806554) (lf 9150512887853136592924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564843680) (lf 1004406080929234964) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408183) (lf 7305757406889440149516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 7674611236765148987428) (lf 11208351879)) (node (lf 15100813465) (lf 9150287701274697891856) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 1126035163149394130) (lf 105015708942384) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 3154239499) (lf 837759151089598488) (lf 846767993437683750) (lf 3154239499)) (node (lf 1400997) (lf 6420169582758764707864) (lf 1400997) (lf 1400997)) (node (lf 12470512451469747699730) (lf 1116994970491748410) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 14020102025499227422780) (lf 127558314950724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 702645114753925252) (lf 819750800632234030) (lf 111055641018416) (lf 702645114753925252)) (node (lf 65424633159703) (lf 981868289972715544) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 1004393985495842824) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293453) (lf 846751501300236296) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 891813887195267128) (lf 51131384569877)) (node (lf 68723839311901) (lf 837765199477293102) (lf 68723839311901) (lf 68723839311901)) (node (lf 133056343589026) (lf 122606552743972) (lf 133056343589026) (lf 133056343589026)) (node (lf 3547567) (lf 738671705970737172) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 990873288056373268) (lf 155659)) (node (lf 8117414157133615939724) (lf 1008926174237950042) (lf 8117459208518689669180) (lf 8117414157133615939724)) (node (lf 96718788228421268288176160) (lf 102265856589882) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 1004423674189283364) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 3383707) (lf 990882084149411876) (lf 11342520453)) (node (lf 10847144912193109418018) (lf 9150368766067990708240) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1712269) (lf 7084387493895012302902) (lf 1712269) (lf 1712269)) (node (lf 16577781943) (lf 12818350130) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398541) (lf 783715955829489692) (lf 93461844197418) (lf 44533509398541)) (node (lf 855780147877691534) (lf 92369178296344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16376365204) (lf 8043744299713359953998) (lf 16376365204) (lf 16376365204)) (node (lf 2056439) (lf 1004423677276291154) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846101) (lf 927848737836482614) (lf 846777889042399282) (lf 48932092846101)) (node (lf 8120705081) (lf 7084333436405832597532) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 1004396184787566604) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 738667309266403340) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7748479269057321205780) (lf 1089541)) (node (lf 1826977) (lf 136352529055856) (lf 108857557303364) (lf 1826977)) (node (lf 1663171) (lf 117659019378774) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 105014501081126) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 9002857874867945439268) (lf 13624500363)) (node (lf 101716168335525) (lf 837748703850086416) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532684431) (lf 1008906379606097974) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445145505848) (lf 1004418177973239864) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 936836693155233928) (lf 1116978477548199964) (lf 93464394498090) (lf 936836693155233928)) (node (lf 3825623061) (lf 819738703387082776) (lf 3825623061) (lf 3825623061)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034801) (lf 8117197971152999383048) (lf 8658034801) (lf 8658034801))) (node (node (lf 720660063086346376) (lf 963877535123947578) (lf 114354578554930) (lf 720660063086346376)) (node (lf 1116994424628641944) (lf 9150422815860589019164) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 70925010313305) (lf 1098955282677751820) (lf 70925010313305) (lf 70925010313305)) (node (lf 3195179) (lf 76971719917580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 9003056024455457079316) (lf 11074183301)) (node (lf 2214797329) (lf 9150269686876188377104) (lf 990902974870650954) (lf 2214797329)) (node (lf 14430036103) (lf 8043600166933097791534) (lf 14430036103) (lf 14430036103)) (node (lf 13577380161131920359472) (lf 122606955413546) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1155211) (lf 1116982327450206224) (lf 936838888352776228) (lf 1155211)) (node (lf 1400875) (lf 9150548910053085855760) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 8265105217603160948794) (lf 15101206735) (lf 15101206735)) (node (lf 8389615723) (lf 1099000917242314812) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 117659019796566) (lf 936849882931986480) (lf 1220629)) (node (lf 7852236821) (lf 8043708241229526974488) (lf 7852236821) (lf 7852236821)) (node (lf 67626206978131) (lf 1117015861212676192) (lf 67626206978131) (lf 67626206978131)) (node (lf 3285391) (lf 74770146525192) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 963877535526600768) (lf 7453331383668640809016) (lf 12550627475)) (node (lf 1126004373065261210) (lf 9150548916650155622428) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 876647) (lf 1004413777510744084) (lf 876647) (lf 876647)) (node (lf 3359035) (lf 9002857861673805905932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 846766893926055972) (lf 13356032135)) (node (lf 8265006124671490523280) (lf 837761899331797008) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328513094792527882) (lf 8265069182209072152622) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389566565) (lf 122608163455024) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731956875) (lf 927831143637172248) (lf 1098969576328527910) (lf 9731956875)) (node (lf 12684927117) (lf 7895909108658213191704) (lf 12684927117) (lf 12684927117)) (node (lf 14430134419) (lf 927847083871420480) (lf 14430134419) (lf 14430134419)) (node (lf 1056887) (lf 1004413780866187334) (lf 1056887) (lf 1056887))) (node (node (lf 3691175943) (lf 927848737299611694) (lf 120952453627952) (lf 3691175943)) (node (lf 93696104730989123407757334) (lf 1116976278525575192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1004403881100640264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490065) (lf 8117414143935113560072) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 113260637323342) (lf 8560226100085774745656) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 1008901985317683246) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 1004403882979688484) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 7305649324896429572116) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 846758097833050132) (lf 1204357)) (node (lf 270359) (lf 1117012565295038554) (lf 8117477222917199183932) (lf 270359)) (node (lf 141300197728417) (lf 963875884648546368) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266164902) (lf 1098968476817285156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342651529) (lf 3506559) (lf 828752495953510436) (lf 11342651529)) (node (lf 96218610196615) (lf 7896026197850478526480) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 8265006136212335362102) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440164409) (lf 122609640030258) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 82209907429036952849072140) (lf 878304192388087836) (lf 909820588183650346) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 7895990173451506008088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 963883578277150798) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023663) (lf 122610311200856) (lf 2023663) (lf 2023663))) (node (node (lf 84628054144109948558278664) (lf 1008906383028650038) (lf 945857082320945202) (lf 84628054144109948558278664)) (node (lf 106115288719513) (lf 9150368772665060474908) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810589) (lf 860290892316508172) (lf 1810589) (lf 1810589)) (node (lf 3490079) (lf 738667310608580620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3342685) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 1826971) (lf 136352529088632) (lf 990906273405468740) (lf 1826971)) (node (lf 1459221259480481796) (lf 119858042634330) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 1004413778718703654) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 864780748316999696) (lf 945846087204765732) (lf 15944059559941)) (node (lf 128105521160359) (lf 8265006115321614434320) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125265038) (lf 100063880544310) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775456441) (lf 1044957721445335096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422724115) (lf 89620667662364) (lf 103358119952432) (lf 3422724115)) (node (lf 7852236851) (lf 8264979098121896673304) (lf 7852236851) (lf 7852236851)) (node (lf 1108007568553853078) (lf 1008923972597448790) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969217) (lf 6936642379230459625480) (lf 8657969217) (lf 8657969217))) (node (node (lf 828750302635262088) (lf 1008913531397734458) (lf 1098987168514752562) (lf 828750302635262088)) (node (lf 33539064487979) (lf 8265006121918684200988) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537232) (lf 860278798225293332) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3457327) (lf 846753699786539020) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 7305658340891777351716) (lf 4764803079)) (node (lf 6509830161) (lf 6715317483540607893520) (lf 1099005860212703320) (lf 6509830161)) (node (lf 14027382921) (lf 819750798014988334) (lf 14027382921) (lf 14027382921)) (node (lf 7986896979) (lf 105014769516586) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187981) (lf 734172511369134104) (lf 945846087607533604) (lf 1187981)) (node (lf 10994736881380117200906) (lf 9150566924451595370512) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843409) (lf 981886980865081402) (lf 1843409) (lf 1843409)) (node (lf 16846315739) (lf 122609103093828) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 123156577935456) (lf 1098979471933243440) (lf 10182728842672787832836)) (node (lf 11363716797751540088852) (lf 927825094444171288) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 67626072694859) (lf 127558314950719) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 74772696662024) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 1008913531800387648) (lf 8117414170323392626744) (lf 14698373275)) (node (lf 4362575931) (lf 981870488995971100) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 1044957719029415956) (lf 942187) (lf 942187)) (node (lf 3522875) (lf 1098955282677530636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 936838887815643172) (lf 13745036271621)) (node (lf 352291) (lf 981877087407915024) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 963865985285799982) (lf 13893197963) (lf 13893197963)) (node (lf 2023543) (lf 122609103093808) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 981874339165716504) (lf 6936804525309719674918) (lf 11745222795)) (node (lf 103365502861452) (lf 9150287705672744402968) (lf 103365502861452) (lf 103365502861452)) (node (lf 120410953375891) (lf 8265105220901695832128) (lf 120410953375891) (lf 120410953375891)) (node (lf 1007727) (lf 1044957722384859206) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 1008901984982138926) (lf 1098987168514752560) (lf 12282175639)) (node (lf 1107989974287311014) (lf 819747501627588636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810525) (lf 122604673859592) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 936823495189987336) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230805) (lf 113260637421646) (lf 1044936275599753272) (lf 121506572230805)) (node (lf 516155) (lf 864791195288076342) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 122606552907812) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 9002749779680795328532) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 945837291111596052) (lf 1204359)) (node (lf 778267) (lf 123158389456992) (lf 945859281747066940) (lf 778267)) (node (lf 1153027620231151776) (lf 1116998271979421760) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361843598311524) (lf 105014500917286) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5033271307) (lf 734170311808974864) (lf 8560118002699601379364) (lf 5033271307)) (node (lf 100617059360903) (lf 9150404794865009737744) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 8265069186607118663734) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077753) (lf 127558314950706) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059465) (lf 927848736091652124) (lf 846770192460955690) (lf 114908697059465)) (node (lf 62126769446929) (lf 783709906368053272) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003847) (lf 981897976786665550) (lf 65426781003847) (lf 65426781003847)) (node (lf 1958079) (lf 1099000919389798492) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252200188107194376) (lf 1116992774085738550) (lf 891816085010481202) (lf 84628054252200188107194376)) (node (lf 136901614297241) (lf 8264961085922410414108) (lf 136901614297241) (lf 136901614297241)) (node (lf 778327) (lf 76972189843468) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 765688905688498188) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1098959680724041748) (lf 2483200005)) (node (lf 1564815) (lf 6715299469142098378768) (lf 1098993765584617540) (lf 1564815)) (node (lf 47834057990151) (lf 1117015864165466208) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856913457) (lf 990896932522786854) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1206980094371930122) (lf 963859940119330832) (lf 7453376408669798318116) (lf 1206980094371930122)) (node (lf 128104447385737) (lf 7896134284241535614992) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412305) (lf 8265006138411358617658) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303956185273) (lf 891816085010505788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 100066833752118) (lf 114354578407472) (lf 5570453523)) (node (lf 4094107685) (lf 7600923333064909127704) (lf 4094107685) (lf 4094107685)) (node (lf 66526426882073) (lf 1008926170815397978) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248821441) (lf 738665109035188232) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 1098993765584617522) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 7896134290838605381660) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564942032) (lf 105013292974100) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 828739301813977100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 765702099828031524) (lf 9597689991)) (node (lf 12953329821) (lf 7895909104260166680592) (lf 12953329821) (lf 12953329821)) (node (lf 13960265864) (lf 9150422825756193669166) (lf 13960265864) (lf 13960265864)) (node (lf 16846332147) (lf 1004423674591936554) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286285) (lf 783715955561054232) (lf 9003001990056021557284) (lf 1286285)) (node (lf 102816082649227) (lf 1116971880479064080) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 9150593969139103825978) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 6376063044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657349) (lf 136350717468792) (lf 990895278289027120) (lf 86321931657349)) (node (lf 65424767508519) (lf 9150548914451132366872) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 1004384089891045384) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 1098953083654127624) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 101160975892536) (lf 33537051025421)) (node (lf 8389107771) (lf 1116978477548830748) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 860280998322323492) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 1044912086343942156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188963496839159812) (lf 3219847) (lf 1098968476816900132) (lf 1188963496839159812)) (node (lf 1400995) (lf 92368641425424) (lf 1400995) (lf 1400995)) (node (lf 14832771275) (lf 981880383795314734) (lf 14832771275) (lf 14832771275)) (node (lf 113038991888536552793096246) (lf 120952655151152) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13892968591) (lf 89620399128600) (lf 846767995316830246) (lf 13892968591)) (node (lf 26941189316623) (lf 837761899868667928) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482323) (lf 981890279399964736) (lf 16443482323) (lf 16443482323)) (node (lf 974943) (lf 122609103208522) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 1116988376039227438) (lf 114355115524144) (lf 12282159239)) (node (lf 1515577) (lf 963862689703706652) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1004423672310235144) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 666609715228344332) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682645) (lf 1008923975214694486) (lf 945859281344299068) (lf 121506840682645)) (node (lf 1564859) (lf 100066833334326) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 1004413778584485924) (lf 7986798663) (lf 7986798663)) (node (lf 3162443) (lf 765693305077186580) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p40915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff420e441987fa10622e1c5a30b8515d62d285748ae316942b8456f8b4a15ba2b9c5a50ae517062d185c08b7f168c2df45c58b4617129b7c42d26dd4da61cf9368a57f169c95f52c388024b0a958c27d25614e262d1859126a54e1e0cc9385907e1dfe43b877e86270a94155860f06254e0e93e82ab0c16118a9c0c161035d4dfe26c812aa6fb0c3c07d80f301311e463c88224a6f7010421d53798c4e4dde2ee86749047211441147c990ee1f22435c7f110d54dd612f841ea6e7099420f46c980c61b229b8c723061a090a9b7c06f0c2a114a9b6c0fb01ee00b29b5c5df00460aa29b4c4010d0e05dc1bc500f8b361ce42dc4fb1a01e457c0f18fb0a4e3074c938536782f24d629b2c24b07b206f40f65363849a211c0f6878d8fce1e322dec59b0b793fee7fd90ff03c63e7279cc40102ee0dd279bc83f10eb21dc43a4f2f9e5e2c041c48afc9e5f0e4c1c58bf69e473cdc79781e703d23c8a797cf3903c63cba9b0c60b0c4d3cde79b8f2903ca3dba9afc063008e02629a8d35116194d76218850aa6b707240658208a6b3169c346844d0a6d0f3e1ff83cea6af089c11881aca6ab01240318098a6a7099c2e147b38fb21eca9a8cc1f070e30029a7c01b004602629a6c61326914d2e00f8098a693018c15546138c26183c391534785b20f329a2c25b03594d0e18e8c6a8ebb20e43ae529d84fa182c15347b5a53a1ed29a0c0e306090f461ff83d0a67f072c107533d8e4e19b4372533b84ba034c096431588060c5299cc3fd04be106299bc5eb0c3d0b4e13b809d05a54cd618893338c72179a998c5130a8d4cbe2328463094e114a996c46524e6118a210c73f084110e62f584389e4f3c9c7a8810d1f493c9e08781111e4d4cae8028f51031a4542994c04f02cd4c9e38787050d8d4c9639486e4a64705e429a532187fe197c1e95291885218b4948931aa63f089c11881aea63b0ffc32f83cca63709dc05182d6a633198428447f190721fc298bc227046206d298ac7f30ef31f643bc53138bba1b7293ec61524f94c461fe873f04da1072987c73f09b61712986c4c30e6a18cc420930b90c6218432553098e7e09b420f53078c660fec18e80e306054c16079812ca6071cb420653018b361cd426185baa5ff09a420f52fd885a16a42d38452a5d709ac97541b78e7e06da97dc6b70d7e1c8a098c0a305a904ae098822b0255171e13d804f050d06de2d1826d0b8d06ce0d98229036d0db61fc836c8eb71d6c3f54437806e10da97cc42d00d203fc22952f7a5020de297ac5a7250600b40e38242a5e71f6c978c88f0f694bbe41e92ed910a1e1a975c0f3025d0aa613e82a8a4fb09f493e52e987fa1cf41cc8420a5cf0ff421052e5837e1572954c5a901fe4aa225ac42d062a12d40378452a5c71b5c2788570a5bf166c12c92df0b764b863f18843908a210a96fc25908214b760bb8265072e06d296dc6d5038a0f0a96cc5a30b26170a96bc287009e143a109c0f304d2049a108c211044e084a96ac60300ba1112969c0ab0bc2177c17081cf00594b46141807b259f1e743adc87f0eb54b3626e92b28d9301bc23146c58d921c1c36252cb903e223c3bd52c98e8a1fa2963c4330ea71fc43a992c58f420a0a219c425086510ee212843aa583096c0d847ada5821eb2961c69103060de23ffc7ff258321f43f44f659eca042c8a852bf8d22060c29a52bd849a08942dc878f111e20ea3bbc85b0eed4aee1128831110a1e4295cc16d0cf2067435792b78f06211443c52b5845608a418a871706f54ace2d185c6a563182c15b837100d60aaa957d2ad034e059a956d299048606840b352ab8bce18f432f8722a53305140a182428f4b17e494d861f25321e92954c63b09694a9e201863b06294a962018312a54707cc0fd80cd2506090a950c5a909691eae93f82428eaf1d5c3d547fb90721fea94fc7030c9a223494ec88f10b91fd643e87fe8e8b1d143fa529b800e00042fc8290a53321f4429529790fa1eb240dc7f710011d3e3a7881aa52b002400085f70885215630f87498e922152949c61f0ba219c23fbc7490fed4a46237928f900a1ec23d3c87f0f4d4a361788fa6861f100c18748058ea62012945c7a710fe1eba944c87d0f494a1e2fc861e8237046c942c8410edb218c3b6528382fa0604016528182fe05ec016527f82ea05cc016441f87fa107a93ec06f055549ee3e7888f1101103e1fa840ea4f31c3438482db062549de93b838f0702300293bcc1f070a2fda591d27524ee0e441c28b22a4ef49d464d8383169149d61c78381071a2cb2939c4cd08a549b61148231041d47c60bb81b4a3a347449369195066e47c2936c343065646f28e8d1a123a20cc490e5269845608cc107428384e60a0a932d26924da4992930d26124e60cac19f9088a4e7468419690a69f6f3edc7c6833b1f9d49b693690af065a46aa938c70d0e0a0b741e85269a4d20d0c195833f2125499e9338343067e41fa937c70d0e0a072c1e7526d86620d1c841525fa4be276c45c831d12d9497e92f897d06322332935d06f067644da932d26524d349a419b834d210149a6850833323352a0e18d831f1505499e836834d22ad499684a918f0676476a931c38d071e2412930d19521320ccc8e8525f86360c7c456525d80ce01ac121525b86360c7c5474435884a10d292cc2590819) (ReplayFast.packedGroup 6 0x512e31a84a2a8931b641e743038c6a0c0aa23c61f288b1d243ce54438e120c52a20c7e3287f210c2de4795900a1e52a1ec0e30c664d02a1dc3e70e5a103aa1cc57f0e5616eaa1bc2d90e0a1c241e8823327e14c3618e930ca86b4fc438883d0a86706f4a18c6d3078950be207942d8dce50ae42d87dca853057c0ac802c8f57100c1ea92a5059e0b8c1e282cd0372022c3d55427901a2142a12c73f2811508e2ca826128431cfc2e1541f8b2a507613085c0a7a307349e853a5a74a192aa0dc4eb264550662de93850339036e06d816504154e4e39a93932601505e039941585120b1aa09c40d27460672a08c37f16460a54187831505b61c5ca07d28106f5503607684a4a8171b6c2ba540984ca0e8497341bb837607b2068c0d1018e00b2a03c67d280b05c429640918122500e1318126a803130c18f93b4a7ff05dc1bc53b18c624ec29fec4d7036d4fee18c80e327f3103c9de8116a7ef1b649fac1cf07a54f0e319831b27854fce07993f185b24a929e1d3c310ce192a9f7c5910b7d4fb69768790a7d71b9c3c6c78d11154fa62cb8506a7cf08ac11c81aea7cb05dc1bd53e380c60aa29f0c12d09124a829efd3930b754f7630582a88f6709843d953db80e6118a9ecc1cd0ae54f5e31884a2a7ab09ac2e053d38da215729e8c4750ae54ede12693b6a79f096c0b0820aa79b11dc05853cb88ea4aa29e4c475278f075c36d8572a78b111c25b86f18e2e14da327c0d70259192632786f10c914f0e12593c18e6e103a9dfc4d902594ef63b787e2a77703cc95253b98e72103a9dbd30125de07ba9dac739081e4ece97085baa763039425153afa74a19329d6c8610c99219e3f28866a75701743a187e8a753012414353a7a5da1df29d2d39f0b794e8e3c187e2a74316ec9cfc84310c94e7631d92a4a73718d4182477182321dc432653998e9e1fba9cbc0e50ea94e5611c81b4a7271b9c9c8c85b10794e3e26c938a88430ff421047b38b2a17123cbc7b30f2d4e360ad81b0a707213441d53718eaa20ea9a8c05f00c2090a9a6c15d0059046e261811b26014d1e1128850a683045c99ac64b0ee31dc4433530f803a0262981c5770a1d4bde12d9380a5cb033401652df888e14da96bc6d110d94b4683885ef20fd4af626b92b2a5731f5c42352b590b61baa25ac40309694a8e2d392a2a527100c9b8529188024bda939c59b257949662f49292862709f41894f2f84fa4e0a44cc4032669225e13e934c912b00d4968489384f64b5a448c53f2571223e1fa92de887300dc21c488d81464a42442c3fb2681220e201934690ff3cbc9a8487d8b464c3a43bc3f5260510de2128436826318b4098486d8b3a4b92431c22d256921162f6828288230fd4208430387f60c0a16bc27705ad0b5613b82d488e710a423945bb8b3616ea222c42708890dbe1fc836e852709d4149428f84ea0a3a148c27505210c161fd830488df10a4237436b87f20daa1b4c3f906d10f061fb83c0860f0fec183483987ea4962206c3f50819102e1fa840a88130fd42044833885a49ca3f3c0410869139e21584e68883109c2204443884e110a271c42b09c5139621584e48abb16742ae44a38b42128a3c7c7e70f1d1f963f387e48faf1f9c3eb47cd8fce1f323dcc7e70f711dc63f38770844b2114112478b908a1e2a406c84510191f6642288328edf21143b74783908a1e0a008c7d900211e8e3ec87a28ed31f643b4475f8fb21d7a3a8c8390ea11d9e41c876690c3218c430480b90c6202a3dbc8630f6d1f0643b87c0904321dc4104141910a050242dc885110520c644288308fa322143e847bf910a1efa426c88f10991d564478754905f223c417481f911e207a404c88f10111f3e44787ce8f8b223c3e2467f90b619fa434c85b10d120d642d8834905b216c416481390da204a3b2c86d0ec920a643f8828902321fc40847bb90fe1eea3ccc87d0f311d0e43e8742902f21f440b4703912a1c0a438c8990e0521be448870290a3225c381484f91261c0a426c88d0e0519fe437867e909721c433f45db909a176a424c84b0bb51e6642485da8f2f21442ed4795909e176a112c79704491e4e3ca82248f1f1e6411247738f2608923aac78f044905063b9814080231d5400847518ea200423a6c74d00211d2e3a580108e8f1d1c00847438e8600423c3c24d0b3616ec41e88850f0e06f40f688830da61b9441d888f0f9e0cf41e143c787ee0f1a1dfc3f7077d0f0e1fb83c2878b0fdc1e2455b8b3a156a293c59f0a4d14ae2cf852a8a53167c294452d8b3e14b2252c5a1094911b6214846c88e310a423844e9885613a22dcc59b0b7116de2cd85b6a01f0964807535585624d52210c26d08414d4e2d19352a69309f49a453238b4e4c8a980c25726014c6e316931aa71709a498252d984c24b6296dc3f725b54b5621392d4a5c71694971431188060c4218bc403062d0a1e13d8286897316a425c456d8b4a15b223ec42f08f912ce2d484b2896316a425844b78b5212da1bbc40106ed0dee200837a86fb10041be43d387fe0f4a1e6c3ff07990f2e1ff83ca855709f415542a784fa0a9a156c27d055913f621884fc854b09f415245398b4e14e229bc5a70a6d14d62d3853486eb10041ba437988020de293cc0f724f10b8613f82e088a710b422945318b4e14c2299c5a70a65106e1fe841a883b)) (q (ReplayFast.packedGroup 6 0x6f41fb824d0b364b9c383870902122a7c19183c30faa1f443c5886f03da05be33e8153159e293c0a8c17925bd04260de824d0b3604243c281ed029e054ca358a4e821306f4417866b01c24a84233847510da2b5a05bd2a9273a119c23a82cf15ae0f1417e855c816b15fc126872b0b360b445168a2919c60fdc0de86d30f0e12fc6928109064e322407187c3199232d419183c30faa210c3c582250b7205440f7816f02d605c405a80b70a8e20b43a64cc9872a310a3e1cce30da606f42bf824d0e56166c97387070f861e1444081ed0dca0d2419e91348f871f3c33583c3064632d2335c3f70eaa05a41bc4327837a4aa49ce846708ea0b3c6a283c510da0bf63ec87d4821306f41fb810f021207bc3c287cf0eaa0f0c1e2816906460b3c65a939d19120bf4621884d072a19dc1bc42d18afe1cac26193010f0e20ec42092f1105e2184168948519920c9c8bc92a9111a4c1c62f432788ce11d496b8cd885a315fc980883d25da20fc3bf872b09861e1c1268c110cd610642bf9301107a216c39584c30f0e527c3688cd90b1647b437582f1068e434208ac2d1022a2eec5ef8a67063a2e5ca498a6717be0c745cb8b8704ae12ec395859b07ee1b4ca4585770af22f54193837f07420e5457b8ba302d60c8c2668bc701ca18c43d585bd0a7a2f3c27585090f86141a3d5c83f10761f243e794a306d20f043888289059e0c42193c6d3172e299c12b8bdf09761cac20c92e70e0e1c143849279266a0c9ca4a9489178e2e8c31894a31076217444087ab0b79529611985728f57169436983f7126224d4395859b0dc6191433486190a0e13ac5e7867d0a7a21bc57b87d1012e06d411c87aaa9471f3c40483c3094606e42338572822b12ec395824d0afe50e43c3883d25da045455d9435155921263a48848a86b09341f5841f08321c1453e83a1149e054c0f681b9079d045625d824d287220f4976883f0efe1cac2bf878705a204546848ce3043b0fac20c837f18860e841ca8b6f043a32d208ac2d10afe12ec3958787063a04546618c6b137b0b644de49c1852a0c4418787170d9926f6395857f0f0e330c9c986cb0da234043cac1d707a504562bf824d097650e441e92ed107e1dfc08a876d863a0fac20c943506fe2fcc1d08395163a087462a46cf8dee4e4a08ac4bb049a50e441e92ed107e1dfc395857f0f0e304408a866b86fe0e841ca8b3b192608760a9816b03e2042c0ca411589761cac2bf8787063a317c60889bd13820934a1c883d10b619ac976821d108221843b6883b10124b9c08a80b5293e1bdc36786d119b24cd466486eb0c8a19bc3ca549f8afe4e4a08ac1f1022a053c0a98073293d087610e810503dd4cd62c587090e0a03fc23a8315097215b414c829726691e5625284a30bee1e54238549f83662ceaa44c295062a1b3611c837a85a31b345dd8bdf14ce52242bc8bd505a2107c20c949f29430e545c3549f8e0a2e8ca4d8baf293b075c1e7549b864644da168c2d1170d525e27592bea92b03840728315178e11d42b684b909d61854037883285a3095c39584bb07d62ebca4b85bd07ee52242bc8bd50aee166c16892e728120dfc1ca8af7174614f40b58323179e13342758bc70a0e142407286310f8719a40a783550f86203411284a30372119c2b742d189760fac5d794890e0e1c1420a82d1172e0c9c2bb857917aa2ebc369949510ba1f3c1e181b9293312042b9533589d620ca193c32317460a541bb42d1926624bc3958633266a070631980e30da6095c08c81170062526442e92f10f9e4c1c1828cf105a201543b08743064e07041e154998c661cac325549790822184a4ac4bb0e561334a428bc6a9272ebca48c3eb28695206420876d10761f3ca405489a9120fac5d7948b8da64e4aa40c119022e00c4678c0c1038602741e246cd89761cac126857f28721e1c678948b183e1b3420f539d81fe4e72366c84110c25202335c66b0d9a4c92a47c0bd291b1da43f9548b8afe522425d857f0b561d04395878707d63042a3fc7f3087533c62bf84bb0e561e1ca3f84bb049a50e4a45841f15763424661930d19e231aaa45c72b09760934a1c884110c252046848cc319e231ac0ddc6330c9505460a881ba99e3342425d824d28722104430872b19e218bc3254cf1849a50e442088610e564fc407f948519e1520625d83eb19c65214a40547f8afe51fca44c48b22bd521e30f94838e921faaa3fc5ab0e8212ec1269439108221843b6883d25da20ec978872b0afe1e1c20a83eb155a338ca3f8c5f290603fc66494858c62192aa41d2790976270c4df8709254a0b8ca4182cd00e6046410e81ed029e054c59d808b24fe06c2a41cce309761864326863129031334664547f81c618cc08c88850c9a51f603982890c320b2aa3dc0df267d51e60239351005951de0d4804728eb4d4404c5473a72216e2a38c4750b8216fc11387050ae551be3ec81bf0da2089428b855aa8db1cfc959546b82ee06c29dac259276951a6410883ea8cf111c22e5465906220f2a31c1ef28c31e2c3f1545f911a15729a0c63101ca4d02a2ec2bd0b8d50d6a1b82d9083e089c1159434a8b7207c41d85bca8b305641045457861e0ac417b5431837a50c2a2ac1c7039200b2a18c3e12861514e0e6820ea8a3217432553858b7a4e140cf544f8566171aa26c6890e45) (q (ReplayFast.packedGroup 6 0x30fc8f68c84942f15e450b4a29945213ac3878570990310c4217856e942f165c4368a1698734db42d2824325020dc43e187110629070e1fb803d086a1fcc3b48cf101821f540e18224942f165c1f880df083e49a4108820f0e1205740b281cd0392286450b802d190233641ca8c3899b33364a4d8cac99030c7461c8c8123db0a5c18a515f81fe0c52499c59723da0fc48af8933284e337c65892a38646469a911c395187d47b62cb83f101be4cfc10781cd23da4e4a73cc0df042107060e08b6f145628bc6a2816103620e846214d458b2e08c40ba8173279e036c972486d87da51ea0e0cd4b0e5607042bc8d4510da1c144254a2d8cfa0db2514c4eb0ade14d423c928290db073412b859727a215cc2b88d2508ce137c27584bf01ca34e40b6853d0b7a20fc41d8821101214ac37e84a283830704425c3f1083d07066a5870704ae1cac5178a2b0b2e0ff40b78415244614f469c81c1037208c40e681cb0a6a14dc6a291ed09be111c2ad8d25105e12fc10ec83b0b7507062cb820f01b60834066928302ba4a8c29b8069005905be1f88418816b02d40b78bbb03822f6a0b7c0b502de2b6c0e08aba82df02d410e816f1a0a151e26b85468f8711e40ea85728117022c0da81b302c649fa045c083011649fc9c6802c8f57007c0b345478b221702194c4750a8d05be0b784d706511dae9d381ea8cd71e3c407432982de19ac2bb857d1a820ca436d81d729310ca6335857d02de12ec394824919be06f4369876b099a34840728631266a51442d083f70f9e20243aa884d078a0f0c25184a5014618b419485250bfe11c4402884a8ed712eca138cb1099a34840728631266919ae0b7866b1266122c1f5915e8cd712ec394824919be06f4369876b099a34842d080e50c624cd46589427187e0e5466492e722a63214383866b0f0a22040f6834926491db63c581ec8ed712ec2c58d410ed632145168e788ed721b42ce86d3037a092407186330f861eac3b692e703da32c4383814f02a619ac5b5876b02ee06b4039811890db1b4c3949427145232c217ec73f0b8905be0b7857d0aee51b46a0886d279224cc69084c105f921b60b7857d28da35042bb87290492337c0de86d325ae21b469085a101ca18c499a8cb1284e50d41ca8cc925ce3214383866b28a150d6a368c3ea84f0c7461f8cc919094cd62d083f706460f0c3ea87d1101a089443784a502d205c433b843d0a6e34d2436c577279611d4642831d10da456a96bd46d0982348423a849305ea107c2a3c7050e1215cc11992a082df05bc2a3946d12660bf22a3c16f0a8d47b636986d119b1151ea368cdf0a8e32143b68e799962332461f476d8da606f439483230eda0f0a664c39525ce2a3e3838709291128b6369872914530c8c96d876d8f9e1db22a3c6d3037a51b4124831d0c6639e43e187ab25ce453c0f68707069219ac440932482df05bc2a349bd8f1a07ba0b7c4c128da34844de86d102de35024ded46d2922321449983b509821ca41f5915f0b1635040df876d25e220bca2f930692670c74a488c84925f1e2c3ea4547a8da337c3e1854690db0bd424947c3837a09243d581ed02a62dac1d08c3e8f571b4c39493ea8f0f222437345478a8e1b4c0de84c11a424b9c383878725e21f3c1e283c3059e0c8c9ce8cb1190a0ddc319828911091e1e394876d91021b9a335c0e307ee4bc43e7866b0eaa22141e183611961151e3948249021e0d7e0de86d327d607ba10ec0b51a12352c0e0c4d728d904563bf8772816b045405a81c117762f7c53384c329222e5c18e82fc838302d4126857f03822b7c55d821d287220f49769434864f17ac21d421d897a2b142bf872b043a1b9c368816f15ad0876444878b286907062bf80b5022a1cac0e084c326022104430821d064e31ac0ddc31d03750c9e26189bc843b15fc980883d049a4bb441f877f09861db417e41c18afe093405a81151a120704a1c883f107a1dfc976821d05fb0fac8ad41c1897e349417e86d103810bf625f8d25064e524464482fd01c60fec25f8d250afe09342cd8cc9196a0d7c0b78d45196a12fc692857f049a1cac2cd85470f0a22040f686e5067a0fac89b4547905e1d542ad816902e2137c69c84470a650d7e07183fb021e07bc621878507421d540b58b6e864f0fac20c42fd837e07066a2816f8b164f2205ac1150e5602d455d8d0919862eec26181098afe1e1a05ac72b016a2f7c5338baf09861b4ca4585770af22f540848b97063a05bca508ba3064644fa0b7c633063a2ebc36983f709861cac2cd92e7229e1c1c0b792f1109a2214144837706be2e8a0b7c31d098624cc497876b0381042612b84c3175e4f2c5e380e50c6204241bf94a117460c8c0b7821b03721eac97185bd234210545c3940915ee14f45e784eb05a319d4283416f87ee166c1e187d110de19dc0b74109a7962f1c31880e5175e0fdc12b84c30b364b9c383870502122e8c191816f037215c42b984eb08ce2f3c251867d284d05be1fb83c30faa203411284a502d205c421e8537179d042697387090e0e52245c340b785b64a9205ac72b0b3609342bf80b515be2ab41fb81bd0da61e1c25e8ac5016e2a3c319810905a22a7c19183c30faa1f443c5886f03da19dc0b742d1849a166c1cb8a4f02a607b43c292ed109a20f433b85b90a7a2b3c0c192de8213) (ReplayFast.packedGroup 6 0x14f456d4e47a59e0a0a721c40107fa0ea271fc5a101da089271aca3f0712290a3a8c09d027e0a0c3a887a09c5f10042018e2b8c2a01bc1564e27832601f2711c0a30c5a11c270dc09f0181376e04d80c09b6f34241c58c989b171edc3c94d659b6e35946c5803d1c5d35966b282f31bb536de70d8db71c4635946ed83ff07fa0fcc1778e1b045a08d42cb820a9c4738ac19a8e229c3735946ed8e231c36391c17883371c55387e04e80c09c3735946ed82f31b160b9c70d809d05e238ac70f80c103d2390a70fcd651bb60ffc711822d046a0ff43b092971c4e38ac17382f31c36387c6c583b726360b4c71a84851c7e083c0f48ba70636540e1f28be09c87141471f4e279aca0bc46ed4d659c460ce41968333067636dc7138e2b1c8e359435e8e430bda543c1018d8b00760a0ca81879f8eca1e7aa87c3ff07fa0fcaa81c3ff0806076c1018d8b0182026c04e82e11c353596711832d1c4e0ce46db840107fa0eb40d48d65006a543c3d095030505543e71183391b6e0cb471383fd08020eb40d48d65006a1fc4a618e2eaa1b1fc421d550b8d260eb2a84c5f7266d541e32d813f09cd541600b8286aa0717cc71755018e1a1c6c36054ff8802100ca7ec063054914ae29f852aa9f70f9443b54f987ee1b4c42652e5845608cc97254f787b605c433e832307020db443b94f58f8a1f6a9fcc73704aa0c7c9fc54f380864b1aa78c27f04fa0c42a77c4f90a7153b633d8323070a0daaa75c6d30dcd02de016936d016d53a63838536a9cf08ac950544b81da512aa72c3e9198933662bc86d10e560934a1c83e919b130e612b80e5187216f2a71c0d504ba083aa70c2650831537e02a803700fa53763ad8434a9b719e40b6873104a606643bd877f0f06207c41f88790a5a16f4357843d0976186423054d983ae1b6c2b851ed8e5647b2a6bc73b0d8503c607780f10059533e2c9873b299d4ef69de8410a9ab06f436983c285fb09b417e54d38d1e0df2a68c72b0af216eaa67c2610b854b3613592cca99b19f40b8836ea9970e8ca5f54c98afe07ba295c16d0cf214aaa63c7c90fa553163e8886ea98717cc21d54c1a7221baaa5fc73d25cd0d7e1f0835ea71f03549c754bd8f9a211aa5dc67b07161aa2a55c38b295552e61c5816b0cf60dbaa5bc631109952d60c18538a833094ca0c54b38af22be2a58c6d1142d52be129819ca95b19e435554ab82d6529a0e3c1c7041105260a58149048550ce6078c4528662e12a54c4eb0a61529e39882530a8250629a6c59701b6083c10680cd2699528e12883e50e5a0e3420654a183960f4256bcd1d097e2b5a9c0cb730af22d926a2c25b1a8a4e02692c59701b6070c0164ac5958a352c56f84bf1a492b1656284c309823482562cadb097a2b12a4ec63b01fe12da435c5ef087621ac338549983924f3607c93cc945b05c45165495819a11dc249549383fa4a62a44c7d10fb9521ea43843aa77309649dc548587022a7aa40c255260e1cdc97887db082151ee4269450a50b4a1408b53418e6a095c9a0546d82e219f411287cb06d951ae07d829f0629517e0ad8163005950d6382949ca6e313ac29a41078b3614f40b693710b7904160de83f70492041c0f5810502161dcca13c77f0329041e3c487850efe1d540838194a823015414953df89e614228afc63b22bd4e9e187938d84720df299ac21b0329326e0a9824703d931ae36886e6925f1e0c3e5416f925e07b205ac33b1eb101d605a816f1a12165c36780749873128c405c80b10811b3e06f83ef267d01d62cb8abb00ea3414300c4d70b81070e0e3815d041501d666186d30b2e037c03a8161279e06e40e68d010af24c0441d883d105e216c2ad932509be19a4286407599862d240e183b3075a10041ad837f0986095c2cd86d307ee165c39489dd13be076c06f86cf291615e468081cd01b6082c0a7815d187231ac0718633193616f441f883b29021dfc978884d0ec2067c182928900ea18041494c9b93ba277c29e8a2919f51b3e200837f0b2e27744ef831d18d60a5436785791a02073406d820b02ba30e2367c31d18d6095c2cd86d307ee165c39489dd13be4c04367883f107620f4426877f0f9e216c33b932519360f041e182cf03720c3c06d820b02ba4db264dc33d06fa05a40c181990a7a33ea0e1c59713ba277c06f8c9b063a070c60f8c6b24d2083c10881cd02ca3404a08857923ad326e5a48cc3291615e4680933519362c8c1919134a66b07342cb92e3258633ec29e915122820cc433a918a8387037c5a482570b36330c369859703b64cd464d8b2302d60c8c7da9191020a070a99ac31d18d6100c60f89dd13be0a544e082e305b60b0c99a85791a0216940e6820b02ba51e299ac59b0da60fdc39493010d9e20ec426867706ed4b9606f8208a5b70c8c96d4fcf86460f0a7b8d1631f9e042c7b852d78c6231c60b88c70a547060c29b522382f214da8f6c5b919b34e44372416fa84605ba638c59f07ee19f4191836d10db1f3443841c181ca038c638416f8b2e070456d886d02dd285e39593de82df2ab40b7859707e2037c10781cd15ae15e453e839525462a7a499c315052e0a7c1d741c18b2e0704499816f142e21b466c4cf1a6da0c5266cc16f144628842cb83f101be107c934820f04221c240e381c902ca00b466c922319be526c6584cd9863a)))) (q (q (ReplayFast.packedGroup 6 0xc7c6168acb2adb035c0484ccf8b52168c2d38d110c621694695870b045e16641cb83a5083e0fac6518d3507aa333c33d872f298b1b54a6292daaac716a42d38d13048208bc25d84bf2ac604b4566556b8482169c11785a9097a130c0948abeaad309042d185a7045e16a46888d3309822b2c094c0930251559e78485a30b4e16a4ab18d111a661304565809308c9558e78495632acb124478e55638b5a3c629d6c7370815366e2d38d9b160936fe9d687e09b373a0c2d385a316b616a45a6871d04821c2c1178b5d097a1cd46df8dad1b36360415a8315162e0c6c5a0841f07d60fc41ea8b3315de04245b04dbf8b52169c5a685a316b62d7425e8f090b4a2d6424680df1e3a15ec5774d9b816609042d3822f00e6049c0858a469b23096439c86d10af20f94a7d8d8fa8561b926aecdad0bd636a46cd8dbf0d4a3654ab2843b0fd21fcc94487a32ac6171ca8c82bb05ce36446c68d5d1b1e17e402a82fb0521559602180371b123574aafc2bb0b8d36fe6d685eb1b7e557aab0c14709f9366e6c295651b36364c19c9560aacb361419a8d929b6718746d9807aaac70a0c6c44da39b464dbc6c6556185e23622aafc5eb0b4e16a4a848da326de4a1c6c6555d8bd653caaadc72b0dd5556636d81d707a1555e1f383e1166150be39686d1285d555613283a525cd554e13e827b05892ed62bb85790ae22ed2a59cf370d552bc657894b315e55546a41861caa9f17ac2135511aa224b3aaa6c05d0521552e08780bc9e6b1f441e14f319e6a0cec19e8f309e6b3cd41a88f3eaa93139c0068444aa8f1a742a15545a88a0a0aaa0c09f017954fe0e68574aa7b17e402a8290aa6f17e4a0847478f4e1d1aa5ac691296954ae229806508c954a601d80351e554e6616e81d307953b6e9cc843a8e2b1c54a9a8edaa52b32743554edb8e2a3a3c19c8dc89c2b04fc32d84e89c2338fc4284e0d831a01f26d9c31d0521361e2f98043087532763f2887a8e2b37a46c387151b660cd46f84715a52a361c6f88ded1bd210041fe871507be0c8c1eb8c9c8e2b37c419b8e150e2a0ffc386822d046a140c28285711c1a170c708816119b60ffc1fe83e507d22e9a66dccdb19c215ec5d84e119bea02e420083fd075a1a4c35e8edb1c2217e4a6ecdbf266d361e6c383ff07fa037c1f952959bd254fc6c38db307fe0ff41958df104060fca774c43b1d331d6c03e4e01a5120a426fec43b2732139a6fcc7f31ad31e8c4224d65813e153423844278d4a187a05cc0b91ad2109c1408eda817335a42138281017235926efc035050536fe42b87f10865109e2138d691aca38bc6df8e111bf217dc6ef8df50912123c2f58dfd1c02125c6f192950c861d14429861c9bbf109c6df8d87007a37d26dfcd651dd236fc6adcd5b006e00c46ce4d5b9aea00f46ad4dbf9aca3ba46b48e2f091e1182213cdbf084e37d26e1c81b08dd35b63d887671c3d109e6b48d651ada3ba476d8e1108761fac3a48ee92a56109c6f64d6d9b7e35b258ac31d063e2c526dfcd651ad254a26b6cd691aca38bc76d8df91bc6358402b8d6c9ad335942008403253a0acc15b8d691b7e37b4a9f8db29b7f35a46b2840108064a7415b8dbf1b860ce47444dbf868a36fa6b6c43b0fe61d7c03d953d0222123c7004d699ad235942008403253a0adc1598df51d4a0cb47474d699aca1004201929d056e0ae46ef8e991ada0cb46b44e999bbe17cc2008d6508064a7415982b92a8a182c156805308761fcc3af807d2a6e064c1968e989bbf10046b28403253a0acc15c95450c160ab40298d611bbe54f4a6e807a9bbf10046b28403253a0acc6f4860b055a007c00982b70572377c6f882032a81377e2008d6508064a7415c82b31ac238bc6fc82b71bda378c1ff871f047e08b41fe8407091e12dc700812f02222a8c55883b7092e377ca908dfcaa8b010c01b8d60aa8719842f35541847608b40da81669b7f0cb46df553f865e37a276ac09d013e395ca908ed4aa7b378c0858d86aa7700dc21d875b00f554e617082f6aa6f1004201929d056e0acc6f69535808617cc96347978c5a1e5c98d5533806e1fcc3f5875f0e9201f41c59336aa631d7c03e550daa1a215aa94cee91c5e118a774c2b129fd3b6e76d85ed0bd637d276dcee50be638423b9c7c90ee538260b694ad1c0b4adc0cc4751863a06ec3da8884884f38bc6fc95090d4a3822139c05700f902e671783ff07fa02e47688df51d1e54a4213827306660ce41968ee91d763724752952b07e635d4281820305d600d402b8edb1b3a1d4472b40b9a9e637a4a988ded2a56358401b80b91c2a0cf419b8db31c0a37c2a85c1872a1538161ff83fd07e6076c10182eb1b0e54bc6ef40b99c5e53cc6fc8de92a6237b4a958d6100ae00dc13c842507fe0ff47028db3026e0cd46f883f303b60bac17a8de31bbe361c04e810b0e861d8405c4e059c1238bc6fc952b1ac2015c01b8e110bee10ec3f485030e8a38142898444aa630ffc1fe832f065636cc6f883f303b6080c1758d871bbe00f4a97c43b2a5b523470f552b856a53faa94cdf506763a3aa93c057031601f2a92c09d0179548e3d18282aa430ffc201951f815e0b82424c8490c3d5476a22861caa3718b42375519855e171aa1fd43f0f95545e2a08d2aaa2b1d3c3fc55138a7a3502a88c53f0a822b2a967cacf149e) (q (ReplayFast.packedGroup 6 0x16e4766cf370d5d16ce2d98f210cda01642d185a71e3214fc2a08d368b673c842d786531d9a17bc21d87ef10d21fcc3b486712a2616ca3bbc3311d3d16ce78e86d100b21c2c2d1871909161ddc7848247037e0fa40f68f190d821e2c44486e70e5216cc6a547778922122c2428dad1e123c0c04f87770175544e2d285a90a9a15f4781848908fa376c6d645af9e4217bc21d87ef10d23c4474f8655067a375c2808f191e3a544c33886df067616baa89cf2100b2168c2d3853f262b1504962c66d1a6d3b3602c870b0b46169c38c85a51e321b0474195131a5d3a0e2d185a70b4a14fca8b4e6182da094c29e872b270e16e2270c06525f9016677380591b5a13842a8cdd71d3e0ce43b244e189c201646d68b351e0614142818f1d05e63c44709854d008604a2270cf2100b236b4179957080b31384773803d00b23c747308f110a063a7c6eb81370aa1398602c8ee7007a2cd47818f1d0a9a04a621a87e9102e385474f40599dce14146eb8039166a3c0c02c8129047a08bc27f8f111e3206c40d781390a263bdc032843525fa1fa43f985dd252e1de433a8157074a076c0f18ecd07e60bac1da931b1cc1138674184e11e3917f6245846489c317f47908b351e06027c02c81290e16168c38c85a50b52058c2808ee71e223c64360803d0bde10ec3f492c509c24c546a0848b08ca024c56b8f08a62b168c2d2866d0a76350a962c5a90b4e04a42898ef726de391413a8b351e0610a402c874300aa360404b81a9050e3adc1a38e128bfb3c842fe850a9d073a0c59a8f031e42027c77385ef08761fcc3b480c103d255cc7664e83807a3b9a59ac5a90b4a2cd46d680a5814a11f26dfc2ef1c25355e3b392c4999f16942d48b57815e11f259ac5a50b521204784847d1dce026c01e84350fe61da405e8777821e3a0a2d7d3151d9915460f2877689431fbc21a449d829e142a02cc0591e310a3e290851f093e12749a340598aa2165c2d785770252355c38585990e3201647908b350d821b44075828f0e5614ec57b81bf049a0fa42fe8f110a16145c28a814f03da1e144178755109a12842ae45fd8a023a7c19e8dd6851f016479087190e161b042d1956280b33b9c2a885af0aee04a46ab85a30b4e16642d285a90cd2141427f8dd71e2204e428985170a2a3bdc9b78e4516ae1f9c3f487ef251220b41f4805916a22d8c2a486d10e4e4cf4443888110ea213435486350bfa0e1414740598aa201642428f0280b309342d7872b0b52169c9b78e4504ea04e47738041084a15442bb8d570b32333c6d6809f03ba1d0c02c875511021baa667c4910aa12d5e020877782ae1ddc3f787e681d7168c2d48b5681d303a4075874296cf21d43574b5796a214ec5aa4b358b4616945b181290e161c6478c86c12ad116be2a8848b1e12124412085a3045e16a45ab8b6d097e04b45284551999e2cd478e85a316da16945b385a916ae55bc0948d570b32140c78c8f110a2e14542d685b10b5e15442a78f0909b22dc4528863101ca4d1a667c5a31e3a1694578822f046e037c1054b43863e333a59acf1d0b461694578957707e22d0c1f783d52ade19a46df837f0e3a09041758e83254a2cd458c831b16d12cd6396857910722cd43ee86d310b61b8a5a1c5a30b4a2d142bc8b42aaef3c742d185a515e21c4c385822f046e3b3410782ed07be0f9420f83d1166155d6a1586e2aae70bc4ab8556f9e4255bcab8ce1306763a7aab7c2f11e3a168c2d28af1045e08dcab6c0df041d55ae0128e9f1c2a11f42a68f02aad314ec5b2556396da19b45b54af195e2558c5b1857f16cd558e2bd857d16d936fe78e823d0e320de46df8eb70e161c6474f832b1d9a0fc43638b229b7f3adc38585a3045e1c642d28dbf15e23b34ab18e1304f60bbc6d681e51bae4ca402786c7004a00ac9489567a5ce2c8aab1ceb7065a3a7a6dfc32b1d3d1d961798e128253168c2d385a502522d645ad87651e3a15e45b047659dce169c09487651d6e1c2c38c8f190d8e2d7c3508f210a0a13fc6eb8f1102721f9c3f4881709ce194433a41299b7e122c094430381da0c0a6dfc7651b7e08f411781b09b7f3c7411e85a7045e16940b08dbf036a558c2bd80971855558e04b8b7e9b7f36fc75b531585e2384a6dfc70b0b46169c11787190d8e34d41c792e719ed04a678495670b4e16a4ab4956b1a2604a425f8acc9b374c540ab482990521faa3b2cd9b0b46169c3b28d331d06558c7848dbf19f255b426c8accaadb169c2d28d2d0e3a090418c8c77185e4a9418a93f1052a0e9c167828919a2329469c94ed038a1b541eb87c70fa20f126dfc5a30b4e34cc385822f074a107c1f5884b1a720f546688bcd0e62042469d4129848208bc25d8128999f1cdc31882550982308e6df8410959f4e7c32647659aae1c2c1178e83199e1d941d0841f07d6212c1ea8ace981313643274acf8e6a169c2d48c2318122dfc61984bd02111d967418d570482169c1178acf197a55b453a474b8eca1d2aab6c0d70126049a65ec31f182d2b3e66787350e3a09042d385990b4a16a41d3839b2ada2b3c18e831f18c633a467a8cfb192a0c549f886310cf60a24ab78cbc959f169c567831b15652b3e38e82410b4e16642d285a9157e2b245438a97159e18c418a93f10cf60a24553956fa9da1b544364ccf8482168c2d38ccf19ee) (ReplayFast.packedGroup 6 0x122c21d8d7b1c05316602c85e90e3a1c4c120870b045e08dc17882e7083e4a941e88cc5087631643f98769091602f40878ec29bab125c2214c5980b217a421d87f30ed23162662c09f013a396a62cc0bd01820f7466283e719820c7462c4cc587ba0f8c6624dd19cee379c04f82f1087639bc3f487f3252e1da406082e71c9a0f7498d4d8181d600446c085051d0d360600880eb1b0214147824d819b0214147764d81813e01642f5850509163c2c21d8d7b821e523a6acc7ef105a4cc2656c1a901312f5e2fc85f7109337749b78dfa81d7372c01e80590bd610ec00887eb0e9221242458dd10c3a190c6de4011802203ac28748498b4e16a42fc85f71b724dbc6e647ff8ffe10ea3dcc66b09451dee2eb85cf2a911a8e3bd881f0a5916ce2d385a90bf217dc234ce3126de3b4a192c429025204fc2d940eb97ae004402c870b0e321b042348ed71dda3b8434e83250d4638c40758e311dc208f42d185a70e3216946978d410a7a2d94748837d035232b41ae8ea681d717e413a869d0bd210a42a68edd1b5a03ac32888488d473bb4770869d0bd210a42d385a926de3b4c2fb86a30a9a3b746d68e9101d6194413c88488d4708f42d185a70e3216946978d410a0e14f46d68b650bba06a404b837926911a662aa8553268d0c9602c809f0852169c2d48d7700620c9471885d1a6de118a192cee11dda1a742f482750bf2015430f885325121d0ca9b83251d2111a60088bd700b217ac01e843b0fd21fcc3f592890ebe1da43a484690ba21a7c34e86991d6a1a8c2fc87b91afa0154a9b82911afa00f402c85eb08ca12ec30e807d2a7605ac1278199021618cc6c047b99c36382c19d8e9a8d473bfc04f803d0b4e16a471e936f08c606a415a935f020602f22e8c03d0bd610ec3f587490ba24cda34ac5a70b5238f49b78ef288d3016423485f90bee373a234c0591e3600f42f5843b0fd21fd47828d7b0fd61d243f9875f0e8a109499b86a30d2a1a9475c85071b5a17743dc843d1d4209e43cc84691c92118c22e81a9056a13649af4469887a168c2d292d5088614ec29f846916c606a423147b99ab24a2402c85a70b3216a46e78ef904ea1e6431686290c5621c43dc952b25fa115c0298d830c3a01ec98382908ba317ac2e885f90bee373c01e85a70b5210ec3f788690ce21b7c6ea936f1d823a4c178833b1bf537567168e2505e20cec6ee4dcf8b4e16a4724936f1df103ae2d185a70b5211a46908d150af614f45e3816101d536b62d385a52ac135ee2d385a50bae19446b295611e292f5e00880591e3e17a45eb8d7b1dc610ec3f587491e2e1a7499b4d81a6161e026bdc03d1dc52f5e2d385a90bf217dc720936f1de92ed62d385a926de390422b80551afd200e3b4947e802301640088dd51b9e027c6e585eb007a10ec3f987690f4603040f48dc705e221146da41298a9a3852008c0590a0604a45da809d04ee200c78b8f0f1e023b8c215862d0bd600f421d87e90fe6205c74e813f0cb6139c00887990a26014c2fa92fd1de9200e02c850302522ed404e82770166200c77d8eff1dae17ac01e843b0fd21fcc40b8bd70bae3a542818efb08563bfc2d385a9027e139c00885131dde4dbc71b80551af6115c2494bd7902e10ac04e82771d2a04fc32d84e700221e6428980530bea4bf477748038c5a2f5c76e854d1aca200c3a78e151d212f5e31685eb007a10ec3f487f3252e1fd43d18d651d2e2f5c4228e0697af0bc476283b726352ed672c8e5b1cba397c2f5803d0a9a10ec3f488171c2a393a59ac6750aa31a4c99b41298a06016409482e71bee383c7038dff0bd600f421d84e58a9a1fa440b8e151bd512760f480c082530164175850301661c4c38585a3045e08dc2d2820f02523b7476b8ee31d7a15340f48bd117ae107c1f28bb4825300ec2f68123887600ec6fc40599dce0164a9a8e1280b3016409481231bae3c640c7818d1d6e386c6c041238aa23b9c0918dad007a127402c85030a0a3c4478e8f19086a1fa43f987ef102e1da441a80c10b02003c29e84e48253154477381231b5a00f424e8b351bae140c0948f10966b054c02c4551893a016459a8f1d0a0a375c0a985509c370aec9d445519dce048c6d6803d0aa236fe21a87f30ed2386a59acee7024636b401e8551086a1fcc3b4809f093a153478885031bae1dde0f280c08ecb1da40604551966a3c0a250c1e51c3d048e0918f1888d71d3c2504123aaca127402c81870b4a16a423587e9102e048c2a8850300963c44ab5816682470164091853d08d61fbc41a8577045e08dc0ed85810eca375c1068e9f067236fa3b2c49d0a063c442a684891e05048e23587e9102e1fd424e81230a063c442448f030a9a1394271800f0bae11c2235cee7086a010c3b241238b4a15dc28485a7093a198427e801f00b2375c0c68d81008a063c75b81870e8a11ac091809908ae0ad477b92d51c8911ae2d285770a12169c24e866109fa00946eb8e9f026e09e47738041084a1c74120823d0b461c642d48f090b5a3444695845d26de39141be8ca308fa3c0c235874305160c5463a444380ba180c221474d8a82345224ec49d1dcd16ce3a7874c893b1274790870b0e321b042d987771d6d16ce01b8d810086384c01e8dad00b2061c385822f05760bbc2d7c41f076512762d784df093a16caa89c2530e62))) (q (ReplayFast.packedGroup 6 0x3c3e1a583352119221618c840925e62212785cf0b06720d448de4f0ba0920cec80e4f099e120cec19c90429e13406c1a891b69e0b3c148e4835120453c1619d8339209d3c0e15f93a89df716a407a82429def09440cc4ef38af616e247ac8f311ea179a6fec53b1bf93bc6503853d14413bbe12c825116d53b9e2cd859f1a693b167a28f5d06663db2761c24f04a62b6a760c32306a93ade2c394709d3f0c7407184c3250a4c02447c739111d3a5607284c10c62129273bc26d284139be39e95549c83134407a864f84d2193a71ec1bf1c5938e655f84bd159938de12681ec9c67095c25f94d09c5b09340f74e1d87120e1c5b54dfd8e6252b26d1c73104a6516c2954d8d86a235e619e8dea8ef718643bd80ea9acf010c6fe4b358a26541a3bdc439087a18643bd845c8df7156c37d87548ef7122c73786610ef617ac0208b35087533162d385a51033198427e477b887210f430c84630ef600043a986951bed1dee30c80ea89430b8c9524483903e21ca23fc47f1bd60d2c746447f86720cd46f94001800238f2005c53d02ad000621c843d0b661864718845d0bd60004712847f08761fcc3f587790e92120c6e8833d1c9213fc720800b026e1dec6c681e50942055a3bdc0011c4a10e471885eb0c3211fc21d87eb0e92120c6e8833d1c9204dc2d9843d08ba13fc0058e410fe61de4250815703ce0ce471682ef1bb912862f5853f290d002e720843b0fe61da43f48745088a002c3bb848f1b19120e2d98503198a4cda23fc0410086026c6ee40019c6217ac21c85b31c76144c23f88190e9e1fdc3f78445000210ea23fc4391c7610f430c845d08fe3634003814f0916142223fc439087a186422e85131c6217ac23f8e370b6610cc3f487450fea11143bd800b08e215342468e4088ff10e421e8619090611fc22e44838c3210e421e84831b1a1284003448389061172250ce41199e387421c843d0c3238c422e85eb008210ec24187f31b1a1da42504cc59c921a7471e469586723a422e9c0332a4d10e630c8da31092026c73b85d31c6611a42128cc51ace10e43f9875f0c32368c424809b00661a540c68e390bba35e2737c14f0a1138e66628d6708d2109421c8b358fd61d242d98b349c67331430c84629bf312f466c48498b4e16a44244da39b4639bc2158cc51ace00d42348df90871368e30c8e771b46373c28183391ba111a62d385a908d1388601a8844998b38846628dfb0bda53cc7694cc5998a38862d385a926de115c71c8e330c863882719c5a90b4e4dbc71886191c6637442f5804108761fac3a485b30c3938ce71986191c9b053c0754e338b4e16a430c8dcf1c664dbc726814f0136368c6ee4e4d9b9e374419e8e769c6733146fd8dcf1b470cec73b4cc58ea638ca5ebc32d1bf5174e19e8dce8b6718642fa85f90bee174c6b384e1198a026c5eb85c929e616ca662c5f90bee174c6b38e33198a1d4c5eb4cc5867239da3a9c2b12751175627e850a8ba733142fb85f90ba617542fa8e771c9a38cc97e80530ea600cc0c68335067204dc6bc8e2d17ae1d64177874305c6368c04e8e1c9c9b18642d485a726de4f6a3a9c61901362f5c01a85d31c9a17243a94e778b4e16a4749936f1c4939be2d385a91c764dbc7784d79a5fa014c03e4d678b4e16a46bc936f1acd39762d385a91d524dbc7144e5b9bf60cec7494da38b4e16a46d14e55891e1192726c4390b65391e01a80551c8e01f270ac79d0505384e94487589baf012c06f816697af169c2d48bd689cb09dc17d813081d7374404d800700b2140c0758e071b1212242488dff1bee383c2f584e5086503ae00380eb091e001c0758dd100b217b411e870b0b4e08bc38c85a908ba11949b7952b0bea0df417a8dd70352384c021841f075a1a4ca434e139d7a0ccc7484dd79bae0cb419f8e8c9baf3a8c1998e8a814b16942d480a49ba3026c6da80592aba372a6c0d52b08b9046e12b811a9af71c2c38c86c69abb0e343cbc19927461032193c79717c103ae6ae8da08137001c04d82f31b41026e1798d5c800f01642d285a9000e333c0758485090211f404d8dd11af6378472f8e5905e20c9c6c08e549ba302cc02c82410b4608bc11b85a5007a37dc7718ed91cea04b4178810f0c862b5456c820f0af629926bdc5a50b5211f404d8481090a01646bd8e031e0e3b6417883271d8636063f98769093935ee2d285a908fa026c240848500b235ec19387f30ed254940878de7021e0bc40608e6f03d23a026bdc0b3045e08dc6fb8ee305e23af410781e91af6043c73a4d7b81660164120822f1cea04b43218a649ad3064ca6f4cc58bf217dc34a4c59a9064cda44ac05511291e5e6a3857b1a9903ae01d80590bda1e5c3f9843b01d51e5e01d8d6900b110a60d4816681d703ac73a4123aa3a0a0a075c03b00b217b400385a50b52176c3d087670fe2120423e843b0136552c76c401183b60302003c01101d6001c02c8505007617b409184288bb700ec4224429807617b42d98eed1dc21a74004d4470505001e00880eb0a0201642148007001200f476b8edd1bee16cc1788ebd0a0a3bb477085e90ca61a741738e590c5a1e5c2ed886907be19c2214c01101d601646c085e90a02316476b8edd1bee16cc214865305e23af41738e5904ee1e5c1db8e9098b301642f48dd118b201642f48dff013e) (q (ReplayFast.packedGroup 6 0x1c5cb2ac6250d8d51f6a1f94ab28fa2d9ab29c7090e2e05e436086610a6959461c48b66ac9f13b4285564d867a4232ab8d5710fd1592e40f88730d5d592613f827d2a9d1bbe94185368d6313b499146ad8d621bbc356564789da14c2b22c4ed257d590e2768506ac83025c166563b8cda1cc4b1d563f849a296ab1ec881267958ee2db9639907e20f443a885b0d561bd499e5637990e3234ace8c56ac6b1b440df86e52c671e340f650c782da431aa39d47329d5583e336960eac631f241b6562f82da58b63959418a56b1c9ca5183e50cda4ad2b15c57f0af2296c7968ab48e971d2c06056299c0a1aaab13c67b29f158962ce94c4ac4731441918c5ca5df054c97756218a82587e39885bcac3b1f143e7836905f60f02b0dc18306f9065e0a983e9284215fc41f883d0efe4bb40cb9619843638da977c3e925dd556ea39955aac2f1cc433694c18afe50841f494c0a82f505ca55561580e60b1ab09c2530b7a20f49768153270e4e1410d810b03d553161fc94c4a6c74d8c2dd561182d62fee0b68bfaab5f094c1278a78a1231224259476b837a1daa7f7cf0b0c863c167828fef21224382785cf0b21aa3fc419e9088986314f46184f319e6256baaf7c1bd02da57bab07c6e30dea1aaab06c85b2ab5582e9a88d24ac13054c9c2560780ca12ca848c33d06a242423fdc7fb209558160b5872f295652bc32194cd8f0621e45b3486d87f219f443694ccac07024c58556018b0e16faaffc2270ae157f61c98387196957ee965819ca01f15fc1f3900eabf3135c9f755f782d65062afac23106f957ce0b59042a7671ce49d98838abe31cc4a1f55ef82a61daaaf6c6790a5950fe129943eabd71cd42de4ff58e6a16da7f7cf051fe93c267848fee8ed7091c3b58198abd308c42b954b9852a0eb2a1fd4b90a8250faaf3d2990309579633d838b0d5d578e39a954b0b79578682795df888e18f2aeec1bd022b04540cc52b5a56a1f72aedc4bd295557661f1900ea517412c9458130a56f1504398819d256e1aaaaa6c18306f53806700879aa38753cc91c504b8c06553270ad04b0672470a3ddc7bb1c29575e12595d587ce21daae9c597279d574613584db0259355e01d8d572a493d7e01d8d57017d3cee0df89bd18d53cc61408f311e760ce47af55cf8cda1ca43c588890dd5085e368884e833f1dfc0b581948337067c10b819aab9b086c0f652ef8afe508497781f0ab9719b40a99036ab931cac08455c7a6de4be418755c59a962dbc69cc53d1a71504e9829412ab870e1454a55c1812621faadfc733218d56f6ade8391070a28faadeca9f0706293aaddd5bb07220e1459555bb996a0e0c5b755b994f629ccadbc4bd14f156d65a383911a1155a603582aaa82755a409650c784a2504a7f7d0c71fde0cf4843475b89de00b2037c06f055101fe3ad807eab0f01acac355b389ae1192ad8c7bf0f8d56be7988f48a9eb1ccc12894f4ab5b0944ad5c40d193a1abaad4c16d02d63292a59c66d296616f203ac0751aa1569eace8ba0ab4b1f043c455a3953a567612985410cf605ac398959cab43162cacfc4eb0a0d56762de883f2b371dfc3e488752086066419e86aaab330c8c82155978e4e19b43555595821e3e5aac9c67b02d64d1aac8c06300c20df2ac7cf9302163d0aac6c73104a615042de558b8ebe09caac4d28b05211fee3d487fb25a9561e1b882aaab0b0964a2055838da6527aa7ad4b929ea1032ac0c7e90e8a1112abfc1112a753a6601b92a300aa3a62abec4d3256555ee2cb850eaaf3054c9c3d3870b7955de05f948d086555ce0cc821b03d555c694b8130aadf4a640b3556b821654eaab4c0f50c79403e80792e11071510639c94411071559613492e6aac700f4ab0c5f9290d55560a484fc9d9b3b342de40c3818616f25b3c67b0d5d030e41f867b16cd02fe0618003017d554679b85bcaa9f03cc187554b908221843225549806e0154a9e8e1300f554a612e8208aa4f05b4a0c529b8bf21874429885725121fc494d843aaa3b00f4aa8843aaa2f17e430e4db380aa1fa43f987eb25121d7c3a48db2896b089c1e74325a5f212d213cc2790649521e2f594869c1314fc70440b7a9e202daa36c59f28d94e161299384820f094c083493381f624caa1ec31d28794a462f19290a50b1a24942488584aa2212a58c579296130e625f8c388ea318cc3a8534189824d02a64c24d29914f0e39b93c2a7f709549fd410987be042244bd4ff112d53be30285e69de709347794e9f84ae3a7a71ec57b1c79368e29d8da2a9ab17ac9bd54838bf2553aa40c03d087538fe1fd8e3ea8ff0c7ca4040db8b2e036aa00c25728013c660bf8f18a8e3010ca94545b8d1253baa1dc3e129a950e6125943aa8430934a1c53d18b1e4f4243ec26910f904c613b813090731ce441c4eb7899e3ada722c14f013500060008e44a7b7089c119812ca6174c2c9ed89c507b224da9edc3db07ce2452985c9a713c20f8448c52f38bd610da951c5ef08754a162f285e3250600b42278536a39311dc07c84b2a09f1a4495150498c0a181c391484b84be212a796c58d1e59410e33d836c9ebb16ec40584a49e5b13ac790c1cd0ae13c761188229041501a603482429e330a6c1bd4f159e2a3c5e78b810d02223eba78bcf2d021e3d5a78ad17f1e233ddc0858fda9e1f3c3c81083331fe5) (ReplayFast.packedGroup 6 0x14ac2a786590eb2208c18c89d92cdd208e4bd966e8eb3130caf1465998c60c7418c8cf88a9f1cc412988910cf20444b4386ae8a57094c302863d05da1864388862f0e2e31dc1fd819924b6111c29b904f04620f4c2958ab9153a2994555867b07b256aa295d5e30976117a0ccc73104a6166c448867902da14ac357887910e6210c4118783109a16e429681990a9e196402b814f02721d64b804c77950a29548078a9098cf320c18f8c6698c7318c18f8c76a6875ca456c525b95660c6c5664c839a060c646414c89ae4e496c68483191911496e92d9342ae4f5c9c56f40c38e62030c12b85bd107e21d45b3973196560c7458840c38e6228e451f824d01855cb65b78b1d063a293a58ad72d162a290c18d8a3cadfb2ae4b4f8a6498cf0c746334c958e625cc412b85bd107e21d43578b670cf25bf418f8c94ae631cc4b978879108616f4b1fc2592c7d5cbe3578b670cf22a5ab96cb47149a0c6458d572b96322da418e8a4a8bab162c2ea572995160c6c55b5727a4b62aeab37c7172cde59b2b92c53d18f154462a0853f18e944a60c395109f43051c2834f9d82ce143a7a6c44b00e13d2e7ce810b1e9a0bec7a54f9d9f3a0bec7d04f17a2520bec87f4f119e2e3c42848c06721215c8e56f972194ca2b84b148a9cae3f352c6a8857f17bd5c7656d8ae30afe299a63ecad31a7e0c7463e571b818e5a32b8cd6a707122392b8bc3232ce15c564ef838713415c4e04a9708ae235a1469354738afe51cab87c2cf05ed5c360a986d30f795876369961d10e55c0e5ec8d4d2c5232bab78c2dd0161135613580f509aa04b2b75c73708195ba615d82b106f54e0e1bc82b506f931a6b818d0318d25bc46608d0b19f2166c2de83fb0da619e49c156db8e2e0de4b6882c4adb3178431e55c58e661032665c3d9199546f68de833321a9468685391a10676487269cc16b06d12d76ae28cfb16ba2da267dc5410a7e34ca599c53b16c22ccc0848aee96832d0467d96d92dd22d7629d8b5c99f72d04b6d8d392dd52d0667d96d92dd214ec5a0831b162d5b662a0853f2db133eeb6d96eb0a7a33eab85c60d08a55c2626c96e2adeb5b7cb7a570781ea12cab82c3b711195c0e39887331a05592e6a58b6f17be5a4c6a8452b8cf2592c29548958be62252ad5c7332b555bbe1e782e0ab6b5bbcada570180f600d40198ff2addf0e3cb7755fd96560e245a34db7abfa36daad6c7332b595bfe03596d0adfb19e433d8ca4adf30964b7c56fb9a0653d465756f9849a094c5764e159c2a436ab7bd243067646c2b7acd0b07d22ee2b79c25d01a6049ab78cd0304a62d1ab77c38d2dd75bac5b756ed9a162ee41f08cc0add72d2418d8b1cadd32da45a2831b16311bbeb2d86eea4c7498c4ef839111d92ec61eb83e307ca2ec2b73cb45048e2edab72c16d0f2d33ee63c831b19f55b66b6c8c74a65f4cbc3068462adc7035c09541f187c65a7ca3081f0adc3092c1f1969f28c207aaa31c24b07c6518cb4f56ad8e221c5c2f196acadbf540c18d83e307ca2e62a81c3e32a055b4638f87110e3a1c24b6856dd87a60fcab6dcd4b1a0a0c6c64256d99a660c6c67b56d78026005408056d5864628b21dfc3bf0b795b4e55e94f915455b4630982acad9f15e463256cd8a762c5ab65c5090a1e5b263308674ad8f10c428356c582d6329a3adc4310eb55b0e11983d28f2b09fc4e88795134d5a36114968cad8349eca75562982a6091c393866d2c51313e62b8c4f0f1b1b442be81bf0f1958e633687312c715aee52c8a570da619ecb5d56b583ae5ad2939c57b037e49cab5fc58b29b15af60b5867b04a619b4ace8111256d5aeeacd884ead7349ec96d56b78eb614d2702c2471c095ad62c592e2ad671c2496c56b190ba1912b57c38b07263262b56c66709ea00b2b55c58b0ae1599e2c696668eb313a440b8758ad5314ecb308b5c9e6f0e2c79b559b82d619ecacd56a791da0e2c4c556a58aee1432b51c27f04fa4e9ab50c4bb08c95a7e12583e308195a7613e827b05855a6e12b84bf0b7957661c795d88f7b05ac76083232c3a1ef2b4cc5dd0c791e360f6878d267958a60b5867b2c515a5e33a9264ad2b0de41bb817f05515a4e39581530afe5732b48c16d022938160a98e04ad1f03542cb812b025a4f6c0e1820b008e03c2b46c23902595a2e38887172d075a0c1be547d8e2213aca5a856d0c1a11d431e52958726528c33692949e6f094cb108f3728f95a261ee8104ad0f3cdcb10547d8a821cc4a3e56858e4e5a12a76c2ad05850efe191883f10761f243e794ed05f60efab42c24d2ced5a0e11883d2ad03097407a80d509a204b2497c153064606644979042acff13c423a856ca99b1504129816b0e5e56740a98643299a0662b3ec1bf2c6631aa025c04b02cd59ee2cb8210acf309f41bb55e183065782b3bc3e92ced573612385b9107e20f43bf92ed2b9a0662b3bc57f0cda58e6b1c85b8abc34d64af05675a9f21b4c1f088810dc959ce3028626ace350ec1f081bd02dd59be2239646acdb18dc2f3566b8fbe1f041aa566984da532ab33c4f11e414bae26e809525d51e5e1288796accb1c24afc5663852e01c2abcc16b04a60e0cabc479782a60f8c3cb566189da14d2b2fc3a72cad59762f38179086210b429c565b886210b429856598ce6179a664c39519920a5443156578e12))))) (q (q (q (ReplayFast.packedGroup 6 0x42523cbc2590b7906660cc88910f2e0bccb2048918e121e5ca04889103321c5c1bf8a85192a521629d94850cb1325606f96b70e12502412b8c95282d2a163cb8199150a5ade25d809708c92a1606f8a8495232a4455e4a8591225c4c384879728121c5c542853b150e52169b381510c792a1638494092c7e0e6c540837f0e6216f44238a850fca5bf2542c67b0e12502441f884710ea1f94acb948515791e5e3848797150a314a58dc73114ca59dc5704a858e121e5c42588910b561c5c1bf8395150a095cb668b1b098612fc57a88ff16a6033c06e96b72d762d72b5bc7312dc12c6e3848797150a0dfc1ca96cd04ae212c44885ab0c5e1c5cb6d853b2d6e2c6c57a88ff16ba038c06780dd0dde2dc421e84470afe5a1c5a956b78e2e0c7447088df2d6e2c5ab6dc70904ae212c39896db15ea5b86b3b8b70adb71c2442596d1863a2b9cb0b8b1ead9b1c2442588912d9a4f2608884c3097e3bcc5d096bd17c13bce2a082570e62054c0cd877f107e3bcc2dc857704ae1cc42a0967702a6166cb888cb71a8e05ac9e4968919c95b362a082570e625674b1b831d174259dc65b5637ab3a150412b87310b562e2cb3b9636ad77111c377564b849a592a542c7972e262244542889f114216ac38b96bb159a5ade06780dd0dde4a0c22796b6ad771c244258a39049a0dfcb25c731288359dc5284a85872a0dfc384884b0a82319c1fd8a852e421c24425862f097a50fe12985410e62166ca0d8a5d14ae29a433d959b2d7620fc42785b90da215dc9e48a60a837094c2a087312cee53345504a8584a615041ca837f0e12212c398959d14ae59dc550479791225c4c58a8a8501be1e5a660c3df19811e5e1c882530a821cc40598797282d2a1606f9713162a094c44885410e6202cc55d8a84a59f0b3416280632da11e5e18f83190f2e2e52625cc4b063e4b3aa0bc731171e59dc6364c95adbe5102542ca85192a296cb3b8abc9e331cc4a0b943e91235c4c384889128123222448d7132e5a037cb668891033202cc38487172b860dfc1c1841b25ce506c17782291e325b6aae1c4052e261c5c9774c7996ba0c7463c52ef84a616acae18d5117be0fa497780752c962b1411492df16b9224606f97132d9a094c2d580b30e125b8420d83eb11215b86b8980b306fe299c46788d104a616ac57183e925de5a4c56296d3acde2b32b66d7131911042618e84c315ce2c4c0848b1eab870c742618b9725de3232a0dd5bb0a570c7462a41998a5606643848c5385ea106a448cadf15b6299c5568ae32e3a1cd41af41998a565c4c0cc889119120e3c1c88b150e2e0e149ff8c4a91235c4c2958c53112142461f491da98a7025c92f86050e2e0bcc161863d04fa59b48488c530559424622584cd21213b3639886790a763b3254ac53b28361962448d7130a5632240cc9665162a497c3028619104615042a786590c7a4b0c2a0854f0cb22a5406f8890952b320cb3748918a822a520ccd71324be14ac0cc8bb90c0a1c5cb3c8c530bcd0666b898c890a56181430c870903324e2404b925f0e2e208c17982c30c7a09f4b36815101be318c29d871718a62242a42d69f23cf0c6c52a41998a561c5c0cc96792e26497c62994ee83335c4c2958c89162a0664758d66510450666302861905da0bcc0cc863c98a759e406780dd25212aee6298abb0722290a629c38d071e293a625cc4b19312ee65dc95c315752ee61c79484952b0c7c18c825518a6322c54a8b94971f2ee418e8b8e98db342c18e8c6c952b0f9c33d83892b550666b6985410c5e1c5c7588199150e449c96f84472dfe479c87c82fb0ff52a0654a8a81153938d6b668e352da70e4c1c58a94ad9b2aec5278387153d312e18e8c4aad0f1cac7ae55ef869640eaaf1c3e507c629a2ad6d5ad0a9e1962ad6c7310b362a1c33c86af2b5a5b4c43940c3ae56030c2618af52d0a2dc2ad4cf6d063a5c0a7b6cf6d1725381618e8c85172e381462a55738e661cbc55c534391960c6c45b52cf8632314a540c31b1501496e12381532ae53db66289629190d3c5e642831d1a953b9e56e8a4b153658a45314e058e6a55e264aca910636403c532452b81be14aa641c9d9063a25aa548ca9106362b8263ace77091a06da546c66d2e1914aeb32852a950b2a145468a550e6e1e5e0a9879704365b823b5c31b0e5e296c70286ae8a570af415b82c106fe181430c80b32e261c44384862f0e2e0bd4176863d0a560e541d0841f048a089c11483d125be1dac5ae8acd063a31d4b9596cd2e5931d6a88972518e92b3689492cf2e5614ec523476b8ed62b34b95972d01861d640888af516720f747b64acd9906325463a831d1a6656a45ec8cdd0b3e2b3263acc75172631742cf816d159932562cd87590a9e56a45e68acd19a1320e7738c83063a1d646424c83ab522f7c6718acd82a65a223b5c76b148228f451c83dd1e2d1dae3b58acd14c62aa456583dd2bdd2b366338acd07f60662566ca97159a533452f4c67951a2954a668a808ed72a7c5338aad02d6054c1ee876a8a57181431e97130e2e3224411852b0a76150458a815118c71964543d25b150d14ae302863d05ea0af4160837f0c321c5c2958b150736054464a88910222130cb7a8f6c912331dc398972f10f61f94b7e831b14b65a1455e482398ce4d0a295d25f0c0a18f430c862f04a6) (q (ReplayFast.packedGroup 6 0x2b9c5898b1f2e560c8c369943b1cee1f3c2bb963c8a57093c2958759174232dc0a9854f0f1a32bc3028caa8eb3093c18e8b8b18ae054c627854f0c0a31422a7c3910a825a4a295c62f07f20e2c33d854f0a562f845d6872706461b4caf987c70f921f44427821f078514ae1c5824f02a614ac67296bd0f1a33743028cd68a57054c0b5838b0a55153e33d838b0c5e1cbc18e854f17322e34b5e8b930c0a58945c8454f863a0e2c127854f299a054c336878d0eb239dc2bb95cf03da06f42c28c5a8eb30e2c62e96231d8256c4af9454f82d60e2c63081530a570c8c0de96892be61be479a87c680eb5cb403a852b196901d612784050a9e0c745ef807519c635440a9826d06465c7cb38454f82d60e0c62f8b97191a0c8c0a9943b2d121f4c37f9630860f18bcade83070a9e293451f8a391482294439783f90cf60c8c36986ada8761f4c3e887c910de088c821454f860e56f42a78a9d14ae2a84123941b02a62a6c3c68a990c0b161473b454f860e56f4384854f0a8257e456e8aa914c62a34545454f82d60c1c33d95bd0a9e29545348a592b2e0c8cb0e454fac52091c0b5892f155d0c1eb968a9f14ce2ab4571824702a60c8cb3885771cee5c720cbc54f2e262c546448a8101860f5438481970a8232520cbc24f060e065c636454fae262c545408c890716153c75843bfad8250c2061d66501850c1e393867b07164a54b148b8e832f19ec1c595ab0c3205ac1c595bf29ea01cc144970081871c24061837f08362c8a061c197060e5c4c38480c31046107c1148ade8187065c18380c303325c4c38483bf162a106c15d8acd021e04442618f2915ea0fa45b843bf860e065c06183bf27921c2420f82270a821cc438882e707a25674b1b831d2b4e32441ee9612877f065c183971315025674b5e84c31915065e061827b2e261c24644972d1d86106c20f837f032d0c1eb8987092b7a0c1c1df8823083e08a43c143bf860e5c4cade87090e2e153c20f8229077e18145268a39097a592c7ad8a448c0b56f431785412e4612f43ac43bf8e125c4c06195bd060e153c20f8229044e091439887110c0a28fc51c8a3d05ce0f4452086ad037a0f741df4605ab465674977454f8e622c54b7c8a8118ce150433d816b2b3a566c3ef96fd0c861daa183c0c32e2656f413d870919125cb4761841f032f08a40cb40c383325c4c38482f704fe030c967837f0a9e107c1228229032e18141838adfae561c5c56f831d2b5251f45ae4adf8e2e3db4a3e9510860f18140cc82f704fe030c967837f0a9e1c2420f82450452065c38b8731060e130c25f93c912022bd45a98b712cda5aa4b3b43078e12107c122819905ee0b3c1838acdada22bd4b0b8b70860f1cc4967837f0c5e1504b10883b25e258dc18e80e32b4e0c1c0a982892c2a4e12302c19905ee09fc06192cf06fe153c384841f048a08a40cb97130c0a1e0e3568ee68c0b066417b827f01864b3c1bf854f0e12107c1228229032e5c4c31786050d5a2c6c25e87592c9628e23accc6707f650fa302c19905ee09fc06192cf06fe153c384841f048a08a40cb97130e624b3c1bf86ad16361814a208a388c0b3c649774197ae261c5cb9687591e2e570c0cb853d0f06181463c4197821e042c0cb47839e2e14f496f8c78832f3c5c7028bdf032e35423acd72d15be2b6c54f8a670e6a1ab4abc8c4b15891ab638b8acd1eb618169ac863c8a9f030c1d692ce81870664b898c770e1218643028783083e08a4122841b06fe18f424a86ad295e33ec3ac811109862d74061854f1de62f3267dd72b2b5233ec18e95108eb318bc3ac54af8e2e4b7a3accecd0eb215045ae831d162d1d6676680c30eb2567465246ad8e120bdc30c86050f06107c1148227048a106c1bf863d0e221c5c7ad8ee70e6252bc5b386ad0cda2a82a57c731099a21e442185b90aee0f3ca8f8492a5df506c52b4c778e125c4c0cc82f704fe1864302878308360b041bf840518ee18f27add2df159931deb968717099a312c78b92ef0216043c7a18f6b06663d6a625d72d15be2b6c4688a6715c65c7439a815307d25b4cae647839912208c58a96f90e621504540838b0cf605ac5b3887910f6210c3c187e52c4252bc0888c770ed65bf2540cc4b15012ef61ee83df17795c061d682ca98df03940718c6eadff0fa43c656e187d233820f8c15303e15ade29f94acac830b341b882c6993b0f6c1f38a58950b19b43938255071e53ec64e94ac83332a14b898709281206649c48822950b037c542547da6b24b7c31e4c7d84a2091c52d4a85ae260664b208a8518ea5caa542d6412d6e59945424c53899e06da542c0dd019e093cb898199150a1c5c6298c7d063a287450f8bd91a9a33ec0a983e925061e349b88d3e98fb25dca8889791726321c941815307d24dc43c68c7c98a70664b898a850722093c6298bd91a9a054c1f487270cda58a4704878d195e34cc69f858b28f9314e384831d1eda0e5462956db8b0e51f2645cc6d0632322ab5bd71303322a14b3296b6ad9b091cb5dc1532e2d5ade38b972b15b2231c4648a6315ba1cbc123815307d21e341c8866d1c1231f456580cf01ba13ac9418534ac831c24b898199192b57e44114a8599125cb45428c751e2d2a165338ae315b6091c0a9842126120e541f58a9f155a0c8c73b85772ce12246813918f0672) (ReplayFast.packedGroup 6 0xc6c5bd4e1da52a0f6c5bc4cf383ca07a48034cbb885a38725d9cbb319760f84679529596f630841f08c04a3cf0f6c5f051318616183a685c7350e56342a870cbf30636307a63ec24f18f9415e3449660a0870e2caf94fc18d12591a7b6c63528193d8e01b92a29eb71cec9664f358dae599a358c6890d613c66348954c80df18540374f1782fa516a34cc59d0d310a3e2d0828e9de71674a3747b98b421ee2773c53b29b528a66408a289d872b9c9964eb195ce4cba70ec60d0bcd38165c586a10d4a46326fccdf91de2240a6fccdf911f614fc4ff4df98a8214ec47a4da38346090a67fcc3f185a14fc5844cfba19e3f6c8988c5724a533de223904e99df06749d184088c1f018c3074ce390221d8a605c1bf037a302a66bc0f3024d330629e8cf8994705ac0b68ca29897312c6824cb78e6a4e843254c6198c2306a65acb0b16020c6c57d4cab97ee2f9418d8bfe986330c4586853b160930c62a08c30993b14f46174c958e6a552c2dd4c8d84b24eba253c60d094e18f2645d3c11723219c5c84c838146546a63fc2fb2a9131e62f790e098ef23fc501853d143931b646d894f0a7a255a634c05500ae415a307c60f0551319e96885f10be645ca632cc0f07b22e12630cc3d06362fba03fc437006e01fa56acad52df25b9a3c9c8610f252e5612c825111f51dae70e876b07262ca2356cb950d59317e0df857b1c6d316e7d7918920f2446c62bc5ed1aad313e39b8410989733dc29f8b44973345b45cbd53520f12e56b8c83932d4d2e4639b864a971f4e7c3244b8ba2a2462434f918a96a71cd49d24b1f84b21ce42de92e127712c6e39b864696271cdc32388672781149e33c852695cf10b42314adf885a117a56ad6f904a2092c5794acd85b2072c1f783d0957b1b4c0de8ab5ac661b9a557c0d72ba128f60a38666925f508495c94308ed7387465846adae2a2412084c10907b60f9c5d7410997c60f6467340758e1201d49c481088cb3099cabe410980ea1c5c3568108832f1834aef4109ae261c2403a9409150232240848823070a497c38b8097290a066438b892f0ed6320c6a24109ae261c2403a9409032e0424548419780ea1c5c35697130e1201d4a048c8910461c5c5408197070a28f4557863d0c1a1964497c257033224bca0b46598a76488c32c4aaf80ea5c4c3849409104628f45408c89032e1c5c1c2819904ae24bca0b853b02a219620cbd7130e1201d4a048717147a065c5484a9f8906565a54ec7c11d812a66358965c952b1cc4a594a8d8e6214ecaa88dfc951308c411c80b124fd2a1e0cc96df07d22e3a542c3f70cf60e1419188710f9a1f5c541d04304360f0a3b5c66d0e221c5c18c831f071e364463f8a950ed528f638881cb07de0f3a497c66d06320c7c1c78d91172a5a1454a8c7e8333322c18f8c6c82135c4c3848075281204244118c8903321c5c0cb83df0da624bc51e8881267a15dc2bc8ab5039a4f3a51ec7092812042451e87310b3618bc38b94f90cf64ffc5404a3d8da60f7c398859b0e125024388862f06fe0e6c540867b18e253e454388812c564cf2497c70928120424398859b0c5e1c5c1c7825929f61f6ca7c867b15021ab61cd93fe832f322433688230e6258fc0cb857f07d2556c64488230d5a2ae4336853b150e05e40a89371156237e455a46ad8afe19b41c78d912bb214ec543817926e21ab456a4197832e2992427c7d5021e1e2c716410982122aaa3e8c539139d1e0e7e0810b1ec51d6613f827b05ed1b861f48abc8a570c8c43787d128750c1e039942685270174149407580ea5accb89870900ea212c58a8307049e322441185410a56322cada86e10eb258e42bc8c8b0e2218bc3b58cff1e5a4f4463484bf19dd1dae18c8a8518fe3cb432c475987ca3302370d7130e1201d44258b15060e208c64481990a56322cada96bd150219b4398824f07de1b84108814f1c12578432c46e1ae261c2403a884b162a0c1c4118c890a56322cada866d0a821cc412785770b7220fc41e887510b6565c37a86e08a571504398824f0e12212c388831f063a130c6369621107e20f443a885b072219b4acb94ad0dea19643708f2d2d9d0c1e0cc80752e261c244258c8915760c1c384884b15222c54388862f04a615043ac852b07aa0fbcb1c85770af21ab47968f2118c656b426f86431b451ab63568ab48eb31504336957315724a546c8867915aa3cb4543452b8e221c244258b150a82094c548866d2ae614ac08483df0da647b42bb85790422053c7048a871e5a58ac356c31b151114ae38881cb079d0c1e96c882280eb1c2438b8075060e0e54973822906f10c1eb898b15060e093c644807507221ab464596f50e4e19b42958b8f02a61e347048cff292e1962295c7270722093c18c8b9502a614ac3c68659292e31fa356cb1519120e44127831f0e5e0c746368b8f0cda0fa40a98e090f1a1964a4b8c648a5714fcb724307ae262c5463e8c892ae601d45488abb0cda0c1c53296f502a61e347048ad5292e2a1a183c66d18fa55cc38b819702a60fa43c68e09150e060c183937115690c1e0cb83e90a9e208c63e81530f1a0c6cb6d8a88832f479c52d410995062a8a061cc9d14b60f845514075ae2618bc06183d5032e0fac18380750a565cc41fc867b070a042457a8b3916e20c8c36987270d590426397831d0212))) (q (ReplayFast.packedGroup 6 0x222c08787e5081d2f260e681fd01b628a2507c6690416084478e825b04be0f545a88ced1a461b8c44587e5081a0dfc1c38379193d26f636d8f2c88f7204c2398572865326f43724223844611ec25d858b065127eeaba95c490f70f9c18346ff8b2255ca2afc2690831088e23d859d0b3e166c25d82230abe34aa111c6ff0b3e16744fd89fd044612ec2a38d0f0bcd1bfe23d84bb0abd1aa62c893d4844711ec6cf873f0e76345400187070cd21be42ce82190de6167c25d8a0f1a6233d469782232ae615dc354830706fe0e249ff8ca08d5316742cf83d507ce0f6c5e4926f19990c1e372942b2b89088e2cf859d1a5e33d469880030cd21bfc3798b591a26088c30c86a910f61f94a5142238b3e16746988219044612eca0f8bc9294611940a983070fbd283e23d80030cc21c2438384bb141d367e68a80030cc211ec38487070b3a167c2cd84bb1a56283e2238a0e9a2b000c330847b0e121c1425d84750962369c9504a0f9b3e12da23dca0f1cc6000c25d847a941f398c2238e631f82385c7318d150b3a166c5078a11097659b425b82392aa2179a68ace63097611d42238d149cc7398c70b859b0b3e27fc500859d1a5639eca7a85e69cf716742cd859f1a5611d42ce859b0b3e34ac25d84491a29398e70b859f0b3616742c58d2a9c2f164470b447b89fe11ea70bc4bb0b7d344e2ce859f19ea0e4c5ac4abf8cbe1984790470183ae1b6c1e74569874a099420e41f1871a07c223dc4471cc511ce21785e6800712ec239847b2c02000c23d847309761c1c2c29371045217022afc7090e0e5212001c4bb08f606dc23980030e02168410c859f0abe33a42c2941d0b82345c5df826b1a260f9c70b8abe8abf11ec75b847288f711ec73d847288f739fc23985990b3e166c25d84311dd6117c27589ff09e613c4b3684b1096e11ec2b4855f045608fca3c850e9dd710c473f84730b3e166c223844913fe13c42f34151888e054438b84b09dbf07440164e7f8b42166c2cf8d112b4211ca73dc58b0a0d39ce7e094a90d1a179a6d3c233095a15d2239c5a10b3a167c2cd84bb08e6369c6958d192b52398e299853104721c5c25b4e4b8e7657e26d3c4731a5b16442834b13a85a1032239c59d0b3e369c69884bb08e606dc2cf859d1b4e33d40018701043234b4a0f8bc907ce392c2bb85c1162609ac18f8ac89c97167c6d3859d08e612ec69681b719ea16442e0826b15920c7c73f4da788e6369c22385a10b3a347c2d084bb000611cc6d384470b3a151c1358ac1283e2f040db8ceb0e0208641f38d1b1c2f0c7c5894da78a8e08a429b87072bf1343e2d0859d0b3e08a411593591a1e112431b84b688e7166c2ce8a0f0b4234642cf8d2b086212ecad4966f096e08e4aa8847325bd367e11c85389a2b12c42598711294920ae06a8492902b075ca0548138dae179a344c0f5096d132e07a933a898b181c239c6890bcd000e40a84cb091211cc76f80031df911ce2d0859b2a8e20ac40984c50c8611ca265c8150bd2132c76f8da71cc6043c73d44cb902a17a477595471b3e132c41547ff8b42167c2cd8d151a221cec2df447385e60bd4736834d1bc9000e2f485a10b361ffc17982ed000610ec3f487eb0fea204423984c50c86392a001c5a10b3a166c001804308da37944008643102213123ffc5e90ffe3bac6d347ff807a1ffc70b44cb902639cc2d0859b0c86043c26544738b421674051862d08e556a62d0859d0b3e166c69584471a31551e2cf859b2a8d3bae2cf859b0d3a10cc41485429c2f16842ce8e169d0b019422e4e638b42166c26387ed0865209e40b88269c2f027c2364815902a3baa6d7c1470059205640a95351c2d205640a82f31b5d2056742810f007a16842cd84c7102a1da417395251cc50b4e1db82fb05a554ce2fc80550fd254cc9449410a8d357aca34852cab4f15fc1f39400a6a71cec9a955a38e6a16ea9d9c259276555f620086870e450dbe33b871706de0a2418a557384ce170292ed25d05595536aa68351067640627ddcf9906763eeaaa8c68d0a6d55367f6833d210905be0de816f2861552633286630e451eee34487230cca14e2190c7bb064149ee39386d3286249ec37247ed90261fb2a8dc65f0cba1c8aa7ac6d72cfd52260ae816526d94e6e1c08323107252241e04eb581da4e6a759ceb51d66090aa6dc683299b1a042f354b38c62130432553bd84aa4ef23b8c25501ca1cdc31884c10ee11abe33c853f0d5d52be1cf93e4a95b1a1436054978d0a521622392df047212da9ded3bd0231313e18f8c4ea8fb05b429f95eca8df1cf4ab2545b8e6a510237ec72f0986510441f884110ea218435386fd0c99510612b84c30b7950fe7bd833d1f11509e3428536a7f313ec2ba4bf1a7f22fc453d83191839506e3088722a82f462c19b9140a81b4c7c10553f9a7f20c7c18d8a6aa7f32fa418e8a70a7a31cec2e153c982be0564201936d04860724a1453c1a9e200b49b6806306294ebe60f8a7d063e310a9d2c27d062d4e8e12a8c8a8107020cb3148198a1e206428453a184aa103a3cfc79f1c3d16562ca82610c014e7e26093f8a70b0fc497f532f87ca1cb46c794a2a65b060c827806f06f94bbe0bb83b28ef71dec02c52d184ce4b3e39d92b2a59b4b3439b831f14fe29bc06194eaa59b308494a8c050e5253aa95ccb75170a) (q (ReplayFast.packedGroup 6 0x50840de884f2875086e41f883b0f921f3c1e183c104360b3c1b482890621347668e8a4f16de0c7c9fe8b489a3b4bac5864d179a2e59945b54d1b863e13046454aaf81e62aba68bcb6f0c762d54388862f0e6a12f468b8b731a3a346c2bb857f27022bdc0e693d929c6119c52780e509462024a284d1d96e6345c5b7863b16aa12f42d5870907aa34745a483eb10962cecae48af69a37345c5b7863b16aa12f4384862f196e093412c8af726ea2d2268bcb7316de18ec5aa84bd1a362bdc68b8a4f063e2d24a488d309a2f345c5864d31ab922cea68bcb6f0c762d5425e8d1b15ee34c4aa79421108e1f9441e885b049a1cd414a8d751676524468b8b489aeb15fc6adc3e129d534c616782d9125e2cea68dcb6f0c762d5425e87350b561c44384884b159a2d2459d8eef1a360f6c36985bb161a4ecc41d883d108e0dfc3e7885b0fca4c9468b833113820b3c1e04d1b96de0c7c52780f3161a2dac3888d1b2a9e0a5c5b98d1f8aee2414481857f27022bdc3e181cd01be09746924d1d96d618ec5aa8b6f097a18bc7778c8a9a370b3c5b5863b16aa2dbc25e871d08062414481831f149e0b6416d8b3b16e64e044978af7039a037cb79825d2c151bd65b58289052a2cb419183d71dde1ce493a939b081a1bd43ef87c906d5345e2028b2329f534560c1869125860df414a83b29a270744279856e9a23444489a83b7228d343e6db8b6e80f7015c301807b1c26504267ac5f3290133ce0238dae99db0fe40b5878e99d74b3444587e52dd630845388c052916306a666c22d047606ba650c0e5273d15762dd94650ab9327e25f942098f30cf483f4c4f80c60c4a5c7c4c3171e4c02624c3df0df12f066228c2117120c6c1ec8bf505b2304a5dac3990d0e1b1a5c6c31d0c661cd4a2d84c3159d2d3eaf382428177523405d4ac188fa124a55fc2812a9a46d419c903e953b17ac63c4a838bd617bc92b4803900602fa4fdc5df0c4d26f62f0862690f709fc9d247afa57e49f23d3d04f00de3c623ccc38f07ca19b41aa47678d0e0de23a3c68727c91726a2a820885a7025c0d942918e8e0a4211ac03903c60302008c0111ce2172417382f31cae1e647478d9d07aa02e41ff822d046a100420183b705a631243d7835d0f4e3a943b385c71b9208240f18b8c8ecf02e415d82bd1aea54f477245cf804a00540b345c99bea00441998e8e802339c405c8ebb05d6395c3cc80111aea015417a82f11b3a356c2e78df4802339c475d801105d602e417a82f11b3a37d476a803b0b91004675d8ee505ea0bc46ce8df50076176c3d087671b3a3b541ff83fd00220fca2e4c5c900ba116476845c99cae02e42e4879981720bec72b465599e63df40f38fa685cb27ec70789bd1c8a026c02c82e50976090411782371d02190c179812d05e236ac1058ec9021e078c5324425807a10d2172cf071dc626f402c85eb13f6383c04d804108761fa42408f010caa36ac1728e5f01461092172c9fb05ca383a32acee3137a01642f589fb1c1e026c020843b0fd21204780809f084a0b9c72f44259dc627ec70789bd0136010443d80590b6617ac21282770c5a1d0c3cc8bb50caa3bd478f805d0ef5279613b809d0e8526f677189fb1c1e3c0c6bf8037086a1fcc4fd8e0f05e636ac7818d7f0ed226f44f24a0f87062a024fdd5351dc5279605e9525013e397c6678f00886f523c21b49bd82163a0243dc1371d39195632a8e9c90f31cacaad47ff947e0c8c52045cf813a17262e785cb0b92562416a45cf85061f4c3cd85cf252e0b523e9ce01050515ae2b585650a111db6585815317091be61c283230da61c9c33686f911021b8a091c03f02451be63e287cf15051bce54e87d28b1315fc12691ec8823516c9708c4e844708a4973421f8d0a14c210cc4030c721c8a0eac6612645000e0ea821f0b221684111859d097607540db8ceb000619a437c82190de61704ab9941d0b7e09ac5a78bc10e762b0468e8d1b1a3e0c7c1c983e72aea104210fc4bb03aa162411185a10b3e1db410f822904ce1ffc9ac8bbe8fff4d6425d81d5036e088c00186690df2168410c86f30b3e33a468b8b4d07ce16143ff839313f51db625d81d500061db432f86610b0a57fc2e045898b1250723b6c4bb03aa088c2d0859f0eda21e427589e490f312ec0ea876d0862179a3b6c21f044e16142b887050b7d087e2c285c083ab088c00185a10b3e166c68889bd17862afc227844d141e116430c85a10b3a166c68c89ed13d6204c2cf8d110cd21be410f82190de613ac95f8c9f03aa2d44650867320ae348c690823102a60fa4a5d92e310f215dc3b641d589d627b44f5866902f24c8c3428d2103aa15c42bb8505035e06cc691826506fe21ec67641d583aa517c98f4ca18b3616844f589ed0bcd2f260ea8ede941f167c2cd85a1044634442ce8d1909d62afc22789ed13d612ec2328bc903aa07440168047141d2f262cf859b0b42088c688859d1a3213ac4f689eb157e113440996aa95871cf43634abf8b36088c2d089ed13d6167c688859d1ce63462507c58b0a1126f611185a10b3a166c68c858f01be088c2d0859d0b3634642cf8d11141e26f46634a0f8b3e166c2d082231a2227ac001859d1a322afc4f685e70d1a073437c82190de6283c5e4820f29c6097c5618ced1a46000c33486f904321bcc1ed86e31b32) (ReplayFast.packedGroup 6 0x2d249df909f0d9a438416c82ed05d632f404681a90b9236bc3368bc108a6177433a921d0c8648aa65ec325076239ec84f90e105d60194366837f275e457c039843d01324a9c0238daf2e160c549728cbca1c301948af83111b5e5c2a84fc3ab08b24e949d4864324ee427a73dc325273e0ec65f890e101260ec41d98bf1012632d422b84590f4e2fb429f83911cf50ec65f8809308ae116443f83b1275247bc321909fa3c654d484f53bf928e0c7c45353a588ae11649d4927723df42648ee955d23dd4e7e8af8065085a0224b24954f01e60b6c18a802d0e2e3b44b854cbd98fa32f49c7504d885a1784308837b2e36503a366d15f1e325c2c22983150c221b32821c59709250c9693e827d064a4092810c3df29613b268268ff306764082192c06f08ae4aa422380651d920c9404c801726be4f2c717c485103137261a3833f244d0c9619280650c2a4bf40378e2f04fa115c216808d005a37240d481ab273e0c240a487af20864aa29cfc42d00ca0c9413e808d005a1854037939d0f5e13e49b74dc98c2a372493e827d085a0de434585e6a7375654867538f947639c453a4cbd9ce232f28e1c70725cd0c9630a80651d92005404c8dc900de03dc97e927d1c5e115c8e192a5015e02ac192824303564b0a8e1c42d04fa01bc8e19332a3cf0fcc17b51c380de18ec9b7861500ca005476480991b92415a821c4850a113b26032827d085a022404a806f24fa3b2405b863b204b3bbc9b74ec988ae025403780d72d1a4e2c032827d1c5e185497e927d0126409476487af25523bd4239868b2a360de435d83b29d930254037802508ae10b4032827d0c2a33cc8218ec92551410e13e809524fa4dbc3488ed0a04b0254037827d0e2e18ec768936e818b515412e8243025a03149404ec99d92340e242850e99cb1cac2bf83be975b5bb46818bad07ce3392681c3d923cd048e8e194f3220a40ec2fc812299830e5c8214b47968e33046814c9da04a327461e5381984e12fc61e52f5885a111c08092f48337054c0cd534d8cfa05b4afd94049d4b09441298ea518394bae11592e18e124a92965d15f254203d45f852b78e761eca953ca3b16020c7c585529b8e2e1c24363527587e24ce2929c4c32b9146ae39e8bb4966302540399025188630f46228bff04a619ec0b5838b0cda4ada277cb4b07be2cc20bec17d09de385a595cb2b07060e045a350f990462c5429e8c6298ab0e0c62a50bd84b64f240d84529862a4a9c38b93232e1506760b6853d033a4b2c2944cff97062e1c2a08ae497832f0437a83e725291a8e0b582530a7a19f4351819c97db30bc5f6831b182d30c66188cfea08731146078c4318922ffa81fcbed063a29d281bcbf3063a29f27dfd1dd021e3efa595cb2b071a3262812c0952c05405e308868508a53f7e101804a941f283c58a4e9d9d3a494a79dc68706f93cb601e843b1e3f52347804f07885a0c449ce830f0e2e5c2c768936c9e0300f477ec10f2a493bd624285069ddf10b422696450bcd3bae2168ee5889a1ac42f34ee384560c5276fd0f905f6449a768c42d089a05f47684ed58bd64a6a768c53509f313e42f345d58baa143a764c66108e53aee929951722153a960db8c3c900717ac08788029d3b043c7ef45c980ca10b4a2a95290b92096c04c4e8f821e3a0601e809d017a1d843b492970fe60b542e5843a9cff01bc93e939d25864dba73dd1eb0c8647da739d0cf0c86436a738c53f02da57eca3e4e63805a096ca1481c69cbf03cc18a4e579e3a4dc2716c1791c2f1a1429a428f87f60a3c7b640d581aa4efa709c24d0af616ea707d6592959380612b961e9beb0fe433d88509b9305dcab44daf8d22586a6d5d1450672404a6d3cc5925e52afe55f90bc9b3f0f7c19192db298e28b26cec19304e51ebe3d7936e8bb7511c2ed4d9985564a7403392a4828305043c84d7f86760d341a890169a6334c419c834b235534c681b83332049347e34394ae8ee705ac3b990429a3b0e84a704d17837a0f840f74ba78afa3cea2b4c73d0ad12dbe126857b2b4651942ad4b4994fe0c7c6104933a63219d2427c1e70deb2ec45de8ba6893b027c24e43c580aa55aa1b8c7e110c252ca1b4c77b2a350b7e2d3944c842b08545a482df149e0c7c5b742df842a2d2468e8d1701e60c5495282cf161a4fcc37a8b3a843750c40de892f0faa12ec3c5812d0166532210acb731a3a2dac68b8403120a240c10d8a4f01e609a418a92a506d2085436586d30da22cec5b282df0b4a075c121806b06e22bdca1084bb025a04bc022802d02925afa1b8c3ed079d08565b98b6b1a2e03cc95282cf062a09a420193f316760f7c10a8af70afe5084a1881bd09761f54096878b016638b210ac3df04d21cac1f8938526765bcc5b784190e0a1c2c25d8063056a347c1d795a306e2085412183c5039a1f3c5b2888118d50da610d8a4f06d24e3c57b436990761f3c68b821b149e03cc95282cf16e650c4a488b3a84372dcc68e8b6b0e56095ca488b3b0da60da441d883d0f9e4bb442d821b15ee15fc1f081bd287607b41e0c33d0dc9086ea488b3b0da6345c1f8933906fe0f7c5868cc9165a0c8c10d436986d22c346648b2c86d32dcc68e8b6b29222cec1e08d17120a240c1ef832306d22bdc12f933916de24cc9809381039a4d321e0c3d507e22bdc19183698afe)))) (q (q (ReplayFast.packedGroup 6 0x31842bf872b196a094c60e8be9128e0fa40a98589180a1844362866910f258d429e8c19182e075c2c58a288c23251c1bf86110751193e5f88f5b18c24ae42bf8cb504a61b1c360837f075219a4239894702a618467308eef182d11ce2bf95d507ce58343ee43b197ea311418d8c2084d7048c1928bf11eb631840498cb504a6115c0328073087a184434386850d02114c6558bed259614f4239934d071a251a130c123064a0194737873d04c2026400a804500920ec420f8227045609ac3878717062a1a5a135c459064a048c1fe873d04c209ac0328e6f0132012402283b105ee107c1158229044e091420d837f1096006400a8bb508ae06dc039843d0d8213e4327860d08920c5439195390db62b042bb856b1dc640fc0b686cd0e6a14f49a6941914da13045fc46cd94f20c745f7464f885a179c229865f22be5bba27cc42d089a550c70b43b184d601940918e6f04c202640238019064a116417583eb076213e22b5cc45187a2c2c617876d1cc113e61f5873d07fa10b427c87172cb21b0227cc42d299a1b04391951b10261b721d8c019002e1cf45da8e6f07fa10b42ee860d0892113430888990e465b5c0c286c72626104c2b5824284d701940918e6f04c20264023873d08ae06dc1928459045e090438e80591ba2107c18a83d510960fac3b68be70c8629fc53c8a532b9229ba130c1230e7a115c134841f04c2090417a812c84c3019422b826904d6098438b861108a603d49f0426184d60c9409183fd08ae06dc737873d08b22ed4134956506fe107c1ea82610112019421686c10cd23904327938507d64e7cb85845301de1c8c2f0802d0d964c4c2c584f30a12053c27c86cd07622c245fe8c0d0f7a2fba366cbf5161e300c3de8c1287631cd43719391076113e65728b7516ee1ef45bc43b18e6a09342bf9421157a12f4603426b864a048c1fe8457036e39bc39e8459176a09a4ab2837f083e0f5413093a9085a169c22684470d0a1b049c283eb273e4aac4ab893b12c6242c2c4894284c3116421e842d12b62c2c5ff8261089a383a130cc3d04a601cc6178c9d2699048e192845700ca01cc21e83b109f2048c049808927b65a345858c431d4a09841fe82691df609ac6d78c2f08a639c41bf904c84d70ec4091826108ae06dc59842618246024c1d88c1d07660ec41928073087a310c22b812301262c2c75283931ce230bc6228f1916624ad413585770b81048e27c83b1064a115c22c8cbd011a011c0248b0b188629ec1308bf1036e30f42a08e9d273617b4091810f2a6a3f4a130d15f184e1b3461e8261044e08cca2192b28d9b150425f8e9d246a55749cd4261836e30743998261170a1b341158315061e1c2416782d90b7e303c6328577077e3112366c1b7183a170495985770e120c4462282cf05b20f9c1df8c0e84c31ecc13086cd041132f627c83b1064a115c032842d0132256c6218cbd187a06dcab98267183a2fc42bb92b30e661c2418a8cf10622311411982cf05b20bac60783db077e51645c24cbd864a0ec4032809909f2115c22c8cbd14f6310c4ad842d198214ec7728c2e99833a747ed92350bd600f4a868eba997b0ec453d8c4309f2115c25f810f184e111c617853b1fa64ea4a9a939a95f7403c52945c9928e229c18c893a89f30c941d880d700ca011404c82f505da13e45f894e126e6330438283cc89f3256c78343b1864a115c1d884f90b92553c176938a8b930ec427c82690b92107c382845701ae4ea457d82f697d70fa42a74afb85da4f6c09680a70d2f0f3ca9c45c989f2024c1d8832508ae116403983d504d206dc1fe82f105ea0bac1f583f127b65a3477d85c9188e31046148b0f17121cbc25e8541072258222e4c5c918222de457f854f1819172608186970b922fcc5ba854f15f51a5e21e8c3f16122e0c37c824707222ff47388daf185917262c48b8715ca2df42a084bd19f51626369857f049a339450b82fb0c864424a9a905c89f3115c1d881b7064a116427c90370e5e17241ea83eb07e22f9c5358a7f14f229bc52986330b3619b436986f90afe585c672854f0b1229b4b3a864305f628ec34b839721f52f9e18e8bf517de2f9cac18b748b9313e481b8457076206dc1fe8065197a107c20c837f0b9202341cb8beb063a24ec5fa8bef17ca095c261866d18922a34b0b8be7207e2dd493892f497d713e41d88457036e40dc65e841f08320dfc2e48397011a1c14032842d114e29fc5368c4914de49c40168a73839e0f3a2e4c32500e610f477195af0b92111c5f58daf14e52fae18e8beb17de130474a880b2b193b8e57d831d147532f627c9037076201940398245044e099404c8015003201140249539197a1c141e74cbd887a10b420d944906fe172422685e68b9340fc738938f063a2bea27cc3250b9236bc27c4a7394e629b453c95db147513e62e4844d07620c9422b845900ca10b427c83af197939ee771841e997b0194216845908ae0c941d885c9089a13e404c8049008e3fbc33a9057045208e420c82eb061d13e6046826502f213e40d4841925ce1b361758709062113e69d484f905d60c4438b85352d923fba27cc41f0e0e1c2429a94f109f202da2e4c32522be115c1d883fd08b20194b858453062a0c442ee82330456090417382eb083251dc33a8fee87630c9422b845900ca0ec48af8e7b275e) (q (ReplayFast.packedGroup 6 0x25240598ebb0a1a39dc5f3851f12c93196015801b0862319228fcbef1e0e52443e8851e97cf398c1748e9c8a3f092428f8d171289147e976883d28422562286c5e3005610c428f94252cd2012c33a850c8a3f3324124949101662fbc783851f1fb626b44c380e5138e166ca10883d108e4bb45f383d51a3a398c47489b3037e33b25f3d4c91c7a2f9a7edcbef1e0e33240de95c907ba3f6c2bd8e3d276e1e143e792db13393f6e2cd842f086226945bc8a1b28121c142b6451f99920924a4880b3136e2664513851f1a2e1e143e78fbb864650ea783cee5143e13044f64ee5897e130c4f84ebba922245c4868cc912263aec984966907aa24d437c89389d7752446648913122e3aec49a83a31cde236449c83830646147c8cc4ebb989224e2752c38b2b3925264a4890d085e124c4a48965292225144ae83e10da6527c26b89589d3b10bc2188c810ada08cc38892a4937728cc4dd95c9143d398e2178431190215b41138e618e0a107a720c57b143533ee29e88d897d33eec7f24be7936606e46404acd8c622d4a4a4c949199210bca4884930976267449689bb14663124ae48a2f2cd2287a4a4ccc917de2524a4889f91272271c4d285a101ca130412481bd07ee2b341788b791cde0e8451b8385284a289c04b8cab059a283430c8ecc96f30c8c49c802b003624240b3816b02a60e0cb449002959b34749848909144e33b439a8107108e2834ac68ceb146d25262178431092612ec5f4851f129232042b6822704661c14388841f05d64a924a4d4910e5233244a48249159a28444db899907c25ae46ad4acd8b7620f442d8d5b13660fa4a5849499252245c49282572041147ea48851e8fa31f442be857f14211f4649485791249147e664851f1252245c48985791892249449a8c81044e532a28fc57d0afe28444db89991902312411394cb14450f1e21788b9078e1c4467d851f12361f444eb8be711720f1c3888cfb0a3e246c3e889d7049210c4217856d13a6276c05989e30e5215f45bc82f505da0d7c11383d113511f46218842f0ada274c3e880b313c6276c39a857b04922fbc4e584c1037e16ec41e92ed07d253223e8c42f1292124a28fc431085e0f1c3888cfb0ada274c4ed88b917de272c260862f0e2e039406f8acd1352278c1fb86d5038a1ca43e889d704ae147a3e8d6b3078d147e2d0842d086253442bc9687296220ec1ea882f109a49b42ad851f0fa133ee67d8e1d8b2e246a67dc9e3117215dc4ed859113ae4c0441e885b0e6a0fa42c58c6b13a533ae342965a8b8b10b4218867b0cf2262ca5a89ce878f22e41e384d70b8931960b385088b8b31944ed89e30e5233ac059849101be0bb417a891b254a08cc1158c810b8a274ca1b857d06be26a2675c42f1983164424943c793b622e45f789cb098210bc4eb8257078e246c66089e30afe33ac1f484930b1652c44e94ceb89220bcc672d2372a6a4342660c8b913ae0f1c4a4891a997b053c603c66926b9252612b89db17de272c260842f0862122c4f1857f07d24e4ca5886cb180d0f1e12b89db12922fbc4e584c101ca32f41e3857717da274c2bc89e2878f1cd45f789cb0c6216ec41d87cf01be2fbc4e585a10916278c5f689d30da252c41ea926927e20c5495289a9052a0b3c1fb81c529f20f1c4c583650ea932f606f842f208532d63128ae6995710b42188c9d82f214ca632c24918c3165448d4bef8c762fba613c9a90da220544e94c078ada274a5f7c42d085e03fc25c4bed839a32025f4c42f17cf135c2494bc186364ed25bcc7091663123c2e24abfa4de4dd255ec34d211929ee1cc841a94530e64343837904524ba2448c891069a34c2448c8911fee0cdc7f44891866a0d3c849480b89a2121495043bf87c20efa2b2c56503b11ef613492e88f671b3461e44a989525b5a34bc3971e71193e0e996f08c232de45c48c4916ed14a6126857b26c50ec62bf824d142d09865f4826118290c962b086dc84c3202c7b6419faa9a2afa091c95b12760c6c4a34049864a09840cf939f00922d246224049864a09840cf939f038601942168049254e023478382eb05da0b6c731812283874efc4ad4123864a048c0cf939f04c20124953808d00ca457c22b8459085a09fc17382db24fe00b41d8815b03850ec620180650a520c540a5871d253606ac12141c385b60bb416c82cf046608ac0d8837f178205340e18fef14f6307439682550d2d070e27f84f3158101260328123064a067c8af901704c24e7c22b8459030e026402280470092070c188831505d608cc115820918fa08ac967823905b20b3c0c383b10e4a1844362837f0c9e1a5c1f38e1c8d2f10343ed87dd0f9e216ca1993032599193e60e8c1b16f64a542bf8cea8c2308e416c82eb0d760dec5e085899122132e1c6838317ed0ec6363826b86fa0ea20e1d29b2e1636bc1d4419f84c2048c22b845900ca2fc404983b1033e1c5c38481972e16132c327419f84c20ec42c48597064a2fc404481231eb631840498cb504a6034c22b84cb2676070cb4693db04ba01cc105814f04d60df4a51838d1956067c3ef41c381c2097421e842d183a2fa44a38c150c6603c425e96870aee070a2c4c26107624ae4091832517e23d6c630857f012632d4129808908b201cc9d4858907ce528c1c681530fbe1f8c3bf878b2c3206522c4cbf11eb6) (ReplayFast.packedGroup 6 0x10bc21888150b1615b46408711046612e44e589a907c215fc0ed842d085e0fccae4920f092e485a10dc1db04271cec2c8938918c9035606b82f681230ca406a809117de272c17489d704260ca406a8091123610c4217821b102a274c0df89e305d2275c39583e9049a15f49b18cbd19b1086e10d82e9955e0ca210dc32901aa02444d489e312362fbc4e589d72b92084e25e89da81232fbc015801b085a10c413494910122059c1099309083e106439e837f0436247c49a88d9127224b449484bd0a1a19b412994b5151a248210dc269083e1c249dd82cf0bc61cf433a872526125244174821b144e288cae588fc85d30fa41ee89c68437524410d89c71386153c474421b849a178c33a826901e62fbc21881bd043627e44848a33097a054cb5293628427006c015809102ce524413480f30806008c2ef843107aa0f1ca6592e928de0aac1bf954f062a0ba438b871d04264e2c03984bb09ba596c0c282430a1206e42bb890d1376147c48488e92b9223f228fc24702a6326c3c492ed0efe20f40ca95a31169143648b89391892244a1e3c5e30cea006c015809102ce4d72048c0f30046177c64f80910556553c18a870925fe0ba40498212812303cca048d1d01221c2417493ba86df1f4428f893881ab0ca412e80f301a90ca61e3850d065214e42cb836e928b0fb455f45b79afe34c21b7c90d0b6e24b45f7891f09820dbc1d183a1126a236475287d78b2224a21b7c5b7125a2fbc48f84c10aee10844949301107e1f2449c8421125210c41b792e729961064383893507aa0e14752963b11b214ec991892086df1084494822b04ca23640b583831d4a0dbc49a873d2ca914e619483c70a1a14e43eb9275128a33241cb88dc928b23941d089408faf244c664890c8a7352445f785770b6e14e4664894529222fbc2bb85b70a7228a466489610bc652445f785770b6e14e45148675003633241438187269e10b421894b5135a0e442bb83df0da61c9c336933d110e21d43eb96b712411f5e1f890af1ee208146984539922626944c3825f2846212c1f883df0832266439e8ee506fe26842a0963a86530f1c28685b70aee2fbc21684310492524419487d7135a26cc4c789870b4203941ef815307ee06f436981ed0f0a1e2c3aa888902d205b499e899313421a1429c49b384922fbc2168431296a33245148961129a25144a883910a7e168407283f7037a054cb4849ad934a33244b247d7865252442db8bef030e076c3eb89f9138e16845bc47d7849215dc3eb89ad0b4203941f48d17037e162c4d94d1782d60fe49f68c9a8faf09242bb96ba865352442db8bef065203944fc89ad11e239bc68b8c4913e90ca65f794910b6e15dc3eb8d1711ca33249a788e9037a24241f086d30492076c2f1802b0036059c1438a29120a19d4393866d1e620ca40858df59b5641fa68bc5771cde327c4c789a1134a261c393866d0da60f8437288891086162c2c889951c66266264fc265072e05dc8e183788faf2fbc64e94910046177c217843106b61f5c0dc81bf037a26cc47485750e0a1c44a04937305560bac1884c9d885a10c42cf85a111e232744f347d7a92209245f787d7108e345c7378ebb02d205c47dd8e631cde37d41f086f91446327c4fa4fbb885a10c429989ae9d77178c33a83f90eaa08943c287cb0faa3aec4e383e903da053c9ae4ebb9f7628dc1c295989a2f0fe4124890911d20f8468b82250faa3eea68bc5e30bbe10b4218816902e223d429c86850df224123ebc3f906b652441248bef0bc6008c2ef842d08621f5c3c7816902e2345c1558e631d7623a447a94310a720b3c783c71706213aee7378cab135e31245044e63921232ac5064df59cde05c40b4930907aa35d44d786f9141135d621684310a65345e3eb8df51aea345c7dd88e89a2f10b421894252812345c5004df5885a10c44848a0d1a2e50226bacd7511e223a425f95c89aeb10b421894091dca1c1c29c95c9135d345e3838538916b10b4218816b02da2664a5a8a008b6f16dc2c888c88b6f23342db88a5049a2fbc45e85770c621cd425e85bb107a210c9768d1711a21cf45f788bd0b4210b421894911cde22d445083f7037a35d442886771bea29ec20f88b1045219f429c88c09beb0f5464d4d758da6235268bcd17116a1cd42bb85b7114a09345f788bd097a16ec41e885b1aea235268bc7350aee16dc452824d17de22f425e85bb108618c42d08d17115233246fa88b09a2f10c421788151cc516de5f788bd0b4215dc21784311a2e22c41fc8e4111a21cc433d88cd0c6212f42db883b109a1b2ca9f8e628b6f1cc4ac685b7114214ec65588c09c831cf4425450d878e14347204e9d82a63b9a720ce411cde1cf44258c649c832fbc45e88cd0c621684468872f1c8218644fd8cc911623a741fc867b109a39dc42e88c9097a1912720c8d1119a2fbc45e88a9199222c473b8ae71c82232274ec42f08621b2c2b68e63918a1b4446a4e4180e6025caed88a09a2f33244544955914a2fb4462450d878e25542864be797ce288c39a8a2e97cf1cbc3988a1e92ab097c4aa94cb129125565f68bef085a10c41f8884b29224c2439287070e7a25344ae896512aa25144ac89610b4203943188e330da20fdc0e282571076210c42887550cf205a429c89509293178c21882d08a3f3904513450d878e))) (q (ReplayFast.packedGroup 6 0x10b4218921f241a40c487f937b027209d49d54523834a0ca42f185eb0a420afc15d8a83231247dc1789225099f133c33a4521834a006c143451f83960f2a286c1a500361434143451d89761172286c1a50a1a0bc41798fcc8a1b14340d28329057e10b422e80970576178c01583d50a3a133c93193390cea4ca49ae451d805610c47d7848d01be4ca4284450d834a0ca415d8fc305e60692237c46f2401137620e86ac88df133c8b644298ec21fd46b242d58e7a4bfa13bce6f0435069613b81a505aa178c2178431085219d4a6785970a12053c101816103fa124c67583d508de2834513890907e205b4129821b0e723572237c4bb17da33ac1ea832900e610bc21884dd297e086c237838d2a6a23e4919923d0a9a490226ec3d506fe11bc1f8821a88df1cb4ac28a01218e23f2214c43127d10b5613b82d503490f1e19691b085ab178c015801b08620b54284850702ce19a433a821308de0ca41e3809712b10f1e1ea8329085e10c41e38093085222943e8892504ae4954927855723d911be194809712c910a640a8e6f07e50f1e126857f10f10b56a9a82d50a0a40f419c91b085ab10c4194802b0036490c285816703520d1c8ef4277834a09dca9a920084ef069419995352361069616a81a5215210b4862843121ae10bc86590b90056006c13b8f97013e10a411a80c1078e3fcc0ed909b02ce41e420394e1043510a63b087690fea1fcc21d85cb013e11bc6b284dc878f10bc865809f065200ac00d823501823fcc0ed842884ef09dc1769068834b42a485c83290056006c01e80411f2e3fcc83c80df02ce06a40d2909b08320f1a16ac27705d641a213bc42d218a10c486b842f219642e42118277014618b428687b105aa4c6c84683b72152147409f84350fd21fd440b874308de10fca83451d85f242e4194802b003600f40208f971fe6080c0b3907905f6416c04b936a8a1b10bc865862d014610b4862843121ae2014238846f0a9a137624b90d90916433a268d5351f2d133e1ea84070436104639e841a878f101c10d439385660aaa1c4c6330c6227d45f78980865310b4231850d0c4a186456f84bb0862135c26c84cd17ce0ca450f89f1119a28bcb4d8257107e21d41c49651133a52d4502838f1d990e26216846315be1364466862509ae2f9c26689f1143e5a6c41f887504ae28bc30c84bb0862086c26e8d1d120257944ce94b5140a0e447664329885a118c286862515be135c5f384cd09b2186425d8329078e0e2404888ad12de13444bc4389885a143419484630c4a2b7c26b8be7099a136430c84bb07260e2445e88c90c6209645a9439393ea288c3188c8c87130f1c216850d065245d47ab805722da2b7c26684d708c618641c989ed099e0e245a1439384aa00dc20886fd072617bc77444cf93da25e44cc8b43052a0dfc1c9886323e223f21e3c42d0a1a0ca48ba8f5700ae45b4231862515be135c5f384d90c3212ec319864d10be21d41e388d12a76133c2f786a6878f18645c68a230bc6289c33a866d23150ca621684630c4a2b7c26b8be7099a136430c84bb078e0ca4464831d12f10ca61948b8d28b6260441f88750a3a19dc33c965b12e51476353866d13090ca645e86312a963fd419488d4899f19dc33c965b11810f1e216843101220c7c46888c904b257ac41f88752ca222c4a5a83c71182133c450450d885a118c30c8adf0976135c26c84cd12b222a44ae894d0e6a095caf58b8d0c62210449e886101220c7c32644dd87e20fac4dd892c89a3516c3188ace8527180c14944cf87263b321e3c39b052a3ce2194c5770afe15e44aa42e9885a10bc194421b8436278a147c5150ab5086e4ed828f04363872147c28f13ae086c48d8bed13a615e4174821b12361364217882a85d302444b686331172497c12b84c3196d0a3e630821b89ba02444b683fb085e086c4ef85c50e4e134417489d7051e0f84267884d11020f1c12488b909b6035c24985770dcd0f1e147821b13be1c9c26e84d1012225b41fd85c505d2275c2678871037a0f1c21784310f1e05a428689cf02da05c4476898b0a3a274c2c3856d0e1e4ffc1be839b26d51476048896d07f6086c4ef85c50e4e137426882e913ae133c438828f037a0f1c3c7850d139e21443ec842d0afa156c77985210b22492a267c59d0b42274c75b89ca851f0a3c12282e90a8e275a147c4cf09ba10c421789a9102a274c2be81bf0436277c39385c5012225b41fd84d10b3a21443ec855b27a6203443882e913ae0f1c3c7850d139e05b414788ed0b2212ecab9450d82d235d2267c431085e26a440a89d30afa06fc26e821b13be1c9c2e2809112da0fec268859d10a21f649e987030f6e0ba44eb842d1396133c4ed97071172223498344dd885e10c43698c2685d3134410d89df0e4e1714048896d07f610bc218859b049a15fc17485b91076210c42894f9184d134604884d112d90ba629d8541139e32ac476421b878e02444b683fb0436275c2cd872b049a15fc67589cf05d2274c0df86d109ba3bcc432850d139618d442885150a3a4aec2ad450d812210b421784cd2e0e117425888b90c3218bc4ed925f0986193226ec1bf19d6273c126859b012225b41fd85b924e620ec417855b0a462134268c63313b50f1e048896d085a10bc07180ed1172272c194c4d12e0d0ba610d89d7085a) (q (ReplayFast.packedGroup 6 0x10b422f845d0c4a4d3a02dc1bf0b3a137401185770bc6177c074824d03de024410d87990442282450689730ad21b4439594d107f618d407688f51076211c7ae882f0eaa2134676855b00b617fc32b867f0ff21112110c53d0f3209340df87c50f0e03943eb856912122384368872b0c6a15741108f5c8faf09340df8981145e2f9c51b83fb0c6a1b4424d851716dd1f1621682d5120a13643d6c09308bd1e6625e8a050a7a28bc2b489008f0f23442b488a083df07bc50685c5097a28122e2c3e70e7209340df93630b76053c41e935d10b619a437d44998e7209349b18345276507be39c83f5049a06fc2ce842d08620f8c3c781ef0442482c28b85570eaa126410e42218a42125c10e41ef8f1e10b421881ef093e155c90541ef84421ce41fa824d037e1674216878f0932127c9b193b3068a4292074c1bf084610b45118a011136289c36885c507ea092c1f3878f0f0e1e2c3ec8ef303da07bc2ad849f007204e485291fb01d21fa467a478787ce1cb43c3449b8b3a08943c8885110620a3a24cc78f085a10c424b84990936482c112851510a1171636881bf0b3a024410d89790ad20fec31a80ed11fa05b41238e3f0f2220c42ad85150b8a21423c7c42d085e10c4904851324251376011842d085e10c4a5a965b0a6633ac65586770e0e1c3c38b8169046208a411c857509721374350836d0f961f143ed878f120a28644fa8597126a091c0df8e3f13021eb4048478f804610b421894b519d632acb2d87070a6608a426e878f0a821e643e8c59711b11e666558541085a10c42998239085e596c38b84b911e208c4387857511f219dc0b486a106da1f143ed87cb049a06fc71f878911c11e3e011850d2cb619dc2168431296a33ac65587070a6608a426e81690d420db43e287db0f9608e42178717097208c4387857511fa28444f685971252091c0df87891c7e25e2286d65b0e0e10b4218850d0a651e2604895d72b8a0f649f889c68d4310b42188cab19d652d447289a10a8216444cc44dd86fe1372011c02319d632ac23785238bc610321aac73b2711008e2f183550d26008c206c67526b9008e1aa82070046248429d87d68047006c103802b02ce14141aa80230bbe103420280910a460ab435083a10f1214e44a8478986aa19b44b246a1885a10c43c486a121e246447da9193232e420402e860319ea144cac04789a33614e41c289928a47006c103802b193e059a206c14f07aa15dc10d838f0e66092c20687df0fc61f043c587990f621bf450d435587aa15dc015801b085e10c4291837f06aa053c10381670f12086c3c7839f126a1eb43f1878b26ca1ec44e1881514311eb6aeb8a368f1f006c103802b02ce1e2410d814f06fe1e3c1d387ad12a11f1e217843126ca1ec44d7881513f91eb63d68a2d12811eb610d83d50aee1f2c3c587ad121a1ec612581bf03d91e3e50489351342092c51687c50fb653ec51b478987420e944b043558a460dfc2f1935d0cd219d435e878906aa1eb41d183a50b2e1ec43c787b78b1627f23d8c58b11f11eb61ea821b0dfa27f450d8995145a1f143ed88392bae28442c9892486ab148c9ae86690bc619d43c4837f07aa0d541d2821b0f621edc50687ad14591ede2bb8d910df6221c44587c90fca28b4aeb8a010b2624823d8c577134a364437d89991116164c3f295d712251eb62bb87c70f8a216c3ed88390df6164451346fb8da21cb437243558a464d7433485e30cea0dfc1ea835512121bec10d83a311b90d56291935d0cd2178c33a86bd06fe0f541aa821b0746165c4a8878f8d4e14f40a9892915ce3d6c9a743558a9615dc37d86ad06aa14f42c98a268f130dfc1ea857726d20e6410d86fd0d5a0d542c987030df6242429e8a268e0723e429e8a108dfb10bc21888150b1a0fca37dc5770a9636443688355265e164c47e43558df624e44848a1b02a606fc1aa95a519351bee37d86d1124a23e40a9966b2bad1bee396932f0dca236444587e52bad1ab62f185df11ea27f450686d1265d0b5e04f862d05ad19be04f862d05ae1eb46c34523885a10c429186fd0d5a141429c83470df514e62168431237e144c8db45238b2e28242ef85390bc623d4291850526d2264c2168431141a39bc10d8381233646447da9193232e19bc6ac94808a47148c9ae8a0d0cd24da44c98921049a39bc10d838108e51bf621684310d4e1ab41a286fba326144c8cb46ad885a10c48458513210d14e62f1818708de4d7433a85390b2e14f40c3846f0d4e054c3eb46a7885a10c480f8513203517163948a1e88df00ac00d846e8a7314e42a7c597124114e60c3802b0036076c0a98167202a0e341c1821b12a2264c39e86251769148e2c88a008a4320bc2cf85130a361bea286c2292579133e02185f31db604a2237c20702cd0ca63438376846b4a2414941a58652069411a85210576477c237924306860bc4900446f834a0bc411a81a50652148415d91df0bc611bc33a4235846a10bc267921505e20692267c235034a0ca42f1842f0a1a494470d91e9099e45ea286c235085e0694194834f208e557c1a191e8846b08d419481a500360a1c291850d013e00f401594810fe61da406081db012e4ca211ac1a505ce0ca43a982f10a46143401e85390876027c05987e90fe64a5c3b480c1046a3fec80084e5201914e604f803d0846) (ReplayFast.packedGroup 6 0x28544ce872b049a06fc36883f902e2098c22f8093119a088424d8ee484431b44126853d0a7614442e28a170122086c1ea82210cad098e12684bb09b21334a1088cd13e24e5c41d412b8916164426e826312f2008c24f812b012a256224fc50d0c3210b421788c9063a038c22f8073093e13044f684b3096208cc11c87170e22145c42e86470e52289a28bc42f086215d450880e3063a0fec286859f25e24c1c18282cf05120f4c1be89b713321b5433e884d12b218945f3449f8c9221943b781190492127a131c59109ba18640118bef012227b428b852104c6232418f877100e62b7a290c8fd0a7e288c312895884c7098c98245178a2e136446445178976024439b83f517de27b428686190b3e10bc2188255063e2d0c072864d0ee20dfc22d886510ba064c40688fd1d2a4f5c98b85190a364a7c3aa86cb0ab215d4508450d8c6218cc4f68bef12f1137630c80230aee14ec29e850d09ba2e3c28ac31f063a024410d88e11cde260226ec7350a7a14ec2cf8577085a10bc45088d126d2165c2c588b111aa229446283f902e219f412686d1037e137445e84cd093712cc25880e10c5e126a26ec735097a18c426e450d8c32008c29e85910aee10b417484d908be024c47884e9049a11c2011c023078333ac65583890b220f043e884b98a82127e2cb89288783165c49a4389885a596c38b842f086214cc11c84b904621c3c2ba86a107f219dc6558ceb0aee14341e08be7093e288c50c89f5146e28bc1c4859b0da212f426ec8511086384a24fc247085a10bc25c83f90a820e2c50889ed143e289c2ce81bf0c621b44ac9884d01da1f6c3c48978878310b447e890511f223c464e89090e62093436883c108ba18644808471897a18c464a43c18976384c48094b71075084e109809712a1084e573862512a1008e2f183c107aa008c504859103de2484103840c8047008c50085930425008e01183c108e2086c12c8a0d07aa15dc21886fd13fa127c3348331067a142ca7d82070fc624843c58c5e893f27f450686ad1b224da41c0899288e328341ea85e30bbe39bc47a846f26ba19a42a7842384a61cac2bb81532c6a1eda1e0ca0d078228242cb89210b22162c2118a0083df162c50081ef13f90f062cb8921004615dc238821b141a178c2ef83e70782264c9b488f502a6528ca3087c687831cb41f3842f08620c8c1c089af2bae20543f187dd13fa1e2c42d86d107821ec224cc3e719365184a5144718b2e2834b8782d508e24c2450044719182101404889730d2624842ae8799284220ec97893071409016e2f185df08e1008e26e805b0046153a238ca090a82126447a402380b6008c2cb89388047016c011859109d2127c2cb892908e214ec49a44e98b2e33ec494449f81ce132401e8dbf0f1d12660b0840c88e315a41f2821a88db117422f809713f5016e2c8805b08da008c29d8693085a10c451383e90a46141433692210a264842236c05b09ba164421fca010b162834211c9fd07d207be506824d0d2610c40ef850b029e1e320efc5e30ce9016e2c8805a828310b4218902d0a2640ba02dc4dd0aee10bc218805b028228044fe824d102a26bc50686d328761cac1f096710f9e053c440935d0cd21b920a0c05b004610b421881ef028213240ef85131f220d341a58fd90a0a3e020efcf95069a0d2c7ee85051f05050624c81e3028210bc21881df0a264324822834d0a0a49320efc42d085e42fc820834d0a0a491a0a0c1e30282077c28286a683bf144c21681df21620d3491841df813e00f421a87e90fde1fd443484710b96175c29c83e90ce10506216843109d214140a09249069a430a0a0c1e303be093428d83e90862050485b834d247d050604f859f084610c401e84350fd21fbc3fa886908e211b42e585d70bb210fc24f86710e863c4c0a044e983c61a9a24cc42d08621e3c04f80e7007a10d43f487ef0fea205c434847108da172c2eb86290c56126490584970916486224cc24d0b3e15dc289851509d23afc09c813d03da40b43c28505109a4844395867081cf10b421880e683df162c50840e7a3fe144c8fd405b89ba008c2bb842d085e06fc02d80e7144628044f68bef12f20fec0f785690436092c24c8a1f0e6e0c6c28b840f0976148407084b28a2f2fbc9e1897889330f9c51340e780b606fc26e80230aee19fc07389e709320f9c506449997de25cc216842f09322304b838a0509762f0224cd4011409039e01184dd037e016c33f85770a7a039c1f1849911e225bc28b88bd04c6024c66b4517a80227c224ccbef05d222b4a00897c81cf1e1c1f1853d0aee10b4217851701c2039c2648499276a12ec25988f10f5a22f224cc739049a06fc2bb842d085e0c6c24c9363097612cc4f844998aee1262264c42d08623f1c2898fca893306fc01c80bd0ec61da440887f3099210d424c90a28a2f145c3c7873907ea09340df859d0a42103c18d87910eaa4bb441d8e3d18be384c04f8039017a338c2644517885a10c428b851b241514862ce842d08621f8c3ed82250a42145c9054787849a15dc07183190f0e0f8ca008a328f0f0fd477987e3287119fe126842d085e024410d855d0a7a195c482898113ea0ba413283fb0f0e038c33f841d0e121334258467f86fe0e5ca3689a08caf15a40f788f08abb086c50489e70ad207be17484cd01d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c4857449f84fe039c1f583cb044e08cc11b83cd0e0a1074264898304ee243c1f481d712ea15f409f849f12ed13261fe80192ade0e8449d449f8b2240ca13bc90f07d200a413d80190cda25fc1d288df02ce054c6bf8fea83af075c13b449b82a6237a237c6eb0dda1ba2236c5412c7110fe3988b66886329f453a853b14f110be30582b9269110b6357848328f9016e29e805a884717e42f6861e881b17cc2f5907c871301041c443ed8e2e1c2436043c18d06185a1c4cd9b08750dbe3968d8f08150c1e8bc913f22325c148ad42e9a4d6458a168c6551f610a3e126824b04922ada13bc27f0db60f4a110c24b049222da10dc8af116e234c45994f7117d084e0c5818f1ead069639b8c228037006c0d24205898650f20f8c73501d107be26d96e283bf189416541418e765952095c72b0b71046e2d0802a81d3094c9c340e787da147a02dc16d1ded00ae31a8e108037006c0158ceb129100ae00d802b023603a49a98a1f0236006c01580e926a6289c110805b1252039c2cf842f08621434394812b102a15b44db86cb26d2266433e852a8257046c00d802b01d24d4c51387290a1a016c49483e90862141c334822101ce167c1b78a11037e1b44992888911021f64147884c8237006c2f1843105a2016c015811b0712243208dc02b02360f542b4812a8237046c00d84310a0e19a4284814f027e15ec0df8e3725da20f41268a332b464c0425e88d505d227e209fc57b049a1cacb1a411b805604fc08d873904ed04fe00d96c6823719a4015801b0862142409f811b0afe0e244b2413f8056286ca60842d0976117c0498a150986231208dc14f0cd210bc2188815190215b40dc86cb26d238dc3c2878b0f9e222437289c71f9e2692073c05b0056006c21784311242141c2848669029e039c500824d01d228342bf872b07d258d44fe8815135e59c49b48323132503a6218801b03be141a073c4310036141c2f1826727a219d202dc05b005502f63188d1a80b7006c21881610a1100ae02d801b18ca006c4a4802b00362fb42188507299e19a447e8a11144e02f4a5186d107ca55d202dc01b085a10c42d585070cd2016c29e813f18ca2fb448487030af21cac720821b04b20f9437d888911ba210c312851d0b75016e00d84310a0e19a42f185df11ea15045048c6517da28344fe85790d5a00ae720821a8037164400d80e90056016c246842d08d9016e1c48958805703a41e0802b0a76016c517838912b9016e074801b016615dc216848d08ba117c0398093012e27ec073805b0236165c45240e79cde086c2bb83e3280222a202dc3c1005614ec07481870a2a016c07383891151016e074801b00b60e24069890c80b70f04015853b0036016c49a40e9878200ac0a0801b01d204fa0a0c3c10056164400d88fd0a7e288c074c141091a03a20a0c0d7003504fe29d853d1209039e2c883c10056232429d88d0817b1ce43968a26812341b4a9a91488057006c06b802b017a28040488973003602cc2bb88c11d3e281205ec02b043631d400d402b803600ac05e82050aee16349ae86690d5902f650689210bbe178c01588f504a2006c05985770e5a07c2015c01b016615dc1098a0900b624840158a0c80b7178c102840c80570f94336838f0e6610bc218824b28c60c1c0dc81bf0d9615d44fe401b817a16ac1e0801b0a7600ac21f8920805702f400d853b0d260f0402d4023846206c200dc0bd0b56006c011846f09d20f042a7402380360f0405e85e30862282449a853d120a19d40b0850a8037076c011801b050e0f040f780bd005604fc073838926524d7433481410a7a28341f48422828300ac0ed93290bc6177c216843111ea127c0a0832f2346144c8cf40e7827e0dfc05e824d0046006c14383c10b5615dc21784311412039c29e8815120a286404b81bf15be06cc25d814f17ce28dc1f49362827f008c00d8287078207bc05e849b141214f4482809715ce0af409f8d1d0255126e00d8023050e0f0405e849b141a14f41c489088937008c05e81ef0782076c01583e90936061c29e9329180e108a24fc3e91211126e00d8287085a04fc15d82bd08c504fe2168431231e47348e993310a2604fc32d882709cd039e011801b050e0f0405e8a09138614f41ee80e7120911be011801b050e0e2604b8cb483df0bc401140e7817a16ac0118577012e2b7c57384bb057a06cc5f3814f02c2039c49a824d26c606fc2c58a1881cf32ac05e85ab0a7607bc49040bd8aee164411083891402167c513858b14221b4405e83d501ce288c33c8727267a287c440850d1099039e05e83d50b22162c50885971252289c011857700360a1c07388fd1cde0e9c10d872d08de053c28287b10d8a4bb415987dd0e8e5a7c1c0899888df006c24d828681cf0f542cb89290b1628440df86d10aee061c2378c9b26ba287c3c586690e52222437240bd8b22165c494858b14220e245008023093e039c264803d017a039c494802b0972061c0a99329028112e62a48829086902f6073803d0f1e027c5138693086a1fcc3b48523029e1e3412480bc893f1644513859707d224a21c4c59119d632ac51188fd071212e224dc3a705a504ae1f1821a8047008c095842d04c7122c22e422187ea0fec048897880471644011859f0aee10b42178a1f0a7614f451789010b2e162c9b48a33125a) (q (ReplayFast.packedGroup 6 0x239c47189031892241a1ddc27f04fa016c187822b29e21c24973837f29960384388823307a61c5cb5182390e6a12ec13d83bb058e01cc22b853707ea5674a53816d13210fd607084bb03da267c77895f68777038425d81ed0c32115429b83bb133e26fc7788a072bd652f4b6a43bbab3a3b344c8421b81c2016c25d827d04fe232ca78830f0e2e1c2411596a31336086c4ec92e72812532c1bf88ff2b3a28aa10dc05b0a42147407084bb07e9038602d83bb01c25924274851d097e232a070c3bb00b6038413e827f2c9253c418788a70e2e1c243888233045608e4b5183d3115e086c973940929960dfc1dec89f2b3a233a10dc8b704b222bc1b088d304360e049d9857926e2230a1b0c3d506da1322070c05b04fa09fc1b080e107aa0fdca78830f0e1208ac20f89a707be2782070c3610776016c13e827f29e20c3c384871104660f4c0708943128e212c1dbc90b2b92258a070c05b07760d841db94f10e2e5a8c13f827d061e08e411587090c5e03844cd89890e6a4b9ca0494cb06fe238c4cf958d0a8220ec61c88091d2a10f41de84a30a2b14dc4c844a3ab1a20fc43a85411bfa05b419e80e8877b09f413f9123251643d2070c05b07760d84a78871104fe09f4187823307a61c5cb51827b0946269c252837f064643d484480e111d60eb4ace8625237617b42fc861f0f4a5512070c05b29e209f413f83610776128c4ec8711061e08cc1e989a70e6a1294191912306fe0fe411c80e10c5e1c5c12b859b074e277433d8a85298a0ef44e8946d26e22732252c27d04f60b0caa9809700e623aca55862513b9128ea78827f04fa0c3c11587092812532c38485e5005209ec00c884b02ce19d478543b7a9e21c5cb51827f04fa0c3c115870901fe27244a5898d25ce5024a65837f11de56744f943618776166c02d80ff04fa09fc39c851509460c7c1db93b90a2e53c418787170c5e0384b51836113190ede02d83bb0a2a128c18f827f227e0edc88c44a38a3a256c1fac3f507b628c21fac0e504ae09ec13e827f29e20c3c38b862f0e2208cc11c96a313360fd41bf83870586025c47f43f58e720fd441c93b30fc615dc40684a5094610f423385370ae6280c509867d02e21a6228ac05b07761454290c27d04fe53c418787112d8626e228ec0ff13dd145639c80ff063e14549da93b90a2e26ac0eb89e90af227da28bc31f06e1145607f83d507ee26ac3ac80b326810eee0f6805b01fe27ac4ab8a1d0c62168413e827f2c9253c418788c709d21c5c384871101c208cc11596a307a6265c4da83f906c2275420f940929960f5447d8a21049e1cbc542832322460ef43b9436187f209f413f831f0e6e095489f911921d60ee41dd836106c64d1a286c9d511d614f44e644e983da016c07f84e9093f127c46344e983da016c07f84dd898613044f544c9916e22cc1ec88a2893f12f445d44999636219c9d643f784fe0f2c1e682330e2221ea1e1c25501790b4e1ed93a081ff03fc31d887a83db016ca78827d04fe0c3c11581ec844706f41fb82490b421b4c3948d5b111222044068225109a149474a41ed8e124af20f5c27b04fe0bdc0598ba6827f48a4855833b234d016e02d822312d6260c24f890f04960f9c1e187e30fb61e2c3e7813f12ea075c4b483f3287607ac0a7833d09b504fe111896b04960f0c3ee885b0fc61f643c587df0f920b4c1f3827d037e15f4368813f267a12640f6855b12fe237c19e84df1a3e38b44b38a2d12e107ae111896b07ce092c0de81eb01661d6224fc49f05a7088c4b5827d071a0b4a24fc0df093e1f8c4218983044625ac164896907b6016c4bd8737099222ac2ca8977280251042bb857912ea07349e788df0a7a567c4b844c9ae2624ea24fc983044625ac164896907b620e42ca897686db037c3ac405b92f6260c334822312d6179413e867507ca016c4bb873b299e243c12583c30fb61f743e7885b027e25d40eb858512d2170ca1d832304523cec4b3413f8afa1bea02dc22312d6260c1f285e50cea19a413e8259027e243c16489690da60f0c3ef87dd0efe1f043e4885b264a15dc2bc8975039a037c9e788df071a0db44b38daf06521a1c4b8839d04d6016c0a78f1c86db088c4b581cd279e237c1c6816b06463b04b6a836d029e25c433b8e568787088c4b583e504fa21dca5182d386fe0e0446f8f3912cd0b2613f83ef0a3d04fe111896b13060f942bf95a711560b244b481d712ea06fc09f8d910932053c1bf88df05a624ea164c0d703b6088c1da83f30eb109de1d386250591088e4c184e90446259c26e849f04ee25a436984c9121e097c1f8897b0e521b8c44388810f821f3c1918ec125b60f0c0a789750372163410644e98446259c274838311bd132627488df048e088c4b3827712d21434b5d4223899209f41bb83750e0e088a274c27d09d21a5c4b344e99cde09dc4b4897f1892260a26ec27712d20f7c4c140d584f609fc06a449f930619b44bf84e9093e243c334827b07e24992264c3951275127e4c181db0052006424f84c911be059c26e450d8aee15fc73b897689bb09dc4b484dd09d30e8c49d44dd84fa0ca44b383830646054c80a44c99cde127e336897e89370f2c1138e61079909de13f80e7121e17941f583cb079a260c1138233046e1c141f4841d04ee132426d8675093e0e9424d44db84f6) (ReplayFast.packedGroup 6 0x506a3a1c4f50299006e00d90bc818b006c0624703803633c237ec01b1c1d1bee00d8cf288f7006c23d46f98036204a262c01b09891bb600d8bc88dd7006c9e046e980365222357c01b28a91ab600d94da8d4f006ca0746a180362a2234cc01b2d1d1a5e00d94ee816f006c05b40f1803603c233fc01b1a89196e00d945e8caf006c692465580364cca326c01b28f1034600d80d08117006c045464980362262323c01b255518d600d92808c57006c93f460180364a0a016c01b0059179e00d85e684cf099c300446f87ce575ca15846e8c530f7c96d416f9a0e2edc0b78cbe8bc74f6c05845e1a87e3e6a2efc01b2cb1176663c906a8baf17942f08df8820f09f408389888b97161c43e45c98a762c7a2e2c25119dd170e2b88ac08b3b09f479d4517849a145a264c38b0991164e07a880a8b0b0f54448436981720da2041c0fb01050db62f2836c8abb1cec9f7455b8e721e5a2acc73d14f5153e2f794808a9317cc54e41d183a24fe229cc7391a1514ce2c594f48a57006c17c805b26d914963988b328a475abcb7d45218e4e583a28ec24d26c5145e39594728a1b1794b5644e98afa58d226dc3852b3513262a0960488e70dfc70243f7870a58a21dec3e92d250ee639594c0876f167c436436d8d164a421b2c3d717790c6607e8f4c86034e74ae342ff8bca1af433a42c980b60b2418c831d13b10b269a1805a84ef03d4950424b812e09da0f5c1611cf1070e02d8a21119e2e3451541079e7223aa073c4c3020d035636586d10da61e52069c72d274250e445140bd817a035406982d307ed034e2f280290032034c1b6893707c6039c0f58675074e059c4838153038507ae02d827d04fe0eda069c75901be034a073c30100b609ec13e827f0591034e1bf83e501a6092c39681eb060209ec13f875900b609f407382c9a4d60cec83182fb20a9039eaeb87dd10b6092c396847301ce1b8a0e1c05b04fa09fc8038ffd05f63fe2069c3e506021cb41bf875905920e741d3891101a60c8c43b89150fba075c42d892318d615dc2bc81c28593016c2f2827d04fe19d41dc8930838709fc1e683cb05921c141138b31124d034e12a8251113e034c46b40e7816609fc36586d3079a26d44d880d71d6e22cc4dc8ca1135502f606a80bd04fe27843ac81c306ca269c0eb83cb01ce0b244e881b91312167426484db017a246402d802904fa00641de83a711d6059c12381531a2e401c17f8ff889b70b4c1de44c98afa037c48c44a584fa12921b2c0bd04fa0d944c483bd094b0e7419443bd817a278402d85e504fa09fc4ee8675077319b41dbd16322060bec895436586460c0602d827d04fe447c89b82fb21e50b4e3129552838702f41de80bd13c20b241f4891881ab035405e894681ab070c05e805b07f60be413e827f12c6250c1db872d01aa172445390e71cda444c89b80e304aa0b4c18083b90fc61f6c11294f902d20d9433b837d127d0fd65ca89d504a623aa1dec36d2615070e0e18962877700f470f41c3817a09fc1e581cb0386251c1f3890a838702f413f83cb0396075c4a3895312161cb412581ea81ff09f407f40e784fa09fc1e683cb0e1e57d205ec0d504fe02f4073805b05f209ec01383bc817b0eec05e81c307ea266c39488af00b624441248759261202cc1028996817b02f42f2827b24ca104433a40bd83860e841d185e50cea016c17c802904f6009c13f8019017a22440b380e7077b037ca9c40bd83860eec1d083a30bca19d41de805b017a0c7413f84a501ce132433691628993526c4df44a5805209ec00c816709b619b46bf89311206054c7f540bd805209fc00c80bd119e1be433688b309b6039c0b343bd9196016c071827f11fe28ac1278c491372075c07383cb142624ac0dc859d0afa0fa468b43bb83860fd446989a307760e841de8a3087770eec1fbc5e504f65a5a1fac27d072a0ddc1ba8707045210721dec907077628d41c59309144a130cace43bb8746104210dc0e111ad07b612f945283874c244ab805b114e256c4b1831d04ae18cc26181c31286494c485825f196e15dc2bc8953039a55b20e1c4c300b609fc073930d2842242a07fc3990651038613e8696817b09fc1ef83e91166039c451405b83da038413f827d00b60c3c11994f10e220f4c4da87172d46265c11580bd13aa255ca658a251892288205ec3bd03da016c07f80e113d659244638255017a2872070c05b04fa09fcaa780e100b6070c10d894707aa0fdc1dbc94307b6258a0e1c21b0386251c070c05b0436038425d94f10e12524442583b712850d8693681668387096410d80e10976016ca78862f0386322c4ad41c3880a070a10dc3bb04b2086c02d80e1097653c43178361063e322c1dec0e107aa123c3ac436180b653c4388827f04fa0c3c11983d307761014070836104b2234c25d848b090252c42b988c284ef09ec13e82768777086c39a805b01c212ec13d827d29e21c5cb5183bb116e262412b84a506fe0ef447580972cbe0b1c4ee861908aa3b3491189cc877b038425d805b29e21c5cb51898906fe09fc13e830f047207b413d8187075a1894163807308ae57dca13850c8777016ca7887172d4609fc13e830f04561c2407084bb25ce5024a65837f07760ef445743bb84fe09f402d830f045653c438494cb28121c4411983d30e2e5a8c10d82570776))) (q (ReplayFast.packedGroup 6 0xc741c181d7082604d425d92cf01d9075e13d81c5a2ae41b419d91348143016c2f280a10592075c18e81c512b5075e16485e5114e071633a815587460b4a09ac963114e256c013813509ba251a09ac0bd18a60fc41f58957038a242a050c0a10237009c13d84cd023341dca9a91688047096c9e781610045028625d85e50142157433a40a181da12ec01385e5014219d405e83d504f609f431284a50496554c163899b11fe0dfc1d1807302d627642e2946718ed02860768003017a0f5402d83fb04f609c413e86330232554c163837f00e6025c08d84a507460fd40e680e30986227447d899713aa05ac39b93a128fe22143ef87e305161dfc3b78225032a044c050813502a605543a541cd8976009c05e83d5118e227c45788b702d6171429e9467117d046e2f2867482331794312867481db256c45384c312ad02d679e80b51e9d034e8719053067643ba015d11d20be0cec887402781a600ac01384bb0bca00a400c89ef097e2874a0f85910aba099c33a8f9c81ab15f405e83d5285d034e465802b804e12ec24f802b1176234c02d86330e5206dc16481b704fe507cafc854711461c1411380ed07a622ca015c05b0c66000c25d831d098227dc394802b036e2722015c0bd07aa4e843ed89f7005615744f9402b84fa09fcafc85470e0e1c14113822906fa0f4c4c696271355009e02d80d3004e035401581178e6a202442e81ba8057034c01580d513ee009c12b805b063a1cd42cd863327623a5408b8cb716a6154c2aa843d00b60c7431983fb04fa1d44325947b10ca19dc28c8e3f02d20d9c1be8514822f0354069802b004e016c39a811710ca06ea08bc05b13ee095c071831d0ede045c08c80310e6a210c2dd945b0b360fec9d88e95013e046c28d822503c2160c3b288368237038c18e8633037621749789307060a388c40d92d481ab234c015c0d3004e016c31980bd07aa00ac06a831b04b2322a06ac8b70236228c18195c9116500ae01380d30056095c39a805b040a038c18e86330c9621943b7811900622174978880d196e15fc05e83d529622d4c0e680d4838b57244a140d5817a24741f889c88057016c12480d2804f016c0698633017a0f540eb831d004e00ac9d189d48057009c02d81d701a60c7406a8633017a0f542ca93a31231009e06a80bd0056009c1f8891c805702f41f88926804f016c06981d701aa0be4b6c802700420404a11805b0c6602f449b872907d6181449b89150da61cfc13685a30b420ff405e83d500b60fec2f28029004e248c36e81d9038a1c8c121867702d258940158911049e086a0ebc0d501a6228c469811b059222dc394805b0c662e4405e83d504fa102ca51837f0702227c79c88ae81ab016c069863301aa075c45d88c711661684469872904420b2407642218e52016c319826d044221cc20788af1892233ca6588a6881f09f46d780e101fe22fc44f88cf0a7e19e41c89596844309f43e794f928760c8c4578daf01fe22fc33c88ce81db06f402d80ed0b4202f41ea827d044222dc20787e30fb638fc97894f902d20c1433b836706fa22ba2c7c61f2a1601f226ec05b04930c7426e41d781a603540eb824927fa27aa124c05b063a0924512896309d7076c2f2802900325094b348167120e19d439c42498b42092402d831d0c660fec13e872909d6163c0de86d30f4a1d44a59947b10ca19dc71f816906ce0df44cb47a583b61794014801908425094b34839502ce19d439c88e31892240a39cc27b02a618a6809900306763f9a2c7c1db0bca00a400c89b5284a59a40b388e70cea26fc0a9866d202513ae9fe895686e3059c6d541d781aa076c1f980bc81ab034c05e83d500b60354469831d07d627844fb873706e1035606981d7017a0f541f582c90442035446188b70afa50ba06ac72903ae02f41ea80d50afa27444f4837186e24e8206ac1d7017a0f5427589d513a203540df85910b1e326c13388ea8b1f1ca405e83d527d513ae02d84dd8c6602f41ea93a28607075c461857b037e02f41ea83eb116e234c39c93b319b20d2429441cda8963db41818eb51c46201c400875f0fee09cc29e92d482370fc405e40d381a602f4465811b125607341f882c8839b02f40e683f113b1073650e89ef14621cac05e83d500b62c7c9dc93b527f61f8c2bb857901662034509944b039a119c2b795d309d631da08dc0d3143a137451880bd07aa15fc9da89d907d6046a26ec0bd05920fac518811bab9226e2069c02700b60be401081010b2a5b644f78a3101a60b2421084dd12b60e8c1ca89b9145631244cd40d39462232c49582490b42016c07185a307f61794014802701a60ff4136873f09ba26e436981bd0c0a284c0ec86dd04861c8c0b48677044a046c3ea87270c5228acabe899a89bb0fac05e40d3946224ac05e83d507e627640eb872d01a6284c3ee86d10afa216c373449f89ba127a279c4f302ba1422036c58f019a11e4249406980da01a23ccc6210bcd1e5e2788506834b0e3c12a831f03491e56326820a8f231abc105478f84b64d5c104478d8512184c305877a8de71bcc96d4789a15e0cf4841478781fa00b23c2c4c12b6d1dce3688445088217ec24b886f10624f4a3b8c07100590f261e483f28ec72e745768bb71e6e2eea095c6d10af2213441d812a8eb3182c13e85de8eab00cc70647478c1a) (q (ReplayFast.packedGroup 6 0x53543f587491aee16cc2a88932841715dc11b822f041616cc1648da70d2624ca164c5a30b4a39d46d081e5021629a4530857914c50a3611e827b057608bc15e8e45035e1c2c20f8577046e083404d87130b461694578828b079e213a145cd73031a3b1a141cd6b25e63a4213dc28328ba09ea141ce4504f715dc2d385a52a0a2062138cee12a6a382a136ceb31afa062c6e942598c46179a12ac18d031e35ba128c0590ef654cc979424b8fea388a124c0850059089674b85131d2508866d8833b1b2508166ff854d1c0d080e02a843883bb0cec6f741d79c163b8474d8f0d099e3bfa0b6c16d01d1073674d83391c15070e0e18dd91b6a0cec6e041c39b1a3a8419c8e1882ab143c6d68506826b31043368c3e823717a42f68e18820f20343e540ffaaae2bac1ed8aec81fb195438140ed802a007405580990356368a073c04528e9038612981530afe4cd464d40d581aa2d5429d8b4c81ab14f43a640d38c5a10a424e40a181f203f432d40778d3a10cc3f787eb10d21d2492c4027a5de0df2010ce21006a1e6c3d0879d25121d743a4953706b6163a00cc021114e01dc01088cb004e233c397827b04fa034c00c88b701420b1c03980d5012e0eb206ac37f017a0f5413e8daf073622fc073889e8143008446580d300ee0dfc05e83d5004e233c00c88b700b618cc30c849880330e541d088af11a60284014827b0032312433688b320fe25141b840d380ee008401388cf017a0b241ca88af07d6234c62488b280ef008401388cf0142016c13e827f114e5a7404b889f0722075c76f82c90a82108446340278042028413e8027113e01dc19488af0706075c1648155114d01de01088a706fe0e8c312802111960b2405e83d5116e4eb43ef877f004e227c12884a5115e05ac13d827d058e01cc0ca81531146533c0e6811a804f008405093691cde22bc16480ff03ae0e9c453402184fa00841128027133e01dc79c839b12bd01de13e8021044a009c4cf8daf00ee257c1ca84212aa6175c30c81c280ef0084013827d044a267c6d78a07120605b41278259014202f41ea89dd071a10243ef877f00ee17140ca85d7029e02d62c8850e804f09641128021014209f407080d501da009c6d783ac804f035412c80a1004e02f4014827b04fe00640698107016a04d483f906b067a3f9c0b3820304420434125410781a60284112825901c203b41bf80d50042009c05e83d500e6041c4ec8a030e66039a083c05b01c61cbc0838249277a134c4e685d713aa128c8a041078e5e179401484c303ba041c4ea41dd817a0f5407389ff0bca00a4083ceb709fa34b2073c53f218d034e050822504b20384076837f01ce035402d80e3004e02f41ea83fb04f609f447f88eb11e618cc39782550812167c33c87db109a034c1638073277a09b475b88f70da2241a069c0a101a60b0405a805503b903b60eb838f0722041a073c0d501c2096401080a10766236c1c881d681ab038412c802704fa03546d781771e720df41cd87070cb202f41ea8947129e255c07685c881ab0384050825901a6008406a8097016a015410240e184b2089402d80e30142009c1fd80bd04fa0fc41f582710e5e0a0c33689a3138a24dc6298daf01c206f45128a0b01ce241a141c02904f600648a2907f065a36ac0eb816701c20e8449f4271817a0fc4014827b0032266c51880e10cda059c6fa4259844a008405e805b05920c744cd895b145603841ca83f111fe1084518892b17d62872112c021017a016c1128259063a28ac1f58a31189226e212cc22500420284013827b04b203fc0eb83a112be26f4138907f20fa1a7483c427181fe075c138833b1b5606a4266846484e345148a1869d228103fe069827b01fd09660108259070a0e0c481425980420d6c05081d7075e089405e802704960fc412c426d91fe130c47d4259844a0284014801902ce096425d892b098606dc4934259817a1ce447f84c307d623ec27587a511cd092e266824984f644fc8c1833b20ed08961ad802101420b241128b23075a075a112c0a100420d6c16480d500b6034c1458097040a02d2110c27b04373e1c7d1833b1f6508160c382c903bb0284069827b03ba537c83841dd806a01f43af87f31b0e044e8b9833b227103561d5927703ad0086010824b01a903fe1ae9145068e41aa06ac0ff0042035425d92d101d903564a384dd12b5034e13d827d01a5008601080ff0592046a010c27b04fa008400c8027014203fc164820501321894162837f094a01cc02d80e3017a0f541fd84bb00060354127821b133627640b584090b8a1f7c3f1877f0ede08941f681950226525c0ee8c77299e24aa10dc0ff0986086c72589d48437130c02d8633004e03fc16480190042028410280d5049e09ec13e80990c4a0b141bf84a500e6038c05e83d50e6e4e8444287df0fc61dfc3b7811304361a4c02d827b299e265c0b5828d032a053c01c8f05290e067a10dc0290032059c39c8e4b124d035647f88eb0986095447d873b25b23adc46b890701aa23da102c27b04fa02d403b88db0c4a0b1a03bc0bd005209ec13f801900ee04d483f905f20d60cf47f381670406076c7c38c672a5e41c209ac13503c354d48b9413580ee0cec1a885f1221e400c0b3820303b63e8c3cf8282816b09ec05a40ff82aa39bc07f80a1017a016c4ad893f11b6) (ReplayFast.packedGroup 6 0xd403e44098ebe1fcc6c3832d1d210f6e7058df7109235a46b1439385020d1c18d4371851a001405280011d2604a45eb428d800a02942bb85a70b4a206400f82351b9a0cbc74942358b4e16a41824005814a001411a8dcb065e3a4211ac2350b4e15dc2d28005103204cc052828d1b82063c02087e7068a0d043f98deb1d1a1de4177815703ca364a146c2350b4e15dc2d280051032007c11e80010e320de4052832f065a36d41468f031b7235a46af428d8c160e4a11ac005014a3a6c1978dd2800b00140528503046a3a6c1988f1a846b00146d685dd0e32000438585030d8602941468235062f0c5c19883471bd50c5e12a8ea0851b0a3421e848f08bd0a361b8828d000a00042818147014a15dc11e822f046e124c18b845b084a00f40da87f30ebe36742048d8305e2083c1988347265237aa1b8c0050a06029474883311dd90c5e6d883311b250a36002871900021c2c28186c3047a0de421e80a5045e120422f92e71646025c93b425586620cb470c4235857e189a002c0a5000215dc284812904e2000411e871906f215dc28480a5000a00040948235085e09547038df71bd6358c59a803708d5095612a832d1d2d095612a8e911aee2cd40c98057006a54c440e42558086361c3f487f3102e1d7c59a8d9d1ad508d671d8ddd1c62361c71287e9102e2cd2094c23d0e1608bc38c85c7289e189415f837b036a559a002c43d000a4b540948429044a3b741ae82930f521fc46c384251c0e0bcc6d2412985123b8474d835d025210cc11a87e882533b840008719047a0dec2bb85090e3a0904385822f0be6382c17385c725ce5c4c18b8a811cf900163a287e9000a3b846c384251c160bcc6d440058e8a1fa43fc874f087a04a41128e911d2e10cc21a85cd000a139a094c7fd0eae0d7414940a58002090411e822f046e3acc0948e8b051a38a405282c91d5d0296000828d1c5204a412a8ea70a063ae42f784330fd21fcc3a2876906e23ab46ea8eab199e02947288d951e0239a21b8c0011d4e09542818eb90bde10cc3f492890e321c2c3618129051a38a402e8237048208f41178eb30b46169c22d81b51ade2d74825953b063a39a2146c0011d1608f438c8379025209547538237048208bc759870b085e35bc01b84350fd2205c59a8eaf0a061b0c75c936105660772094c0011d1600047538ea9051a11646b784551d5a182497e805309123aac01b84350fd2205c12a81291d5e140c75c85ef2afe39a212ac0010aee169c2d285a91032007c12a8ea9060b1824229425580023a9c11e8dc50fce1fcc3af87e90e8a15dc38c83790b4e169440c8025008216a412a845b085e3ab45608e291baa09ce2448eaa84ab000411b8241047a08bc759825504e635ba164c51308525454a83426d8002090411e822f046e3acc7058155865a3a6a064c241047a08bc11b826c8003000414480c902a909ee023816682ab102c0aa420b860a3b3c1998ea082ab055413d820b1bed09ee0aa85771bee143c102d45d1c890556000857702aa143ca8c8e19040a37ac19b8df2840b00042bb81550a1e546410282f50591081600085770a1e546470c85ef08661fcc3b48de706e20bd417583db1b12378422d803d2a4a042c6b1415582aa000413e87210e261c2c3c686610bcd055600082890aee141c064c77b0d7a0adc9b040018192055402c8001040a1a4c13d80eb0846215c3f88d870d2909ee102869302aa01642d9827b1bee10de2f594dc86cf15e45c040218bda015401042058192055472685771265075e2bb85a70b4a16a440c802508f905562bb815501921af44994155819209ec28181550912075c13d80c90d7a140c1b881550912123c102848f0e3a090438585a3045e0bd418a841f2a6a3b6473a85ad104508162d185a51c16081470183670b5a3a0c5698b630352358c0888de68853144c96a4413803e375a207d5351db905561b883db08b60a3406485a70a0609ec2d2848102aa37ec6c48e07040a382c6b18de70a26042c5644155851a09e4a3881552a6a3b5c04f8da082ab0324281953502a90f6e14685770b4a16a4560845f002a00741608cac851b15dc2d285a90c12115497e801d158109e6a9a8ed282ab38c476b8e911dba017413c412f8b46169c61840c98aee09041179303051a1364096812f0192020428381550bca1bea1b8c241045e3022182c33b069a3a32181c10d086d0a36981828d04f615dc38e82410b4a16a418a83050582116c02381a90132007456083030e1608bc1b88bf0860b0c1413d83db091e0c0c2048057081638646fb8d890bde55aa205c40b06760b4a205d5351d2110266b183f59ad60cec6c143db860a10f422f430386063a1a1b8c2f5083d0d9e2d185a50b522b5c6a0430584f60c1472d8ef8860b09ec18d8367060a37da1b3c28d04f617bca9a860908aa380c22c8d6325fa014cabf8de686370b4c70c430586763a42169d5351dd90b261828e18851b09ec02c811b051a0b4c16483059b1235e400342c9a9e60b246d042d384f60a3416983039bce0cec73242d38002016413d848f023616cc176848905a6190c30e885310ae4a5c3f884331cb2139476b42d39db254d470142c986a2001a146c05902363864a798eec84f709ec10582bd1c8a4c0a105c27b057a026c722805905760a34117824105de049c2bb820b1aee)))) (q (q (ReplayFast.packedGroup 6 0xcc002834d1bd5013600082e509fe14040e14033800a0004172807d006613fc750403380fa01540028ea11d2e3a3470d8d6b009a01643bd8e910b66015410280051b8200cc2f592f31b663992026c055040a00146e08033027210ac15e82871d22004c02682351b263a4c0f1805701360b9c727409b93ca1d841dd407d80aa08140028e8d069e370202ac005014a3a2a002c0a500020b940028337066a0ccc03e80550a0a371203ecdd91c3204a4722405581d61af41ea823d0e1608bc02a945d1c360af40644055800204dc1724005814a001419e809b1d4611fc7678e1b1ae600cc08d80590ef60154145807d0ebe1fcc9798ebc8237053c35e82bd1c3608f4385822f019306bc2d7409b800a0ce4052811b000a0ce40a7800105ca026c02c82f1038613fc3bd81cd1c0e0b240648d6300aa1d543af87f325e637da064cdfb0b6613846fb85dd008217ac21d86750fd61a4c42a409b85e20ce40a7800105ca070c27f81cd1c0e37dc0648d89013611646fd8b350e9e1fbc212409b9b121af40a78241047a168c2d3822f1ac606bc0c68de7024e042c003ca4b148e14ec5274005814a00140038dc5013636d4a9a8dca8137374438e8241045e3c0c15e82e31abe0bbc0f392a51b7636146de812705f6042c5354007814a026c003811b85e237ba003c0a500020b942828007013604a4103850128ba381c70580c91b1205546fb85ef007a062c11a811b1bf5062e00987aa82ab51746c4800105ca140470381870352358c0188df71ec61fa43f988170ebe2cd44248dfb00aa115403c810d1c0504a675c945d1c31046e76d8b3481370cec00082e50a0a0b4a003c00105ca14140528e45000e077475c4007800e0004172850501360884064c00109220b9204dce45000e3624705870b00020b9428287190d82391470c80590236168c2d38de70136358c0d4848d1c06190c5ae409b8b661a7430f88570fe23d8c6fb4005814a3a8c6e38005041637cca2e809a800b00146e340a58192399406480a500020b9419785051b790326385822f06fe4b9c09481551e06090411e871903ae06b4101820d024e0de40c58dd31abe3614064819302160e0451f418b847a0dfc38c837902520554781832f02ae35ac085818b147e0e04521420d82520bbc6e3832f1d19080e0eb834106563702064cd5f045e08f41bf81ad0e164b9c12085a30b4e3614093810b156e2acc521853d0191075e00280a582520554781837f048208f4385822f0e32075c144837b014a171c973820306620d0c74682ef024e364c7328d6b021618945dc420382520bc4767832b1d4102961bf8719047a075c144837b02520554781870b045e06b4101820d014a2bf41c092e716010836094834906860bc46e34203845e08f409481551e060dfc0d6871903ae0a241bd870b25ce189459141d7825205540eb834906620d0c0f3944f1c49079e38e82411b72371c159860b05c60a1c95280130551075e09481550e3a0904724944f0566182c6ec82870682004c76784a105510556094809b06920d040aa877b05e23b3a0aac37f0e3208f4144837b02523914385822f03621b1cab341378a0a36d2094c129026e0d141968dc0826f04a46da832f1bd504a618b8005800214141724001847a168c2d387190002001409481551c8a080c09b877b05120dec0eb83830722329c658853d04d9075e0aa8001000a39146f795351d4d04de2bb8507000a0554722813704aa053c0038129030e00040a392651fbe364a09bc00502aa391400081371bdd05560aa80051ba204a40c7832f1d3505560028dd100023a2c0aa83391bdd055617880011d460cd4745412980020554094800500b2075c2f6803f258e3a9a0ebc155000200140eb81291ba2001c2818d951d4e3abc74584cf04e505560028059025216cc0aa86a5065a3a44021948683af075c1c9812883af04a400081379d720cec7454129825209446bb80050506026c72282510aee0a340f380b303ca00e409b87752512083422b81d709250836002877b00023a9c769829306ba3a420f3c001000a0a343bd82890506026c72282510aee1c74120870b045e08dc7538da105de10741068ebd1cea0c540f392b9080e025c576428d800a0a0c04d825100023a9c1a48eec850737dc128c2830082001404d80590bd6094421941579d1a0bbc6c9413782ae04cc09b8139198a3a5a141c00500b217ac21d87eb0e920a0c14683710712520c74d438980023a2a1b8c005013601642f5843b0fe61de4000813702ae0cbc19a81e51d460bbc6ca428d800a39142bb877b0a1d0a0e00280590bd610ec128c0011bde1fac3a4800500b20944a418e0a84a300046f787eb0e92001402c85b30ef6386434f933682530014094809b050637dc01b82508507001402c828d0b6600d42f682510506015403e875f10b2109c0aa42838ef60d1c7764251800a016414685b304a24bcc6d394df0fe61a7c141428d800a01640008ea725e600dca6f87f32b163972141d58b1b9d080e00280011af504a60028059000204a47538e8b0bd604dc1c481e503ce0ce46ca8ea305de37ba094c073000a0164094875f0fe60cbc1414129806601f42e98202814b3ae46ec818b1b05001600080a5000a0a341b88459046a014c09483db0812102c0218423065a35aa211ce2704d9102e7708d770326) (q (ReplayFast.packedGroup 6 0x3b42342c509029220620a6c35d27b6053233ccbb1252919de8ef95352135138e27180ea8607053c181451787c2145a338c27d0e1e129409c42d385a6179a331c2531d9919662c5931286d719ec3e4887506d60cdc355413b817204ea329c72d0dc650aca5140bb813a02ea326c615204a4d22325c0bd041e084402386ae8c8f08c40588634817700f405d84248c5b18d41be461b8bd6543430d461d8d420322309cb0918360e1c5fe45a78b4e306a302cc33161e14f462041e383c655442f345ff80823dea2fdcfc10bce138634684e08227044c83845f3a222453c872914d0146452a2f4c11b0292142a2f2c0ad0dda11f22ecd05b218a028c86545d78a82544a051c62d0146125c6e18dd480ff17bc03f45d396020e3c58645cd81fe2be219ed163067a401a2e4cc49165117160208fe68b6f12941bc45b3894a4ffa2d7c4a506f9073613283fd25ba4c5c0e645458a8a0e4462a45458a8a2c722d4d2851da23c5a2d3cb010a7a305a2d2c6d90f31168e58c95111909166660686d3188110e6305806b0871163e39887271a99160e27283d28adb0e1457441cd8c1607322aec1d703ba142a2abc50f0a0e051c02542a9855203aa193c3270afe15e45e945558e2e1c2436145538c1255422a8c6ad0d8115161c28b108a872da40a98bd88a53075c33a451b82a65bfa28cc4772541145601281008a271c3c1be44eb894a03aa273c70f06f1133e07d84ce89cb1b642f344e385be1a342f3428d9d920a34b2690dc89c3113430b448d992e123468244dd8916143a0c2c667029213b40c244d38806083497c44cf8cb606ba263d2f908c505360ee814c894b1a3c34585e68947299c5568adb125e2b8a003d129000d080e0fa820289431bb42b9405b85f2016c31c85df07d9127e35a86bb01d512760a6852a86d30da433a449982163e5a211cae315b60ef453341ad835a07f40fa8422891b0e2c5a2447f814e0402104c25b041111ae6b88e5318fe3b2a234c419083608aca21444594ca2aac56c851715c111067e4810f02163daa21cc2ab0d5e18d406444278b5a131c3f6843488470614064441d85f63b52207d0251c55102e28892d4881317aca8e440784d204b21fad6990d2d0c0e18185d887b7017cb0343bb868a0d2483f43938df211f21c4c62b25810dc6376857086bb08b411f812c86a71be42b6431b9b6e57f468743179e060fcca9c430386a236aa177c03b2a810b9638d870d0d8501e62ef807885a74b8c23e42a98df201f2149c1d300590a36764835106724712141c28305170d14196901c850740a419c919484f343440f28f9284e70cfc196913684e30524016417b82f60532136c40102ee032212ac5b70f123faa128c4c50ddd090e29d854116b101ae03580670191090625e8a4a806f00dc181423d8bd24a1a11bd4d302f613f211ac047040908be30081651e39089606486af0409088634286c6843b1a44996406988ae14da000c00100d10866000947481cf0004073420d80021d1a076c00101d9082e0008794840b0004ab7401b8002006a062c0010189080e0008b4e83cf000410c41e380021eea0eec0012a91075e000951a839b000492e41c3800241220d6c001292505260008148831b00043264157800251da0aac00126a104f600092928277000430941398002225a09bc00125f504be00092ae82530004323412780024ab208dc001253103ae00087228193000412140a584ba1a6203ec0012a92555203cc6ad0d85016600081f32add015e2ee866306fa4e0c9f14055a5923752026c06305724f7201ac4c3184900ce0df8528801b122c22f400588be1824313400180020bc40194001819200146f5800d006600d400082e5040e062c026823504f1013608d8271001a00d4052870b0b46169c38c80590d8210e4a0a8c30801b013403e840f00ae09c4026811b006a01f407580a50a1600cc002800105ca053c10381271ad6144c02194c30fd2205c32984e7001a11142d98059088204f427187ef105a21a43f9875f085217cc01983d500aa001403c819102520adc6aa81370d2604ba09bc4450bfe17ec0008599026d04a622285ff0bf600042cc8d53025204de2a186710da21cac4268773043904a62d185a7262901e628985a30b4e2d6c5778079266212fc34d8528824f02940028ea080af01f408d87450fd2361c3fe87a3014a3bb46bb85f11bbd00d608d8127087a061c138804d014a00142cc8ea11bd6355474b83f51d220894329803500ae3d8c3f487f30fde1d1440b875f105a111422084e709c601e499885450bf617fc072813b027a095c25f869b0f72155c9a341278236061c052812702523bb46c194df1b9d04a62f881872a6a35dc7238468824f046c0c380a51c3237dc6b18e991091046e08d80a503860134052803300aa001400082e5040e011c0d4816702663a846f58e971d22194c2f88d668237013405280051d4237ac74d8e91044a010c22c84e100b217d434e94868193070c052c669000a029401983d502360d4c3e0888701920004172850500aa090411e85a3045e16946f58e9b02ae386c17781af1ad63994093818d021629445248a4b0da21cac372411baa6a03ae0028e9080fb00146f54033806611fc03e80c980020b9428280051b8101f603e8033063501f603e8ebd00fa00cca9a8df281371a7462c8f6280fb) (ReplayFast.packedGroup 6 0x460c19d913e8147193419d90ef01464472326d0e30146443a309d177067644ea2c9c27707b6067c04480812d1a11bca13970705de31b42c985f387ea1a5caa782db0ce614322c9c19f2d1a0f6c237942718da09dc1ed85f30d0e1acc2c945f385de067c72f827707b6188423797072d1a0d741be85930d7204a22c9c27708de3c0c17783a90b26178617592648b2717cc3ab8347065a4512237c45904ef0bbc1ed869304ee45b47d790ed2ac6462213bc45d2752124c1ed819f2d1a09dc2c980f508920fb494d8407075216742ef42778926067c1ed806504ee0bbc1ae85e12a5611bc39e92ff041a0fac32c446f84ee17842498577020619341d486c50cd2169c3028119070e45548a48fa508de1d821c3cb2b070e12f4309464dad1a0df22f0c4932d1a385c27f86c507da1b0472f873d043a0ea213bc71704ee405a177c19f0c9a0134079812d04ba4e2c3058f030bc20f6cb838103011219c439993bb0eb24fc41758c670e9e1e7c21d87f30ed21f7417795411f0d0bbe1778fb3069a3eda3eed075227a0cec8be47338c16018c13e91310bc6177c286414dad1a4eec05b82db029a1afc1b6464d88ba178613e806f25521932258c14704f50f6e9d4819f07b601242f0845d09625a3431386070e66534c1d785d905d6157a399d68d076619dc1bd95c0896312c422e46f1aa6a48d22f0d3610e420f6e9d4819f02060f6c83c916d1f5e45ec6c3948d05dd0f6e1ed8459033e12c6b4686272aa230c21edc19f07b62e64b4684b1080e03bc9c5968d011213266188103043a0ebc2af956505d61c1c82b87330cea11cc4af44b1876630c478c905710fe19d48a490e522aa11cc3cf956087b711740cf927d00de18549c592a91a2a54aa02ad17f20f245b48ba917b21da01546c3419f99824ea4378804908ba006425886210bbe12c49d486f100921f7424987cf0fbe1cf4264849509660f6c1158099083e00bc1758f0b033e3c2421a87e90fe61d143b484432a6a178477e9050848329341208a448fbf2fc495484c88fbb124c3e793a90de2012422e84b10c42006402692a90bbe132601a8f0a89634ea4378804908ba005c00c80730f8a124c31386970f9e4d8430384b10fba413c29b82390f4613243d247dd8f8a1f6e33a85d4816b1f1433a80b48fb3005ca0f827a8de3330424987cf0de241dc8058339227d1bc6378845d00321f6431085df09261f3c0f147d9ace612c401a47cf802e165c13d46f182321bc40328099008e006401a844906051d361f184c3097a578c55846f1823200d4223874c8c53054c27443038bbe078e181862880871bc40f1403f808600fa275c40109d5132601a84c90f9d1e7e021879e8e9701243a547d788b21a223eace85013117fe01e85fe807f00ec01f8f7e8fa31c3c38286c08e031c04a8f47cf97fe30f4a558b0a8f975a34a7492fe8f8f4b2422147018e022d5a3e2c5dd0c4d13c62788352870f2c0c5fc838718291d962bf8c3a82471d9409147978b161e5c2f347bb802a005c3758bf08f735064afb8bfa8dcb181437285a68e671ccc62d47b789861304663447388e62e2c8aa869d22ad132677186cd099229b418e8be48f63299422283e115551eb694293590bcd1eae5e28a65097e2f623d4cb85188a30f428b8c0e8f4b40dc6214035ab7200d49c04785985e311461e962f161500d6adc878500691e8e32a83148f433ea401c90088f3f00f47c345618ace1584249479da8d602da3cac2a10bcd1e3625286a6867b0cf489b4017802e4d2a3c4c06f0c2a0c023bdc77b06960ccc811477ba3520ce481a4775a10a3fb419a90a28ee7404483e833922851d76098928f1c450c862f6832082af1d740fa81568edf387c060809f222d1dae6d78c30864f16ac19341cd809a07320b6c53d02d9178e07785e28ce31d942f3458d8e0e19c208bc4c3022d13ce2c684f28e0700f440146d7a9e21c0a324c7650c91163e397858e82eb13049d8408382ea020a0e8c6d703a11d96b2480188a4b023c0438095003200b209dc2890275088e072822289f31504292429189f2509a13ac27505210676129819c8ec317acabb475f87c249ea3adc25b28190d46802906d06a2455a2ecc75b2a6a1762100c4850726170a0fcc20103f2039a3aec27b028a055a00ac015261d1d6e8979233220e48bc05192348bb341a42ec90ce8eaf41cc83a905320ee028c82f40eda01241c419c9138814f029c0764755a14640ac19c919c892f48bc91a9201092e48ca3a7d16922ca45648b384979762125c5d9474d98622e623a5c099003a1bbc6184739a26a401419c906c87c70f8c1f287388b6f0d3419b908e86eb16dc13e83748e8f00b407885e28e7f4264a9a91dc8e730fa45db43e397ba0f8c6834737a2663de492b9243221a31fc8c5451b95aa2d146838bb719fa146c68246a7acf21a9a171c2e32db917265b58b370b922db2246c76b09191cce61886ef0a6a113c3ad472783a60f4a391cc1f17ee30146248c208e43012422e471d82f2488c38d81e2839f073c1e5471997fa310461f8c4918191c4e1d183f28e172f74376cb9f18922eaa372c72d16251b8e787903121520ce48d246d98e5a55d443b46c3990e31446428c4918b91a7e62083e917051a6e0de866a8d331d0c33a436586ca539234ace2b058d1a463008534815702ac170468f8052))) (q (ReplayFast.packedGroup 6 0x8ac11c818d0aa61f6a05ac45d00ca00a402a8089095a101c04c8047002e111c23a8e2e811300a41fe805700aa028c9ed946f2aca09a4203870502aa03bc05a89bd011211f407882e30df6162c2e140b58052028c02b93a9080e03bc02a938b0abe0f6ca37968d020606dc04484c918b5028e01481b7006900a605a80a300ae00a402481230d12117434b87090c6e01e43e2402980aa4ea405a80a301ea5a349e2835d27b63bec12e84d5092a040c02b821d070e121421382e50c420bf413d80290bbd0b9607a93c508ba11245cc8c6d05c9109e8a8914922a61e7c21343878d8a15543eb421d81c245448a4879f090a109c8a940a3814602d410e804908ba0384310812300aa0c5e24282e58bbe029210ec0a3009211747818123016a015c02a821d0c4212142ef8123014b143c052819e843b5a3431393612ce6154c72f8677168212149ea40a3816a08747ad810300ae015417280a285fb0bf483c834520190bf63108c6d0bbd0b96b4680570ece0e1a10ec0b50206015c02a80e1014745448a48fa5007a4ea48368d870fe61fbc3b488350146549488840a396ae12142a591530b5a16040f480a2816b02d402b821d00324ea424a80c508b2527402682fd01c218842ef93a9092a031422c949d009a0bf40708017002a00641728555096e08cc115818d02790bf68a4906d229643943e38d86843b015405a848508ea005c22e8065088e02640238818816b087402a8485006a1f642df873b016908769d4805700aa117403280490132011c24280350b7e1cec070893306a10316024949d17e1015e02b83fd00aa031410e8269080e03bc17e80492d1a4f6c77d831708b90bf602a8057043a031439e8269083e101c07783fd05f90f6e1f5951e87275a640eb42fdad1a4f6c77d808102060bf418bc6bd0c42504c23e81370b16159c28342fda7521a4c22e901708fa4dc4175952b0bea09dc83891711f52315c88a42778f3e54d4a43907c843b015c06281b7043a012402a827700be117435e8d02843b4ea402b80c5006a087435e845900be078a10ec03507b6031602b83af018a0874b46938b062e1c8210ec0c50092015c02a82fd043a017c24296ca86df0fc40f642fd8e42031213bc05700aa00d424282fc818b0ebc02b80c508b209dcb46938b062f0134a69862685c7162c9ef427780ae0ebc82787c5002e087402f87da843b005c00a8057137a0ff402a847d041a09ec3e7825f03da082e0fa820a841b1f1433a8d0282af03d4203405f802e0ff4023827b0132097c02f8157096e1c249ba40c5875e015c062845d036e111c618916d27522e5a062c1b7006a4e2c22e968d00de087427d405787660ea43438055018a116402b968d0b3a0c5a02bc0c508b20ea41d986bd1e06015400c8015041a0e4ca4e8799002a006402b81e2818b1c84062420d809200545f8949d0725031624b968d076603141d4859d08de031424b83b307da1a241d486870fa25a349ed968106fa01bc13b81e305c64fcc33c833c818b0ecc24b8f5b07525a342ce80890102040c1bf840100aa164c3348e1b0d7613dc01280ef08f202bc0628c5b04f6161c2d385df1032181422e820d0aee0f94365836e8b0f509c22686fc89ef1174b46859d01120204016805508fa161c27b8e168b270ea41d984972d1a1674044808100aa0fb42e9802d015e4eec10e85928ba70ea41d984972d1a05f42c9c45d0b0f4dbc27dd4d32a55125e02a83b3002a0e4c1edc01907b611be22e84490bbd0f6e9d4845d00ca026402381e2872700d439d85bf0b0e11f218bc39301120204b4693db0d7a3c0c3438401062e03bc05780c506fa01349dd871107a6479a1ddc45907661af400a801717e2527423e879905de340a1c9d49d009a0df218bc6210d0e00b423e83930f3213ec3334057808e1f3c31a80570a0d0bbe79a827a80831e84020803d1ef909de1d483b32d1a1674044845d00ca01543e8848527b610040cf9681018a03bc37d85c2833f12c4283416fa0b254d4882414da47654d486a413d87763f9c1a39012825b0cdc1a6908881e7079cac3813c81c3174c1c68391183d028e175914680ab0154354819e80ab067c05180f306ba0f6ca3784930aee1cf4134841f07e20fac9c582eb07aa1adc1bf804d0f7a3c0cb4680550092509cb8380730c4218f407586cb0bb2181409687290dce221c444877f0f921e2c0a680e117fa2e0cb668c0c829b2c1457f96d515f9038629e80e116fd04b661e8b0b0a7a329469d8bcd2d9a3342079c0f300aa048c051819f00925c1c1ed8081011217cc05183db033e0154b4680f302463c0c72f812d0f32124c2cb86730bc2022404085e30e8e4fdc18b412d8d6e09aa079c0550246028c781819f00c6013430580f30bce04b4044825d029a44c417b874727ee0fca0a6c14d033e028c02680f3025a097402a8f0300925c1c9dd82eb05b2125ca9a8679215105360cf80a30c16022402a81230bce018cb4683db0092509c2ef814d2262178c286414d809a03cc096825d048a182c04481230bce10bc031861900925c1c1ae93bb059e0b6c16c814d09260db40a7857706fe04dc365816f17621b920b7cb4704ee0f8c0b7427788e22cfc29e8ce881471c8402ac2ef04ee3c0c237805508de09dc78182ef07b6067c2c982690e7a51bc20f86bd05d61d5c3ee86130146) (q (ReplayFast.packedGroup 6 0x5c9af827b24ea212c1d787070c59048e38d870d0d8d003e09e805502460024023800b002e116c5f887bb04f61c5c384805b25b21d2c1d980e1001d04e609c8b08841b2bf41c08b0083cf2c2461e8c41170630d439482470c5104e609c8ae4801f4ea4007400980161364004413995fe572458740098012002c22d801700320154024820d0d8a4c9c94d867303ce46ac39e813904424b9c24583c1044e11ec40c41e7841a002c22d80090d8a19cc94d93a9002e005400c805500924a9c10e85e717e24a6c99381950902122c40c93c727b20fcc0f3421d97e20064827821f284e13fc11c822f254a4fc417581e7820a16220abcfeb2a6a40aa082cbad0dea0fa45a4405f89165b2a007d1f7213655748ef40098016135c00580550092005c22d820d00be4ea4004821d23561aec334837f097601cc240848b1032212c9e38157020a38543c2800f0d9a3b8c320816d05150416082828b0c0a09e43664157801601540248015002e116c106805f27520024245848110324f1c10e86bb0d6a212c00c85df0bea13348d584050cd21a4c1bf84bb00e60be402d86eb03ce0f0401786cb0512055c70a82830c8218fc14583b715fa1ee45fe428b84d230ca141c3210c3642e20abc1050c0a1ca4134827917fa055c61242798a7a0ee45724269985a0ee45bf425d954e297c56895c91595041612e859f04d23534657854315b22f6466e8b6902d60fa408242698a7a2dc41dc8af484bb34ec5e683b91a65087600c8bf10752016c2ef819585420f02004c6730d761ad4334800b08b6390c349837f002a006402a8049097601cc82786ef043e509c1d4802f09fe05a41148239045e107c1ea85df05d617d46278649078218bc007821d0d9a3b8c39a8253032a1df43c087bf10c20d6432285ed0011087661e8b8507723112106c05f0016082e245893280ab002c02a84d90029080e8749139059245aa0c6c04d005105d61d783a907fa1cf420f82350406087c28194ac827b136400540558016136400c801700aa0ff409e804726be09ec04c825f00c206340fa9339083e1c1c39e837d075d055e31883b682ab0e0c600413d8016116c00c848b00be24cc9d480c481130d2c04440c58d2601042ef85f5018a1dca081c13d06a103be9d481e280af015c7f340c5a90e03b2052cf2107e5022619c913680ab002c22b845b00320154044804726be029494d86c5016b0f042ef40a581320ea4343959081130154349800b2752116c00c80890d8a19cc2f385f504ee41c4804834522910226005845707520154245848108b6005c00c808909ba1a1c82788190bbe0f0438895e906f9022600584570752413c02a848b09024ea422d80170032010440c83030a964f1c15080ed05c254e41f9840d0876076c3f487f30fea1da43b78fab1c463e7a02fc4dd0015015600584d7091612049d48457076603848a8914d22923e948a58425013e1fa43f987450ed201549af90e5081630c202ad1490f3e3e948a987772009013630283e50b4d00a6837953522b1003e3b68ee302a6294c18e8b748017031402a800b06fe003c9ed840702ae51bcab280ef0e0a12142e196cb24ea12c2007c00b06fe01549d480c50052006400a8017090a022493a828b219e3fc40c7827915c9002e02a93a9014a012406280290016040c9c58485001e47748f7804d0169003e0628055080e03bc0ab847d0b9612149d4800f018a4e2c0268103014a01240148055016a48b485a8fd1246a441401d805f05f644b41ed87cb05aa30c205ad5351f2643048679059007a10d43f487f30e8a1da421480bf219a076c13c84b11fe1003e0628055090a4e2c08193a90052003c91c90b51fa248dc2f68f5f1aae07a489683db23f9003e242938b02064ea4a9a90d31f2643442f5803d08761fcc3b480bf2a4a07a483383db214d002e9d480c50052005c005909924ea09ec141400b816a002c0628155036e4ea405280490052015491a922d216a3f44882803b00be0be417d912d07b647f400795ee80bf017430187d30ff617c4288923b0d7a30c2005c0c502aa005400c93a9014a01241fe802900aa002c007953521823fc482c90cf0fce1fa43a2844308521254866847d07ea158409b820c801f005c00a80a50092031402a805f04f611f4242836e801703140aa8017002a00649d480a5009200a402a949d08fa12142a581752a6a3e4c8608ff120b2433c868803d04f21f9c3f487f30fde1d143bc8769106a4b540608581001e002a0bac04705de03f20aac42f07324d82062d3a9018903d637890ce818b0554070805508ce00a405280f5018a048c10e40c58c324a9c062838d184229c460e8c150e5205d431888092d6103d60aa80a500520124070869301ea42d48698f93218217aca84803d2a1903d6a9a9239245a3f442f680f482ab00a439f8029014a02d402a820b02a9087631083168417048c3108317077505561d9873e81eb17dc2ed40b58e4202969d480290231028e7718b0a81130ff413d825f04164ce202bc32f20d500a6044802900ae015405181570032005c93a827b090a5b2c39e80798c4201e2051c0890052015c02a80a328de26f49bc848501490226390802900ae02240ab8019016a116407a873d0c424b9c11584b70bbe155207ac029011202d43e2815708b2005c00a801907fa189c34b84b70466) (ReplayFast.packedGroup 6 0xd942ad85f28c270b1c300ce2b08c5179683d953522dd069e0ad816302c2069c201939d099e14ac1578297024e0bdc32d85e50c9e0fca136c74102c206840d383ab0b8e0bdc1f9826d0bfe144cb4584ea8bff01bc231426d82b6058c267852b053e09b40e9865a81e303c4a01455b9502318c64488230cf614ec0b8852d104a207c3e6883b2daa156c7008aa28be7439c7a994df22b1133e187822b047203dc26745858b0a118a2f8d31d0ce917b61fe83ff06c9160662383e9170d138e19d858109c642b482a90af0fd608f63a4823c89df13bc1eb83e51679026e34980bd0bda17d42ef809a8bdb17b485690a31b4e3d022f6d535240a43f40108f668137160425990ad20aa17e404d43658dea2ec41b245bb897a130c55841958bbe0ea430a819484c316ec44782608bd3181429e82688bc73b142f0d2251b4e48021e1c57f0afa34fc67e8d1907862b4a2edd02524f906be02881ae83d7165c0f545d9a372486c19990ce8baf40eca9a8ff08bab09045a884c116d1174e193856a8b9b130c19340378bde00da2e5c00f0cda2b122dbc00f158a11ec336854c8b3f0d9c1be459d81720044a6f95351ac1164e5878b070af22c222c4c58f0e561cd46a8413b827603aa2c3c0f90f0d026e856833b0a9a026c7a04585894e03aa2c0c4ff2a6a0cea0d7c6a1035d07fe25e8a5c804f009c1d5412d825a46820fbc1ff03ee032209dc13b0c790c9633283248aeb3e34a9a8fc48acf40e47bf82d71ffd158e00895351be1157e05886008aa700b4357848101610cee851919d0676481a04ed1fd2a6a429a01bc09d006d15368579535240d0756313860903a9152e85595352405030e0618ad081a303441f283d719c1152686c83332381150e86e9535248504fe25f813e89ff0ccc1a69535236913ee7a483371e7d138e2a4948089ab1b44a3d411d823a13221a5c03d2a59055e1a584e302ad0d2e1a584d48593480487e91fb233a0b248ff44f7807e17fc3ba44e386721366a9a919c89ab0ccca9a901889932f741ef8baa823b0fa41ee811c825b04b48de44bf8b6e437c19991c6896712cc25f8337157912fe8e2833321b912ce91391a5067642a2256c7ab14c613045e144978e1e1c5c38d84e2890f2ca45ad8b6d166e367c5b1447b801e1d341f487aa88df10bc93e845c86570cac19f8de88197032c3c744678df215d2221cd711cd6042c6cb4441a28e3d840858fbc885319b4ac28c20884f3d9c0858fc48827110408781111e51102e7d3915b021a3d4a203c4a527c9032e06c80cb0c564d12202d4490bcd0f9e7b28fc287c337b41998e8887b7472c87b8f6123b242542fc8e21288a4cda1ecca7f14f20ef452943bb9ee6042c7e943b794da29f451d8ea514f10e3e53c8a5314fe145c537438794e229e457d8a7e870319ec2eb436fabc61b8452d43678472191a1aec44d09ca138a1a8c35d06a22d121aec391071a34121a8c38f16d50d1612b824d14710cbe2be8d40864315fc1b3431796c22db429d8b72860729c49d98a7885fb462c8a0833b20f1086606e80508427057405b410981621a843b840ff81fe17345a583d9167901160848044831f4cac0c7821283ab135c22f4179a12a54d48e5404382f2138c021871703aa32ea0fcc21903f10b966178b7f05ca30aa11dc22d047606d2177c22b27290b9639a803283f7499c0f981fb22c5084e8a8821320190b562a6875c85533c9c3c1914e854f2bc486c41218242310a145c4a506f50a0e3058d9884ab12941bb418f8326063c799425180de117a0dfc1bf156908be304845e844317e46d3415582aa2c341c28afc82ab0e440aa421d9d2a30a2106c4cb041906063d382a500de0a9c0c0955084333724854834321b907ee1a3906e83f3426c8ea834d23f107ce933914683cf1a7c0f3417586960cd4844413d87ba0fa4673412597b6299c2618bde824330fc2618a7c823b2cf4670853d19a5039e2d283cc808b011466183e11a19018635d81d700c10296a6c80a481a332fc1ef8d06801f003c0688add0982348a068c4bd09862b1a063cfb906763f5a040c081217502ce36081dd0f31026631e81dc8103491419d91b280c72ecc08480630b9a14fc5df406387ce332a030c6dd093d01662c2825480ab1dec856404582122eea00bc63b2e15005625f80d480174aa46c040098012035c0058009008a104c04c400b801600240598045050e1c52005c0090016035c00c400b80aa002c00a86210bbd0056005937900a9002e00480450016048404c808100121244287400b8012035c00480e7008a086402c805508b2002c004804501320184a1380630432005c0738621002a116c287850b03f2158c27e81d9090e1a04259828703c6031c5f8863d0e7a0aa2063c009008a0b649be408183f6062a00ac0c70029002e00480450102048404c800b001201140908017002a01543e2845904a21752040c009008a039c2f4808104320164004804500aa039c2f48081043200543e284590a1e142c2b1825109f9020604080d081cf08cc08e80e680ab015406b8008823f130c1f1400b8016062a02ac009091e002402287d4801f2b846a684bf1a4d002e02281f303f60862004c00b08b604f4005800f00120154024873d2356087408f8125010205d4a37421d801e002400b884b04f504f600584d9001e00240238019002a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4425825f02ba05940fb92790dab0a5c01640ab86a615bc14c80aa8d9b118c283852f26dd1ace26d883e8d5f30c423185070a5f14bc22146ab988e30fc2bf8b868d2b0e5434a46a9800e12ca34bd1152a6a417a344c10b1f323f8caae8fd48d032b6c33ccadd153631245544659947e293c5208c4914a10fde56e8a6307ee2a6a320c7c910421904a3e84db152d18de9808735107e21043e4886103761934b9286368c9b14ec2a08b168c8f2a2c5698a9b15962b645548adb0daa1cbc3198c708c5718ac6524641947e291c3ff8a2c8c7f505c8ae463796be2cecb6a8b2c8c5706ec62646298e621aaa309cfe11ef2042c39b45ffa5f20c522f0d5352ded167e7aa95351e79051e2878507028e4ca22c2c53f18c51596543836e8ab71cec2a841f7841e4cfc055411b851202e416c82db06160c2407581f70192046c2b24237821a3d52000d5b30001026ea9a843b219655c4834405b8bba08da000d70901361c2438f87110e2e161404d805b01360004173830b058e1c5c013409b813611922a9c4e509d5026e240809a89a706540f485528137134c00082ed05ce0bac231809b17e201bc5cc8029032a122c2f281e90aa607ac1d48daf0099154e33c8b8317124f1c190409b89a6000417682e705d609fc16c82db0aa60c54119822b01f6122c107836501360ecc32d96ca8aa7118c269800104fe13342ed44d380020b9c163827f08c61b2430a84d31c563bbc41944d380020b9c16384630c2a1b2414480b904fe0b6c14a84d30bbe122c41996430bcd084e0b2821289a71d041d685290cb61372044c335011241aa000ce5500010f2e025814507950abe4118b15191257c45404221aa6a45920f0c1e120fd073e3c486490bba0c020cacf872a6a3ea2018d1611ea6456411090e6804341dc8b48fad223219bc8bc4001ae12000417881cf2cf6000401881cf05e20084029804f2a3214140ae926924da0da433985e708ca118c22885528063073cabd81cf032a0004010805306fe053ca8c82af0d26154439285970a0e0bc493684650976110c26380310a26134c8a183372319144e7a783371eb1134e26985f921c60cdc87744d39b4e44e419b9172898f208c58a816d18c5110e9ac84ed0bcd00c6873928d22c23d4c8ac85f900610abe0e780012a320bc40108053075a09862cb84a524da0df20e7c19500020bc4010805306fe09bc1308443055e1a4c2ef84c706ca55642328463089a122c0e78818898f17d424e8823162a1194231844d0a7212ec631853d0bc2549a24ec04108d50dce2f6837288d74584a439158855f24cc1d983ad090a129414282af0b3d110e02795190316059c2828025028605141e5836506d20dcc10285df020218dc03084751a250dce05c80111cd6110c23543698b5e0eb2130c261004200040278167028e17f428340318062521a0d3c30f046608e424e41958042000402981a706d2184c02d82af0329069e00081a704c10da61d983ad055e0a4e78393a6834f013ca8c8311061e069c38b8639047203ec28185351d8505f636482ac818b319c089821b087652343b7400180a6000416380c502fa0a4c2cb850f0bbe0a6e30a84628527165cb65417d818a014400082c705ee014c0be839d0e26180414c855b27ee179a0bec021018a014400082c705ee014c0be860105360a741f985e70b064fdc149417da9720b1a062c001058e05f41ce80c502ba05942ad8600818b00040be82f700a60fcc1ce82c70c020b1c02d8299254a177c062417d85ee00041638289017200840298741075a59041b9829d052a05f40fe815d02ca07d410380c90b0e04ec31e836905cb141c33285e682fb0bdc1f9874100a613942c2400182fa008400083b305ca0ea434385971e3a0df2172c02105ee0ea41f9937f004200040be83b31c86014c13786870c26014423282e50472144c2c2848b0d76143a172c6872bea5a0c06486db0306191c242868484c317f4287417d8002014401083a9076617fc02d82a10ab64a940be84c68003008417b80530766134c9bf80210766184c1d486871c86014c13081fd03ea119423184810002195c9c680b084c32fc41d48687029e09bc9c683a90d0e0fccafa8ad507aa0dfc064968303061f4436d84e50cd21194231844903ce12ec21e853905ca09840b68af08c27016c18844d389a605740b2855b0bfd134e1f985ff00b64a940ca80c58466134a010c021018a0e9c0bb40c5804203141788053263e08249f39403199a061c14380130c260c4c2678bf107960d942f9461b86ca0cf2309c39f02ef17f4b6540c580a6031416384630d92185476180f18d62179a062c2f700424f9ca01805302ee0e7c0788bf108ca031426e4177a7ce4c7c1d5817725ee0fcc309851307a516162c284648c270f4c38892a50bfd134e3e883d28043014c01041a78622192418787170e2228f429540f188c649f41888649061e1c24388965309a5014eb8480188043056c0b1816101e2069c1d385c705ee0fcc2ad83a702c6056c0788bf10b8e1a4c0c3846508c601bc240848b1dd64f1c02985df0bea09dc8b88f5521d20084838405398ce141c27e85dd1066014c089879f2a6a3ba479e455b80b609b629592a4834f056c0b0837f04da0e6c0d3861305e20abc0c3846508c612ec21e848b1dd6156caac85f1079a141c33284fc8ab7) (q (ReplayFast.packedGroup 6 0xc02126c8231912318c3318b148497456c11bd183069a41da0b8c67b0a7605c42968483087d087617e821b0fba044c212879f10d612e43f480c5223a15ec125420f802254d46f141edaa6a08dc6ab41bd8226319c3cf95351e7a31a4774403194ce298c1c08a56800300049fe803081cb087462240538c222e1a018d7092d42000407283a1072e0e94018805307e20fac17a82f10e32118c23281070916093410782790d561342083c217071d0396b8496a108ca0004083839901ca00c402983f1082a0fac17582f505e20ff426686ad06fe04e40de84630d8249f433481ed0bd218141348bfd187a30942cc8c0d0e524b5a0f6c6ad0522113411c830f025106f61bf819b842e05da083c46501ca00c41d7800100a60fc41f583d506fe13340cd876b020d066e266805301ca176c2314107820e30fc083858f02722e0cad78153015607b2083c589020e028c12b85bd107a216c3558c4729d63042083c1390f5205dcad7958d107e20f43bf887525da216c2908b891852066c92d810b15990396b50803105e20b1c00083a3072a0fc41f582f507aa0dfc232828900a61334245848105a2118c364843d0c2a20cc193810716d62f6c56d8cb11a96337c690824f07f205ac74a81bd0b42039433541078b360d4c12b8107062e2dcc6a88d291972339c74a80e507f205ac34d4107978e2f7c19181071d290d4e5338ae32b922ab2193c4630c2a179c129832709a25b2c36684ed029e19a41a9870b06ae15f41accca9189233521abccb319c21bcc6a143278a82134482b84ed15e208c423343178afe1342168c2d1042e094a168c0a3062e2dac5ed8cb119be348412782d0862f162412b85bd107e1f2418b8323077a145c59d432395ee2e8c5d783231a710c5e5b98be32af232e2168c15307f205ac2d080e52bb90a0657c8ea51749094e32c86791d4a295c5f58aa0842f2e641dd953509323d12018d7091caa00c40f596a1042d0706b4281c0842f000401893731a3a0e5c2b4821708ca13343928c3f17fa30f46208719184a0fe433d9491286a168431887b309aa30d210bc001006234741cb8569017a0dfc10b846308ca122c129927d030e02f413c85810d5644047b794df240509e629d96171dd62dfa129c463049b311c29d8eeb1865085e9b987070e4a34742b480bd041e095c10b8253049a310a129c2570b7a210443081bb049a2e1c5f9851729223042126d685152a19ec5bb4217988a095c2de884110c220fc3e481bb18062fd4a488c132daa30cc9b38a98841f29fc0f8ca532c2e29f20f6cc2d026a38220c1d68515a23a74528412b8b2e39e2018d6a10061049609281c102562e7c5e5818317b904ae2c784c302561eac23a85cc8383295c5348a5f030719ec54f940682eb028c2c78071049a5a142dc8aa10d662942001c003024a163c02d812b15e62e7c5ee8bd917262f4412783f90cf6136c31982168257130c12b85b915ea1acc5d0405b8b1e01c452b8a69147229945308a5504a60fe433d8633025500c602d80bd00020dfc0ba86930ab21cf41d1884b083e0914114822b08ca133424584630aa210f42ed86690ce60a443d181830c0a09a413c869f0f6600c20c1c6e302ee0b9c24d81390f5258440c18f2305a2054c0858f8483072dfc5c18b770cfa51a20bbc3d9147505d602d817682db175c0ba809c82d3192427a81158a560c3a051c423149d01c61fb8a4a80b75a8403885c70bfa053c05e800106fe016c34985590e7a212c20f818b044e08a411584650902154479786690bbe140c33982910bea15bc3d181e7014617a43028ae519b22c1a051cb990bc6028c2a4961103e20c9a06ac6ab0bc9016e03883af017a016c055c18308864afa02dc071075e171c17b85fd000202ac02d884b04be1c240fb946b0425016e1d7818b01aa118c76185070c2a016a055c1ed015603560c593771d8502ae61884b280e317f40a780bd00020ff41bf8395074602ac14082e72a32013c0b4884b04be07b4934926d041e1c94367830f044a06e40e4831900e22b0421e95a9089e12ec0e08669022a03a431f816d01aa001c5ae80e50c6d045618b83570b92191c3618ca318de093c1fd811486af149c12b8e01151a20fc42087c110ea21841ac83570c5218ac1b1836a8a4f19647738ea5152d070628384df0a4e03a4309800716ba070431b863f9a9e34d46a08cdf1b3e32c231bc24f01aa14f474a8ca719da203a309c63f02da2b6c7a58c848a4f149c18bc00716ba0c5c2e486c3194631bc12783fb0f2606ea18bc541048618dc2bc83168a4f18fc309866d0a4e191c7a586c28a4f149c12982570cb1149e2de883f104219042938f4b18f505a6055804f00020e8c05e818b02ce00940b4867526ee19742d48ec282d302ac2fe814681d32d7c5968b3b16e6367c5b240ab858e00041ca80ab29221802055c2c705ee0b3c00083a3072a17f40a780bd07fa0dfc36e86750a064ddc36d846308ca1b2476184810d2a12ec82b80ab061605a4294872501d2128c370813d827a2f8c1ef8bae81d303a4344867909921b862ba8029084f109c08595351e81132626483dd2dc11a262a08af10cb213462f286891eea54d47a340e9973203a47628679021613441dd40e981d22bc476286890cb10cbe1978d4e82db16240b696c501d11b762fe8465058e02f426686cc8db7) (ReplayFast.packedGroup 6 0x2fe209840a80fb085c1db406782de053404e834d216a3d0c7c985ef078901462729682805759ec1b2402782d2069a010c5bb156d007e9bf80270056000400c80bf003e008417882eb099e083c310867f0f320fcc9fb85a5026e18f4266845f049a112c257864f005a196c0284021803e02fc00c80270056000435e802128ba0b9c98f820901ce186a010c0010c421af401482f7041e07ac1b280590b4a0b6416e81a10cb604dc18c863c803f02fc013802b073e061c00086b70d7e1af434980210512182c155929d24fa02e4009801f00ce117c00682870ce212ec24084cd0ca201f41ea82eb05061c4407983f32d6a143c0a7812f0372044c17e879f0972031429c851d07860872079c25b0eb607d407940bf8032009c01580010d7a00845f88621017e03dc17584ce81ef2fc407b840300320bdc16d82d903d61e5c02c816302b60764295812e81ef517417393e7061d02fe00c86210bce0e7c35f86bd0c320dfc95882ab24fa004c22f800d050e12ec26680bf07aa4bdc3cb80c181822dec60d8c1901f63082060c0c101ee30dc61e8c4501f70a3ca5840f796920c7c1e183028183294c5c28b4316f902fe5f8807d88060bdc185832280575c240008021004e01f417882eb00560ea405f80190d6e1af43108c6706fa044c10d8231045205fc3cf843b0b061fcc1f9876903b6376c32b40bf80322fc4188830f2d1608cc11580f701f6020e32b83f2805701f417582f10032000401083a90802009c35f86b70d7a4ac430587990106319c82b87890226117c006879f0876120426685070fd21f7405992970c7a0be4098802a8107006401380010d7e00841d487990c164ac403e82eb05e2100435b86bd0c320dfc5f8939d053e1e5c82b85db08be003425d850f0a0e02cc317830d010605940fe822481074a9c04185a70c0a1cb4a5187e110c219142e98c3c8107085c1c3407d800200841d480270d6e1af403e80bf28ba030400c808306790306000828700262fc48af8daf060a003444940bf80fa00840008027017e00a400c83a90d6e020e1be82310182020c1b240c18b4a0f3a05fc2f700fa006400080210752009c35b86bd0d262fc48af82db05b218846d787990ca21e5c5ab801906fa08c4114817f0c6a195c229802f020a00342a6833b1f6e04fc43592a307861fcc3b480c1017e027c0858f6880fb0064000802700421af403e82e7050e004c9ee939d1126176c006407d8032009c00086bf00420ea43cc92b10d6e1af417b807d00b2044c10d82e90f3e10d428987f30ed2046c0ed80c1017e027c08687dd090208da08dc36503160b649ee407d88022fc4185829f00b20774283821304de046a03dc4d30bc9009e00080210c4e181c9b080268043000415b82bd00f60bac01086bd05fe19d43a0970900fa061c267867f0b3a0e4c1f984cd2642117c0e9931f01f3112c32d407d8d7a19d432f93770e820bfc15b8369075a08c4114823902fe05442758657061e4f3431e4021ae120004312801900f60bac00082bd00fa008407c875b03ea4f3a07cc25b090a081c0d7402180fa0e6c0c38001056e0af403d82eb01f21d0400c837f07e60084287850703420ffc31185e70b0607740e9863d0632196a010c3ff076a1d0400c8619090a122c010807502e20d7422f402198ce1a5c0ca802103da414c83894df1e7905c64118c891502318c22f843d02e101f600082b700f60bac07c874100320eb420084a502a2165c287850703fa05946d7837d04720d9c31a847708f20fd403e4151803212941f995f50032047e311858281f300642678293075901eeb8480010c4a000403d81eb023d01ee03d800101f21d0415e80bd056e05440c3867526ee197c32e859d0252075c266807508be17cc126836509260f3c282931e82a301ec07c80010e8202f415e82b70c46179c32f8369075a08c427583cf00ea0d94014407b80f607ac0a8807a8107165c936407b80020af417b82db056e457c16c840301f21d0405e837f0c4601ec2f381870736197c1b280430aea17cc213808308be027421e800f158a19e471c853b0381020e10584550106196a03dc001057a0bdc16d82b705b2100c07c8741017a188c2f3866103ae0d941b483ad257e1b840bf863506b6001c00b802f00f503e607c81eb01f20546000811f856e0eb405e826081f3047c1b1874100020af417b80bd06fe188c2f380f902a2124c22f952106460936255863c82a302f431185e70e82186425d8455099a0fd438e815107fe0c8a0a8c3650052208c6448c63096604fc2d88ecc81f3000415e82f70c46047c1cd83630c320dfc2bb84850916117c21e812d0b6e054407c807500520f8c1b78b8f2a06326467c81711a1103e605e92a1046603e420282e0823f0d8c3a08001057a0bdc05e82b706fe0eb4311811f049a1334249845f2a3e12ac2a9424d857a188c1d68741017a0adc1fa8553064d047e6d780bd094a1864242848b049a16dc1b58075173200a4003811f16b90dae9c692a0849b0934125436380020af417b80bd056e0b648af82db06ca1534193836308aa020c32d805886c7172c096432786ca0eb43708daf0d510c8e0ee8506862f208c644854116290b467d0850e85234904a9a90d884f3442c8678f77112a48d203dc2792a6a441c917807b1ee509e682d90c500f63d12134c45f0b52))) (q (ReplayFast.packedGroup 6 0xe4c33a40bd85020f7c5758ea51735019e5fa8c45063a29fa031cc890cda0112025c0c9079203aa022c1991521003632493f70229000600085950019000600681ef000100c626b85470dfe08a41b44001801a392c00c800d000218641bf81d5056e0af4311803105da0bd49848491091e033c06e84890bce099c22f85bf0b82019c00f843d0e4a1c1438482270456012c1e892a1005204645cc80ff175a0114031853f0982030a018c00d27fa00c2059d535018d00c6000800d03aa188c15b801900620bac26b859104ce16fc38383f300a20eb2033c311022a0c0438b868e80972c54644842d18c500c6000800d03aa0af415b82f709ae00c424985bf0b821c14384822704560c541e7951e80631644006c00d01ae003406f800d000200c402583a50742189c247822e809700c400682f5017a0bb4179800100961adc1d38621091e033c06e85e704d22fc401480e706c9012e000800d091e001400680dd019e123c248800105e60bb401882f5017a0dfc311839b0bce02f430c845f003e0c040b881191732179401485ad07c500c6006800100621af424885568063003417a80bd0002033c06e803126c2189c1d7863529a500c600680010062122406e80cf091e124417a80bd05da0bcc1bf83950c46179c05e845f003e5b2c0a783cb0096062c0e88305092a019c059800716ba130c08640b39732016c0888ec480cf0c1c2ec812f01e500c600682f5017a0bb400080310d6e189431083a90bce123c06780dd003e117c31a878904d500c617a80bd075a0ecc15b80cf01ba1294316401f898a16a2006d709003e0ff4000861906fe003473786bd0d7e1adc1cc83a3109600c4a2e82e705e2224c143850b083e15dc245858b00260914114822b0626126c1878325038604dc317863d25be038c05f856b0d3e130c64a403181ee000400686bf003e0ff435b884b07460e6435e8e6f003218843cc803100ce3f0482b84ed089e111c21e8455045208e4283841f0aee0f5417583eb061e06143658035023204e43d995af142e31145fa811701c9019e1bf801f001a39bc00083a30d7e212c1fe86b70d7a0e64310803100321e5c07b86190336006430280670d3e2c245c18c3d186a56bc0a987290da215f40df40678c0a095c190856b0986325437b862f272602cc1ea85070916019a07bc001001a1afc00f884b07461af473780190c421e5c07140e9949a29141a284708133122c26680990a0d038e51d8a7f14f2294c53b95af02a60c8439583e92cf900c6155927d031603da006c001001a0af4a2e93790c4e182407b400d803e0ff4000861906fe00c49bc93610c4e59cc3e28609014603a40b48187072e4d9c22f80f7001a12ec240816302b6141c36b84fd278e038c1ea841503861b2c38c8053037a095c1d887a51d9a30ca0b4c03100320ebc0558c31000200c400f93610146085c074c0010062007c00c837f01d20e5c055800702ed03a631386090f8a4de41d7936708be03dc00684bb0902056c28384fd278e0e3c12e86810a760d4a071d3732a721c143e140a387e203ec17b405b814619e40c18a6914ae312452c40318002188c15b801f07420e5400c83fd0c320dfc07182eb07d610541f8803108be12ec2f384cd091612047e096cb029e016c07980e90c7a0e4c19140e996ba0c44187862f0e2208cc2b9810d0b1213e412b864501d2219429e88431a5e534469e410d890e093c31f853f0e1634dcb7f8d2a821714fc962408181022fa4a9a810b1e8d00c600f80e307e210541f582eb07aa000431182b707420e5400c83fd06fe00c42f3810d0032179c22a861901e60464097905709da13142238239061e065c094855d05be1e5c283814f0d9615dc0b4816f17b233746a68caf2d9a2da20b7c58904ae285c5f080331a8d05a618e86c304ae4e4c2388c72825f0c045ae831d024903ce129807186a62b6a018c4550c46186478a8279088a2e640188447158a003c120807117d607fa018c0190bce0c0403a81d703ba00c428340e38002188c15b801f07420e5400c83fd06fe0bdc16785e701f603cc22f8fc109761334245805b000e2d7437081052922038c1c98725025e04962d181250c9a2c72071c7970a0e199427f84bf09f62bc40c48191079e04940dc83fb063a038c9838de51b15041609e84f90991016e10b80a300e2094c2cd818329225ad402d40f3803e000415b82f701f6188c00c85e707420e540798105021b046c0a88195021a167a0a8c111021e3c94a9a8f2a8237001c22385cb158a003c120858f0a82298c33c83e902a6091cb5a84e915a5041622a82cf0c460adc1d083fd020a019c0b6865d0cbe0b3c0c5850509263394057811b22be14cc22384ab15e22d740758725024a04be0dd87b5260d04962d195112e49046e330865f08a6170c1189056820b0e841ca800720ae08c4114841f0e0a0f3c12984a280cf019c12540f38002115400f82b705ee03ec10b80f304f103ee425825f0b2e1c24934831503ed03ce1d083950c320dfc07996cb006315dc01840f388aa10f417b8623056e0e841ca861906fe062c07984b30a0a124c3808475088e00c457881250146060c1fb403182ea00c451c40f38032179c16786192922457c16d80f308a615dc82b84ed092608c410040f7801a143a079cac50b1e003c3d8824100620efc55284bd1551) (q (ReplayFast.packedGroup 6 0x40258003012b117424580898352143a032c019005a029c08a404b8062000404980190caa18e438b807700ca19842ef804a80bb54d491e922f1fa6441c919842b0c06017401d809f04e9012e00482b50042012c28440778006098a032c0010012014615a8021004a023c04380310126006428686548097050c04a4047844241ca01fc4c907be0fa42bc8ba880730bac02883f280630004049801900060dfc22e84bb0916135c24784cd090200c470d806504161aec35a869300ee00240d181ab010a02341d2839f0f22012c0eb85e70bea0f0428482a5008e0be405b82f705c60f541f983b5007203043b94039886e00fc8598fed21763e3c832813103ca00e46b6403f807e035a025c403047e17b45f8804b1cd501de001845d0062019410586b50002024c00c82b50c2e177a032c0310006137422e4047a9fe0a941848149016d00c60018001012600640d48009056a00c41e085df0002024c00c80030352002415a803107461174245848f0902021caaf8047029e135c25d837f0aa21c9428382d10bf612c405b81db098e044c073879f00ca0bac062406583c2319c08984b3027e00a436f807680630004001845d091606a400482b5099a135c049801901120bac061831100ca02fc1fe803080cb00040d4801900ca0fc40cf40898002000c22e848b091e12040d48009010e0ad4aaf814f09ae12ec049801906fe0bdc04486750a0600c49bb865f1f8213c407d839504f629cc07980a9020a0434164857509f254d401e90a5215a17dca4340a9822254d485490d91f2e132409e81e90179022600081a900ca067c12f864a80cb00040d48009056a000c1d68741094a13ac30b82e48087161c25b40179912161458a401195aa208c6448b15008a159423640038002024c00c80030e3e1c443848089002e010c00840178002022404b80490006115c00c860d00ca005cb85824d092a179c00886610002386c0d4850909220102008c0110001022600187170002002415a8089032e1a3c01040898032000c30685e70002002415d84570e12019400b970b049a125404486732bf201d408c8b99000e2d74261804105da0bd406f931d099200a2020c4930a0a01040769535081a10ec7f3906b20ea1fa419a87f50052320c175905e8113000c306800100ca005c00c800908ae1c4438b83ed00ea002415d80eb03c50086047852505b60452001c001012600040728003035200841d38089074e01249d492d10032177c22480a3806a0462044c04901dd01b601685870a3100860008003034606a40728019011a008433a93771266197454c84852a564a8411986990b0d008600080030023025c02481a901dd000e00180890d7657e400880e500060224010800100120aec1ce83a30d26006421e807306fe177c2fa844d013a018607687732a6a1714a4340118006022435d95f900020024001839d0112039401082bb011e0e8c349801900ca10f4039837f0bbe14142fa844d08920274051815d01be1494249827700da02a4057801100c206b428f40a381ee17b4a878562813b2c5454088230d46318a010c00100120aec334808f07460ad41bf840322be0c4418a86d705b2127c17582ed0456018436592cf09e62b541b28029013a15d4007810f0db2008455c40898002002400183a30d260ad415d8019087a01cc1bf855b0146022428584df0a5e031c0f1408986220c5416c82eb05da4b9404440a3800600642ad86ad0fa254040008009011e0e8c15a82bb01ca019405180ff01d6023c03285dd089203dc2cb815d0a0e149403684fc81ef09bc13d8515040903ae03285e72a56199c28086fb292a12c2051c69306220b6417582ed042602261b284e30ae9000e00186750cc219749bb800100120ad415d80e50032023c01883fd036e0e54294841501d6028c07b8933092205b4371815709ee046c3ba84350fd2205c08b802901123f9a08bc0b3021e14447c495071f2903de33a86610cba197c00c850504f6045c53980f7005204645cc85e50b5a1322051c0df014503de05980f6822f16a429a868f019e0d8207bc0f5022254d482d8e7321b617e407b840905da3e5a088d0b923620ccc90040f78c8654d482d841d20d103ae36b868f0bfd00c633a865f075a00c43a084ea8007000400482bb01ca006407580f7036e000c285852f03c602cc14640038002002407b839501ca0ff4075808f056a0aec00c837f01fe000c633811317320784a9a843320a641f43f5869d0479000e0db80b3000503fe27085e720ae13b411882290472141c2cb812681670494003831d16b9000e07a81b709660bd41f8827b05a215dc2c5800302ea043c059939a81ef10f407280eb075a10040008009056a0aec00c807306fe02ac25280f703c2046407f87410b9611242f3836b03ba3bd207fc5470452025207bcb15191203dc631941f18fa39c207bc063162a322441185410a8503ae0008009011e0ad415d80e506fe0c4417580eb075a06dc73d870700b21b5c07582d106220bac16c82db22be0064032814f0df6084c34886a90b1604b42598015021903ae18a82391b5e534c2ff40e7a2e254d483e40e588ae0002025c3f307fe012a06bc8450f364a5c2b38339235a448416b8fb88193159402a94870ea9031e58a8823033a318a04ad3830759024e04a80930011030e20a8740817f) (ReplayFast.packedGroup 6 0x449417d8124802b13d40bd400380060054010813d0182044444940218006000400a801900420174179809a80bb008417380030002005404b931729c207ac0c3801908ca0acc31184cf080e01742f9807706c9026e17380970366056c0b1931705de122c24084cd0a0e03bc02882b30211008600180150002025c0d9815b02c653840f580190586007c0fd80830042018c2a6401f859a188c12c82c305ee123c06e80cf08be0db400f809a8007006400186250c42179c0008411027a0b9c9d482f3030a117c2e3964f0366073c0648182806f083401b41858916224a0c1c20d17e200da001c0030d8905fe39d86c682ef0a841944171836605c4b65417587ba304a0b8c1b1011a121435040798d5a01e4363416f865a13620b6d1d523ea3f0c89391e901a647ca079c59724d239e4325859501e608b43a0804708ee0e4a084c48108aa04220b5c5f106c905a684e953523c1059e27783df07ca0e0c647415786560f82066c0cd2931012e346804a829716ac2c4409381265c220a4c27f0bcd051e13e8438828b18c411141438bde3cb209bc3e50ca5041e0ea95b2802b00540048107021b123c0024107821a0b9c00a80090222000400284d7026e050c20c841b044e08a438280090032141c2218c31079e041a0a1c0150012044408682e70002001426b813701c207cc0108178826f00649368507088630c40fc411189160012086c2f7002a171c00a800909ba0012077c113088501462e882ca808713340214015802a04f40a3859500a2000493a4051827a0054179800105ce49b493480190a0e110c077805105160c3c59181111682050a077c211029e49b493480190976120402380f306ea2c8c0888089052e0c3a053c19f0a1d01b61b281788087010c036406980d20b3422a853680cb03bc5ed8be30af22f52028c2b326aa119200ac13d0922122c242801900020b9c142810d24ea106c20c870704520194098812f036e005406c805080cb04dcb7482b308c901468e8810f001e172c8484015883208a420d8707025e06dc02880a70a0214d48e88065000e005409fcac507221752086c591027a0a1417380010922122c2428577021a165c00c813f2552030c8e8847b0b96476a086c01923a2039408680648287016403191f8827f016400840a7814e4542096c127071604b209ec00124c904de1b3828a8267188c2308615058d010e22580428263106c9758418825f106c20c870929cd04b664887b71525049e12087b71671045e5f880a2822708c411c855e8223451c7d2915303d20282087c7ab095a130c3d581ff095904362468e3509860c6a07fc5bb1dce33e207dc04701e705940ae802c81df0cbc2bf857b1a9103ae59180e5894a032a06cc5452b760c74ade4037a2923e948888f5122ae00dc8a740d785120a7414c82ae81970d9c1bc40c98bba1a2cb4a40c584b603149ad80d90711031e850953523c9031612d80cb26b6071c0468248818703840308b228183025c9d440af8e0e125a053d18b06864572050d1111f4a455c8a4834b0a9d027e9b087c50c910016002846480ef13941e8406180c22a3c387871709d501760008c8915020e1403b405180ba014204dc3011c5502560928b5d0ea2001a041c2db0da901de031856523b501968a39157066e44d2030c9c1052a0b6c17382c306f6023c31a405d80ba404c1a0916280bb0d0c1a4900680b332241c88b1480a3451c8ab834f2009012e2268530808f0724058403b821e0d7a018c2a3016d009e05084b680030004049800300020b04004802707fa0e949bc862708b63c0c0d4803105ea10541f581c3262615842854031a6f20162013c00300020b0401386bd26f1009e00080030582002478181a903c6000c00082c1001202340428027073e10bc01882eb05ea00640d58bf108060194324830f004a4fdc1198082806300040018f03058200240d48058804f00640008003058200240d183ab26c216ba010c36505b21592001c0030002011c01d8021001206a41d280ae804300c401d80011c361c24023884b0126000c1bf82b5012e023c1d183950cea012c0109699099a1172010c08f004e0084175841f044e08a434c404b8cea3f0433087092bf24ddc334814f0a0a059c0a292e308ba04cc25d848f0902133431e82f9292203cc0288105021a162427c804b077200cc6a4405180ba02a485c90db05d617ac030403b8002000c03b800100620144001803a80a30004001805100ef0254004405180a20002030c05d21723e5c01e809a80972ebc5d18be3179e367c5ea404780621c7c388800101260064001804b1c36011c00481a903560214046845d0916123c26687910a12018417b83f30e4e0f4c0a5802c80c30064053847f04e1011e000808f012e01dc70d80310096027c38b8093000601cc1bf845d0976122c26b848f099a120431e85f526ee1a4c1ce804700c217d422e84bb00322a040228823162a05acb16853d18c64d64377823104723c7405882eb017b13dc06440478d26053c281821f01122e640238277040502264118539098d01de0008077017a022400440bd8002000c018804b00770aec22e83ed091e133403a863d18ce2e640f085f5032a039c34e82770c3e41c442c803b2a45027e15a860e809700c400080930032000c32a804b035211742459319013d02be105845c813f)))) (q (q (ReplayFast.packedGroup 6 0x5ac15891cb1f7a44942208e80802b005400580010006006400b801d0c4a0b14010829d0bbd008631282cd010e0b1420886930a06053c00c8e2b055a17d4341807908ba050439284bb091e14c40108b1515020e0c263402184ee45241399070803b005c00a800b0002000c00c867526ee141432e865f003a10041ba823104520f3c20c85470e8213ac0948075099a00a45cc81190bca16b4068401d800619d432f80150a0a4ddc00b800b00020084591817900560bb4033801d079e4e640e58525031653b200ed5392a3e007424982ad018100ae17b80df02d5008600186750cbe197400a9377002e140c005800124ea106c98884190316173c3848227045208ac15683cf0a6a0b1416180c105c2116425b9261021e003c1f480210051005e00a804f05e60b9c00185030016000400c8505002e1a4cb2b84110c4a19cc99381230bce1ab42fa80310096050403980870ea6185c21e844908ae03dca50926d06ea00ac0269161086e4562015c0d1005600bc01e8167001d00f68b48437230100be8a991510b5a453a015c04502ce027200bc0150006013c17982e70016000400c86750cba00ac01793090b2a2c8c2e7816b0b52451c00b91d4805f0064001800100160054027867505ce0bcc015865f0cba17c49bb85050a06053c017927502ba49b45919057007a00fc15980430042451a021c74126ee006406880431cce454c8a881290b5a13348a740438296006403a8045162a3224263804307ca03fa01fc17d059500f604380f2805f013c00c818b0b9e0ab41b885a900b60afc01780211ea617cc8a3819322b900be01e802f007d016e02d8021228e45847d3915d21ce1a94ab1915880430364010405b807a016c01fc03f2b7656f403684c3099101b6082917e807f454c688803f19b5016e06c80b31f8647d48ef91f723d607a4381403d89761204082805b01b2461c8b691851f5e446c8bd803d01a5016e7e191df007a05b200ac00b0002000c00c80150d26104431286730bbe4c9c2fa8031010e016c04780cf091e0bdcb3d92d3079e0d9405e802880b7002c00080150032000c2ef803100e61ab40a085f50c4a4c9c20896570d260b9c179967b0ea6138430b843d06520f341b2849d009b2c545408383013900c6312829b03bd00560058001000619a400c86750cbe00c4b65820b0aee12142c8859709220bdc033804d01560dd41188229079e10641b28ad5002a00a2026c2cf00aa149416e804d025e49840878ac5001e0fa43af812d02f101561618e2b08bd00c600193770cea002c000801905ce0bcc142931d2cf600acb65820b0aee12142c8804d083204bc113822904561d0c82b80b11b02149430c8030809b0d945918011228d00c620c812f0452415c017818f0b9203a41548b8f2b7500be06c80b31e22016a015c36d04aa039405693cd05620acc207848108c100560228b151046318c29e887880271a1c065400b802a00ac00980010006002c00c816102b6058c01786730bbe195401880fc805f538433a865f0b66220c93b806c8017005400180010366023404294e10056004c00c80c500161a4c33985df00f219543cc85f5286e02dc1b2817302f206c411592a505da13dc02a816f290e428a005c67526ee4de4b65820b0d6212140054015801200ac00980010006006400a8503005e104433986550bce01e43cc943708c611440bb8213041a01b2017c0090056004c00080030cea4de4002865d0cbe220c23184cd0f5e11a41bb80e10e4605e41f2804c802b002401580130002000c00c80150d26104433985e704321ab403c8799005e1ceca1b846508c60bdcb3d84bb0c2a0b6c1b281390d4e132c1ed4015801200ac0098001000619a433a93790cbe220c10c801501c205e40958364802b002400c927508364c4420c84690e12089c00a805302aa1c64b5083b902ea05e2033c02514e60b82026c3d7182500ae0018001002600aca708bf100ba19cc00c8067009a179c3418621091e0d5494d845d0c2a01ea033c0030002004c01594e117e20174339801905ee052435680790f320d540f5870900ce01ec9b494fc80f7185c22484570145019ea7081b308ca1414240807b0051017633a80c924ee0242015c00900060064015804d021900ae001802b0a06004c000801900ba10442ef807917e2012c39d818d17310176004867526f20014083865d0cbe032423184bb02aa129c03e81791862055c29a82df045210643a0404d8ce6179c017c6211ca900ae00480130002000c00c802b0822177c5f8862108c656cc5cc8029089a0132015c0130002000c33a865f019205540158bf10e7100ae0048419096a0172009c00300020b9c9d482f30b8e06cc015813100ce0a1c009802f0032177a033c0e10be259ec1b291cb228e409c7de8441224a4a9c0a980ba805f177432482a11e5d00ae00182870b8e0bcc9d482e70002006401785e701924c7402e8bf1041a00ac8a3405d8cd2104493a931126f20554b5087190272014c1dc815300ce4012017c02f003217742fa93772cf61a4c35684110f320dcc0bf929b00ba2fc4232846304de120424584a90d0a11ac9e383648213188c14c82c481bb45248aa8da71ea1033e12c82c50c2a1172060c2c508b60b0a04dcb8314a62e2419084d080ef02ac618405d8302138200ac79d002a1e52010d1d521ee) (q (ReplayFast.packedGroup 6 0x188c22a84f11f82001c00f80810bc9007e57880650722150408580c68037025c98b82ef02c6099430e401780060bc400280010cee122c1f583f109ae120425d82f50032029c166821704b2188c03884f10bc20e4415340159732018c2a1400d96ba001c00c80d7063e1e5c3b18c4b029600cc1218d008013023c10c4005801a000400182eb05e200640028009010a023422d8459002a188473792d10bce005c01291c9003609b408b401ba6d210bc08a83f4802f00b49fb83f302b20e2200ac00d000a116c00486ff001a001422c845b0006002400082eb05e2006404f967326f200545f880a3004e040a00ac00100060014004826525ce1c1439283eb07e2003422c801908b60bac31393610c0e4f94b39808505ea0f540b8814f004e196c01a80290b161f0a002c00d0002000c1758019002a0014310801708424b3c95b82270bce1ab400594d6802f001400080190042005c00182f105d60bd400080150032006c0d9931705de4a945f88119006a4f3407c84b68037003400280190c42006c01a85df002a0034002800305d64e74128801717e20bc417a80010032188435681030046081c066801f041a05943c6402385ea0bac01c80368037005c00182f105d6000400a801b06222fc408c40178002001400c801680431c2403c401b9cfe117a002c005002b135c00680150c421154000800305ea0bac1788019090213342f386ad003600840c381b3262e0bbc11d80b127fe008c35c932102520fcc187825b02be051a011c555254a2fc414181bc8043006400680150c42177c00d8019001a005431085e70916133422a800100060bd417582f107aa15540108b990bca3f0400c86050b4e1e5c1e18593071a0282010c00305d62fc41888019001a000400182eb17e201e43848283254a08e41ba401b8032005400080178e7a01e200ac00d0976000400182f505d60bc404f862726c21f140ea86070cea00549f2802124ee2fc40e24015802a2fc407081c4802b0f5400c83f107d6005409c821719fe30c403b81532b421c640a58028801b0064000800d0006005c00486c50d5a006c968929b05d60bc42ef845d0046012403d401b80020034001801700121b1494d808d010a0bd4175801908ae120405a80190d424a6c9938e6f00364da4152402b9f4a41b4888914d0cde452200dc01b04da4fd41f9400d802e002400686ff00060004006801700120bd417582f1003211740248b990232028c0908495273a111c224847300de10c42f3805d01ce101c020853307e20fac3528719090a17348a9402388ba11bc9618788801b135c015801700060024046808500020bd424084cd0916008c175874105e20fcc1ff802f001a2fc405f847301a900be00482eb05ea0064350858d0e820fcc01796cb02b6196c295864e805f04ec27394fc8057005c25d800300120234042800105ea0bac1ea801907e20fac210826525ce1c94382848109161a8425081b1029e327c014c71900a6302c01987650a39005e2328001002e000c01482ef262e0bd417580190902118c0589317036619fc32d83f308a2160a014c465002e0086001800104ca0bd41758019036606d424081630d41005e00b8464803f00bc1548a78802f005c001801f07e2000417882eb299e1204266848b0d8a4c9c9ec84630d2600642ef86730bb617d4226864917e22e642f280dd0b4e0e342c940178006007c1f783f100020bd4070801705520004001801f07e20fbc00b80e105ea0bac00c84810916135c010867507ce24cc61881650226415a010c003003e0fc426b84bb00020bc424580e103b60bd417583d50032031c35780a1026a10a49d7401f88ca000400182f105ea0f5400c801f0902133424584d70d5a00841f993c701c61b1423182170032177c268809b089a0f0c302402180022b0a00fc4bb00060bc417a8019003e19a433a93770902122c26b84f1002a079c04d802109a1007e00182f105ea006400f80e10222135c357819a804315ec1908c3a803f12ec000800305e20bd400c8421002a04443578216802f29fc5378a3b14fa29c433686d3026d005653f81f114f1002e99083f28007000c00c80010016005404b8017003e1894b2f82ef059a0b9c952401f802e100c04b81b31a3a19d40ad81630a0a1ac4133874103ae18ec028802105860c2c00f402185ce0acc08a4017812e005c31281df26d2180200bc097036634740c3867526ee0584282865f0b66099c11d9317007e1d041e7852906ca01d42f982b30051005600580170002006400a8003004204242ef40218016005c0008019002a000c173801dacae177c14c8310802f005400580010006006433a865f1106005c00e8021018605e4015836505b605940ae80830a4a0b0a010c003003200040058015003a141400b86750cbe220c32e866100c249d498884190262089c11482ed0ae214d4010854b02f200c6032839115e100860108677173256f4018833f273500c625d80a88043001c5ae811d0986041200ec0170cea197c441801d018605e4015836505da59ea00ec41b083204c42349279044e08a43a180830a4a086200bc6750cbe198417c82e705e60a14098939d0186005c282801d0316173c0b5837108fa474c89291d705aa473a00ec28502ba1ba4936811504da515c82b82b3052e3ac200bc1310cea198417c967b034e) (ReplayFast.packedGroup 5 0x7e047811280370034000800700060bd417582f126ee19d4330873f002a108407a801b2a6a0cb48d7401b9f2642d48669089084a1fa440b8b352a0e430428883010165003600182f1001a00040f08091068e0cc4835400f819e179a006c001000e001400182f505d60bc400c800d030e025c22f8133001e054400b801b018e16cc5dc401b8032018c0788300802f025c16682c3281209940e692790115003e0a6873f068e42d4ac7807f1e850036000800305ea0bac178800d002e00541f883eb0842006c2a1800f273a036467b80b2801f043c562800f0b1e0e442ea8127048216d42d6803a8037172c1a3939d01b233dc0598f972172050c8344017801a0004003800500060bd417582f10032031c00d8063273a04242e58797002d006e000800305e2001433b800705d6006421085cb273a02cc67b8447015e01548e4808f0ddd0036000800700060bc439f800d0299005e2c895f924f22b0200ac01901860162006c34706624222005cf1f0849001e002800305ea0bac178801900be000406082890172003433a8481000e025c98b81610036002a003c00d00be000c24093770032141433a84f109ae133400282f10002030414480b905ea0bac00a87410a5202fc317830d052e0184061867702d203ec32e80c1051202e425d83d507e609bc0328af1264208d42a08231059a148c03486190a3606940034015801a000c02f86750cba12049bb80190a0a13c426b84cd0cd200141788001029e12ec17a83d507e20fac2e7801500c2005c00f802107220e142e48b2f2c2e15b2010c0650bca08541c18ba31962324cae48cb8803f05a40328af10a820d5c33c86ed049e5bfc1ac4017803219dcadd95bd042e023c2d4801700ca0a4200bc38507222c945748b2715e22cbc0a28b20802b017c001800d07e2062c2e783eb09024ddc00c85050cea13c426b84cd000a0bc400080c1051202e425d82f5017e04042078725082e08d47e082cd012a186433b821700e20e4457880e91495003600182f1000a017c00082eb0032005c0068097262e0584166811f07e5003626b801700060bc4002805f0002122c283848101820a2405c814f09760bd41758019001a076c0fe81f501b601ac32b80ef01d6011c05086e90111003600a84d7002e1d04245848100060014178805f0002030414480b9029e12ec17a82eb07aa00641f980a7076a0b3412c862308aa3f0404c8061018600340154015802e120400182f1000a017c00080c105ea0bac00c80150cee0a5c061865b012e4c5c17780b0802f000c178800500be000424584d70902030414480b905ea0bac00c83f10036029c00b82cd04b2))) (q (ReplayFast.packedGroup 4 0x2a004c67721f20242003c00500060bac17880190002001c04b82cd0c4606cc0b09317002e160c1f9400780120004003800305e204640488b99001a2c8c55d8375258608a42a3835109862d72006c00900060bc4006800700022e6404881190cea0fc421080110a0a17942d680310a6604fa008c00900060bc40008091001703b4a9a80568013001400182f10002002404b82cd0c46001c17580190b6603c422f830100a900260068001000e001400182f505d60bc400c801b0cea197c330800b002a19dc00485050926029400883ef283a0c5c17c939d00c22b1400f953523c23efc2d68678803f425c8308e8f1f15004632e83f30b9e4c849fb847d046209ec9ce837900a90026000800b002a003400186750cc24ddc003800505d60bc400c8509001215dc2cb859100220fcc011932127ee0c0411881d30f59002e00d800100060bd417582f1003e19dc0059535078d002e7cb90b9001641a200fc001000610841f8800d0cea19749bb8007000a0bd417582f10032007c28285cf092600849ce82d3044e08cc97092e6804302cc9618fc10d1e09ec02a401f8002000c21083f1001a19d433093770036001c00282f505d60bc400c8509090a008403080230602046c82b801f02a1008e22e845f011e0ae40d34021803202cc961905700aa) (q (ReplayFast.packedGroup 3 0x1c312800305d60bc400c80010d5a0b340478009001604249ce929b08ba3604347826c80170024002800305e2001c3128001059a023c16282f505d60064005800f0d8a11742ee86611c564afc1b6952b015a4f32005c009000a000c17880070c4a0004166808f058a0bd4175801908ba004c7154009800a000c00386250002006417586c5003a001c002862500321ab400086c70e7a000c17882cd0d8a025c0bf82c50d26177c00585f5053a140c0258009141e039c21b9071065a44e2005c00305e20bac17a8005000e189400082cd011e122c00c84810d5a1b1c39e86c5012e05fc16285df0a120a740778009141e) (ReplayFast.packedGroup 0 0x93000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40915 : (runProg 6 (evenMask 217) (s40915,get4 s40915 0) p40915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h86 h88 h89 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R Z7077 u108 108),(R u1 Z3 1)⟩,⟨Z712,Z4680,(R (R Z7692 u98 98) u108 108),Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5245 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6206,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3873,(R Z7215 u89 89),(R u100 Z174 100)⟩,⟨Z864,Z4800,Z864,Z864⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5501,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u127 Z3045 127),(R Z6388 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R Z4112 u120 120),Z7349,Z349⟩,⟨Z1142,(R Z4926 u20 20),Z1142,Z1142⟩,⟨(R u106 Z2169 106),Z5745,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3244 63),Z6616,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4364,(R Z7549 u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1395 26),(R Z5068 u20 20),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6020,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3436,Z6892,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R (R Z7102 u89 89) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z735 15),Z4714,Z7722,(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),(R (R Z5267 u20 20) u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2681 100),(R Z6240 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3976,Z7237,(R u1 Z211 1)⟩,⟨Z961,(R Z4837 u126 126),Z961,Z961⟩,⟨Z1993,Z5638,Z1993,Z1993⟩,⟨Z3087,(R Z6448 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z390,Z4168,(R (R Z7413 u89 89) u98 98),Z390⟩,⟨(R (R Z1204 u20 20) u22 22),Z4979,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨(R u127 Z3262 127),Z6708,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z594,Z4464,(R Z7581 u89 89),Z594⟩,⟨Z1437,(R Z5124 u120 120),Z1437,Z1437⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6064 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,(R Z6941 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z7137,(R u1 Z44 1)⟩,⟨(R u79 Z755 79),Z4739,(R (R Z7759 u98 98) u108 108),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R (R Z5309 u20 20) u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2877,Z6280,Z2877,Z2877⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4028,Z7258,(R (R Z272 u22 22) u38 38)⟩,⟨Z1016,Z4878,Z1016,Z1016⟩,⟨Z2040,(R Z5660 u120 120),Z2040,Z2040⟩,⟨(R Z3118 u108 108),Z6500,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z429,(R Z4204 u20 20),(R (R (R Z7496 u88 88) u89 89) u108 108),Z429⟩,⟨(R u26 Z1300 26),Z5006,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2261,Z5864,Z2261,Z2261⟩,⟨(R (R Z3316 u120 120) u126 126),Z6753,(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4507,(R (R Z7623 u89 89) u108 108),(R u15 Z630 15)⟩,⟨Z1469,Z5167,Z1469,Z1469⟩,⟨(R Z2502 u108 108),(R Z6120 u89 89),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3566,Z6975,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,Z7190,(R u65 Z116 65)⟩,⟨(R u79 Z788 79),Z4763,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5453 u126 126),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u113 Z2946 113),Z6340,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4064,Z7291,Z300⟩,⟨(R Z1075 u117 117),(R (R Z4902 u120 120) u126 126),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2096,(R Z5704 u126 126),Z2096,Z2096⟩,⟨(R Z3198 u54 54),(R (R Z6552 u98 98) u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4248 u20 20),(R Z7519 u88 88),(R u106 Z498 106)⟩,⟨Z1355,(R Z5046 u126 126),Z1355,Z1355⟩,⟨Z2327,Z5962,Z2327,Z2327⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩,⟨⟨Z680,(R Z4550 u126 126),(R Z7648 u98 98),Z680⟩,⟨Z1510,(R (R Z5191 u120 120) u126 126),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6176,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3617,(R Z7030 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R (R Z7085 u88 88) u98 98),(R u1 Z7 1)⟩,⟨Z718,Z4688,Z7697,Z718⟩,⟨Z1627,(R Z5252 u20 20),Z1627,Z1627⟩,⟨(R u113 Z2623 113),(R Z6214 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3878,(R Z7220 u89 89),(R u100 Z180 100)⟩,⟨Z917,Z4808,Z917,Z917⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5506 u120 120),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u127 Z3056 127),(R Z6402 u89 89),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z363,(R Z4120 u126 126),(R Z7359 u98 98),Z363⟩,⟨Z1167,(R Z4933 u20 20),Z1167,Z1167⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5750 u120 120),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3250 127),Z6644,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z574,Z4426,(R (R Z7558 u88 88) u108 108),Z574⟩,⟨Z1401,(R (R Z5072 u20 20) u126 126),Z1401,Z1401⟩,⟨Z2378,Z6036,Z2378,Z2378⟩,⟨Z3454,(R Z6904 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,Z7111,(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R Z4721 u120 120),Z7729,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5291 u20 20) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),Z6248,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u20 20),(R Z7243 u108 108),(R u65 Z233 65)⟩,⟨Z966,Z4845,Z966,Z966⟩,⟨Z2010,Z5643,Z2010,Z2010⟩,⟨Z3093,Z6460,Z3093,Z3093⟩⟩,⟨⟨Z401,Z4176,(R Z7439 u108 108),Z401⟩,⟨(R u26 Z1242 26),Z4987,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2211,(R Z5837 u126 126),Z2211,Z2211⟩,⟨(R u63 Z3266 63),Z6720,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z605,Z4472,(R Z7585 u89 89),Z605⟩,⟨(R Z1441 u90 90),Z5133,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3505,(R (R Z6949 u88 88) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,Z7157,(R u65 Z64 65)⟩,⟨(R u15 Z760 15),Z4746,Z7786,(R u15 Z760 15)⟩,⟨(R u100 Z1797 100),Z5431,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2882 u54 54),Z6292,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u102 Z277 102),Z4036,Z7266,(R u102 Z277 102)⟩,⟨Z1020,Z4889,Z1020,Z1020⟩,⟨(R (R Z2053 u36 36) u38 38),Z5685,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3123 u108 108),Z6520,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4212 u20 20),(R (R Z7502 u88 88) u98 98),(R u65 Z447 65)⟩,⟨(R u26 Z1304 26),Z5010,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5868 u126 126),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3320,Z6763,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),Z4522,(R Z7631 u89 89),(R u79 Z646 79)⟩,⟨Z1483,Z5178,Z1483,Z1483⟩,⟨(R u49 Z2509 49),(R Z6130 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3575,Z6985,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7197 u108 108),(R u65 Z127 65)⟩,⟨(R u79 Z792 79),(R Z4767 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R Z5461 u120 120),Z1885,Z1885⟩,⟨Z2965,(R Z6356 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),Z4076,(R (R Z7310 u88 88) u98 98),(R u15 Z315 15)⟩,⟨(R u86 Z1110 86),Z4908,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2108 u42 42),Z5726,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3202 u54 54),(R Z6566 u98 98),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z512,Z4322,(R (R Z7524 u88 88) u98 98),Z512⟩,⟨Z1362,(R Z5051 u120 120),Z1362,Z1362⟩,⟨Z2339,(R Z5978 u89 89),Z2339,Z2339⟩,⟨Z3380,Z6831,Z3380,Z3380⟩⟩,⟨⟨Z691,Z4630,(R Z7662 u108 108),Z691⟩,⟨(R u26 Z1519 26),(R Z5211 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2543 49),(R Z6182 u89 89),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3632,(R Z7040 u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7092 u88 88),(R u1 Z18 1)⟩,⟨Z722,Z4696,Z7704,Z722⟩,⟨Z1631,(R Z5256 u20 20),Z1631,Z1631⟩,⟨(R u113 Z2634 113),Z6222,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z184,Z3882,(R Z7224 u89 89),Z184⟩,⟨(R Z940 u20 20),(R Z4812 u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5595 u120 120),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u127 Z3063 127),(R (R Z6412 u89 89) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z372,Z4138,(R Z7399 u88 88),Z372⟩,⟨(R Z1177 u88 88),Z4953,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨(R u127 Z3254 127),Z6664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z583,Z4446,(R (R Z7568 u89 89) u98 98),Z583⟩,⟨(R u26 Z1410 26),Z5097,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6048 u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3462,Z6908,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7123 u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z4726 u120 120) u126 126),(R Z7740 u98 98),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5301 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6256 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z4000,(R Z7248 u98 98),Z244⟩,⟨Z999,Z4851,Z999,Z999⟩,⟨Z2024,Z5648,Z2024,Z2024⟩,⟨Z3097,(R Z6473 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R Z405 u88 88),Z4182,(R Z7469 u108 108),(R Z405 u88 88)⟩,⟨(R u26 Z1292 26),Z4991,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2236 u108 108),(R Z5856 u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3270 63),Z6731,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4494,(R (R (R Z7592 u89 89) u98 98) u108 108),(R Z614 u108 108)⟩,⟨Z1445,(R Z5137 u126 126),Z1445,Z1445⟩,⟨Z2467,Z6100,Z2467,Z2467⟩,⟨Z3524,(R Z6955 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3774,Z7173,(R Z87 u98 98)⟩,⟨(R u15 Z764 15),(R Z4750 u126 126),(R Z7811 u108 108),(R u15 Z764 15)⟩,⟨(R u100 Z1801 100),Z5439,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2912,Z6304,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z285 86),Z4044,Z7274,(R u86 Z285 86)⟩,⟨Z1037,(R Z4893 u126 126),Z1037,Z1037⟩,⟨(R u102 Z2060 102),(R Z5695 u120 120),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3127 63),(R Z6534 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4232 u20 20),(R (R Z7507 u88 88) u108 108),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),Z5032,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2302,(R (R Z5872 u120 120) u126 126),Z2302,Z2302⟩,⟨Z3325,(R Z6794 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),Z4534,Z7636,(R u79 Z657 79)⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6144,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3591,(R Z6994 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3856,(R (R Z7205 u88 88) u98 98),Z139⟩,⟨Z811,(R Z4773 u20 20),Z811,Z811⟩,⟨(R Z1896 u38 38),Z5486,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2986 u42 42),(R (R Z6362 u88 88) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z4092,(R Z7320 u89 89),(R u79 Z331 79)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z4916,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R u106 Z2115 106),Z5730,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3234 63),Z6580,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4346,(R (R Z7528 u88 88) u98 98),(R u15 Z531 15)⟩,⟨Z1375,(R (R Z5055 u120 120) u126 126),Z1375,Z1375⟩,⟨Z2344,Z5986,Z2344,Z2344⟩,⟨Z3399,Z6838,Z3399,Z3399⟩⟩,⟨⟨Z697,(R Z4640 u120 120),Z7672,Z697⟩,⟨(R u86 Z1540 86),(R (R Z5219 u20 20) u120 120),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2550 49),Z6190,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3639,Z7046,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R (R Z7097 u89 89) u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z730 15),Z4704,Z7712,(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),(R Z5263 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2647,Z6232,Z2647,Z2647⟩⟩,⟨⟨Z188,Z3886,Z7231,Z188⟩,⟨Z950,Z4833,Z950,Z950⟩,⟨Z1980,(R Z5605 u120 120),Z1980,Z1980⟩,⟨Z3082,(R (R Z6430 u89 89) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z378,Z4146,(R Z7404 u88 88),Z378⟩,⟨Z1190,Z4962,Z1190,Z1190⟩,⟨Z2197,Z5828,Z2197,Z2197⟩,⟨(R u127 Z3258 127),(R Z6680 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z588,Z4456,(R Z7574 u89 89),Z588⟩,⟨Z1427,(R Z5101 u126 126),Z1427,Z1427⟩,⟨Z2401,Z6059,Z2401,Z2401⟩,⟨Z3467,Z6913,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7129 u98 98),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4733,(R Z7751 u98 98),(R u79 Z751 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5305 u20 20),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2850 127),Z6268,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4008,(R (R Z7252 u98 98) u108 108),(R Z268 u22 22)⟩,⟨Z1006,(R Z4856 u120 120),Z1006,Z1006⟩,⟨Z2029,(R Z5652 u126 126),Z2029,Z2029⟩,⟨Z3108,Z6492,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),(R Z4188 u126 126),(R (R (R Z7491 u88 88) u89 89) u98 98),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),(R Z4999 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2241,(R Z5860 u120 120),Z2241,Z2241⟩,⟨(R u63 Z3274 63),Z6744,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z618,(R Z4502 u120 120),(R (R Z7613 u89 89) u108 108),Z618⟩,⟨Z1464,(R Z5145 u120 120),Z1464,Z1464⟩,⟨Z2477,Z6108,Z2477,Z2477⟩,⟨Z3543,(R (R Z6961 u89 89) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7181,(R u1 Z100 1)⟩,⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1854 100),Z5443,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2929 49),(R Z6312 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4052,(R Z7283 u108 108),(R u86 Z290 86)⟩,⟨(R u86 Z1051 86),(R Z4898 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z5700,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3163 127),(R Z6544 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z486,(R Z4240 u20 20),(R (R Z7512 u88 88) u98 98),Z486⟩,⟨(R u26 Z1314 26),Z5042,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2315,Z5950,Z2315,Z2315⟩,⟨Z3351,(R Z6805 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4542 u120 120),Z7640,Z669⟩,⟨Z1503,(R Z5187 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2520 49),Z6168,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3613,Z7008,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,(R (R Z7210 u88 88) u108 108),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4780 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5497,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3024 63),(R Z6375 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4104,(R Z7338 u108 108),(R u79 Z341 79)⟩,⟨Z1129,(R Z4920 u126 126),Z1129,Z1129⟩,⟨Z2125,(R Z5740 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3239 63),Z6600,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4356,(R Z7539 u88 88),(R u79 Z545 79)⟩,⟨(R Z1390 u89 89),(R Z5061 u20 20),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨Z3420,(R Z6877 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z706,(R Z4648 u126 126),(R Z7681 u108 108),Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5239 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6198,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3647,Z7057,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R (R Z7082 u88 88) u89 89),(R u1 Z4 1)⟩,⟨Z714,(R Z4682 u120 120),(R Z7693 u98 98),Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5246 u20 20) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6208,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z175,Z3874,(R Z7216 u89 89),Z175⟩,⟨(R (R Z887 u20 20) u22 22),Z4801,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1954 102),(R Z5503 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3049 127),(R Z6392 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4114,Z7352,Z353⟩,⟨Z1153,(R Z4929 u20 20),Z1153,Z1153⟩,⟨(R u106 Z2172 106),(R Z5747 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3247 63),Z6620,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4366 u126 126),(R Z7551 u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1397 26),(R Z5069 u20 20),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6028,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3437,Z6895,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7104 u89 89),(R u65 Z27 65)⟩,⟨(R u15 Z737 15),Z4716,(R Z7723 u108 108),(R u15 Z737 15)⟩,⟨Z1659,(R Z5286 u20 20),Z1659,Z1659⟩,⟨(R u100 Z2683 100),(R Z6242 u89 89),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R Z7238 u98 98),(R u1 Z213 1)⟩,⟨Z962,Z4838,Z962,Z962⟩,⟨Z2001,Z5639,Z2001,Z2001⟩,⟨Z3088,Z6452,Z3088,Z3088⟩⟩,⟨⟨Z392,Z4170,(R Z7416 u89 89),Z392⟩,⟨(R u26 Z1236 26),Z4980,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2205,(R Z5834 u126 126),Z2205,Z2205⟩,⟨(R u127 Z3263 127),Z6713,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z599,(R Z4466 u126 126),(R Z7582 u89 89),Z599⟩,⟨Z1438,Z5125,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6068,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3496,(R (R Z6946 u88 88) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7144,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),Z4740,(R (R Z7762 u98 98) u108 108),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R (R Z5310 u20 20) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2878,Z6282,Z2878,Z2878⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4030,Z7259,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1017 u88 88),Z4879,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2050,Z5661,Z2050,Z2050⟩,⟨(R Z3120 u108 108),Z6508,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4206 u20 20),(R (R Z7498 u88 88) u89 89),(R u65 Z434 65)⟩,⟨(R u26 Z1301 26),Z5007,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5865 u126 126),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3317,Z6757,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),Z4508,(R (R Z7624 u89 89) u108 108),(R u15 Z632 15)⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨(R Z2503 u108 108),Z6122,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3569,(R Z6977 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z7191,(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z4764,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5458,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u113 Z2952 113),Z6347,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4070,(R (R Z7307 u88 88) u89 89),(R u15 Z308 15)⟩,⟨(R u86 Z1107 86),(R Z4903 u126 126),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2104 u42 42),(R Z5705 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3199 u54 54),(R Z6556 u98 98),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4250 u20 20) u126 126),(R Z7521 u88 88),(R u106 Z500 106)⟩,⟨Z1356,Z5047,Z1356,Z1356⟩,⟨Z2328,Z5964,Z2328,Z2328⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩,⟨⟨Z688,(R Z4552 u126 126),(R Z7649 u98 98),Z688⟩,⟨(R u26 Z1512 26),(R Z5192 u126 126),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2537 113),(R Z6178 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3618,Z7031,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7088 u88 88),(R u1 Z8 1)⟩,⟨Z719,(R Z4690 u126 126),Z7699,Z719⟩,⟨Z1628,(R Z5253 u20 20),Z1628,Z1628⟩,⟨(R u113 Z2624 113),(R Z6216 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z181,Z3879,(R Z7221 u89 89),Z181⟩,⟨Z934,Z4809,Z934,Z934⟩,⟨(R u118 (R u102 Z1964 102) 118),(R (R Z5507 u120 120) u126 126),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u127 Z3057 127),(R Z6404 u89 89),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z365,(R Z4122 u20 20),(R Z7378 u108 108),Z365⟩,⟨Z1168,(R (R Z4934 u20 20) u120 120),Z1168,Z1168⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z5751 u120 120) u126 126),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3251 127),Z6652,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z579,Z4428,(R (R Z7560 u88 88) u108 108),Z579⟩,⟨Z1404,Z5089,Z1404,Z1404⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6038,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3456,Z6905,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R Z7118 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R Z4722 u120 120),Z7731,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5298 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6250,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3990,Z7244,(R u65 Z237 65)⟩,⟨Z967,(R Z4846 u120 120),Z967,Z967⟩,⟨Z2015,(R Z5644 u120 120),Z2015,Z2015⟩,⟨Z3094,Z6464,Z3094,Z3094⟩⟩,⟨⟨(R Z402 u88 88),(R Z4178 u120 120),Z7443,(R Z402 u88 88)⟩,⟨(R u26 Z1289 26),(R Z4988 u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2212,Z5853,Z2212,Z2212⟩,⟨(R u63 Z3267 63),(R Z6721 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z608,Z4482,(R Z7587 u89 89),Z608⟩,⟨(R Z1442 u90 90),Z5134,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2454,Z6088,Z2454,Z2454⟩,⟨Z3506,(R Z6951 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R Z7164 u108 108),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),Z4747,(R Z7787 u108 108),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),Z5432,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2883 u54 54),(R Z6295 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4038 u120 120),(R Z7267 u108 108),(R u86 Z281 86)⟩,⟨(R Z1021 u88 88),Z4890,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2055 u36 36),(R Z5686 u126 126),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3124,Z6522,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4222 u20 20),(R Z7503 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1305 26),(R Z5011 u126 126),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R Z5869 u120 120),Z2295,Z2295⟩,⟨Z3321,(R Z6774 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),Z4524,(R Z7633 u98 98),(R u79 Z647 79)⟩,⟨(R Z1494 u89 89),Z5179,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨(R u49 Z2510 49),(R Z6132 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3578,Z6986,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R (R Z7202 u88 88) u89 89),(R u65 Z128 65)⟩,⟨(R u79 Z793 79),(R Z4769 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,Z5462,Z1886,Z1886⟩,⟨(R u26 Z2972 26),(R Z6358 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4078,(R Z7313 u88 88),(R u15 Z318 15)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4909,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u106 Z2110 106),Z5727,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3203 u54 54),(R Z6567 u98 98),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z518 15),Z4326,(R (R Z7525 u88 88) u98 98),(R u15 Z518 15)⟩,⟨Z1363,Z5052,Z1363,Z1363⟩,⟨Z2340,(R Z5980 u89 89),Z2340,Z2340⟩,⟨Z3392,Z6832,Z3392,Z3392⟩⟩,⟨⟨Z692,Z4634,(R Z7668 u108 108),Z692⟩,⟨(R u86 Z1528 86),(R Z5214 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2544 49),(R Z6184 u89 89),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3633,Z7042,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7094 u88 88),(R u65 Z19 65)⟩,⟨Z723,(R Z4698 u120 120),Z7706,Z723⟩,⟨Z1644,(R (R Z5257 u20 20) u126 126),Z1644,Z1644⟩,⟨(R u113 Z2635 113),Z6224,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3883,(R Z7226 u89 89),(R u100 Z185 100)⟩,⟨(R Z941 u20 20),Z4826,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5596,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z3071,(R Z6416 u89 89),Z3071,Z3071⟩⟩,⟨⟨Z374,Z4140,(R Z7400 u88 88),Z374⟩,⟨(R Z1179 u88 88),Z4954,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,(R Z5825 u120 120),Z2191,Z2191⟩,⟨(R u127 Z3255 127),Z6669,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z585,Z4448,(R Z7569 u89 89),Z585⟩,⟨Z1413,Z5098,Z1413,Z1413⟩,⟨(R u106 Z2387 106),(R Z6052 u89 89),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3463,Z6910,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7124,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R (R Z4728 u120 120) u126 126),(R (R Z7743 u98 98) u108 108),(R u79 Z748 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5302 u20 20) u126 126),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z6260,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z4002,(R Z7249 u98 98),Z247⟩,⟨Z1000,Z4853,Z1000,Z1000⟩,⟨Z2025,(R Z5649 u126 126),Z2025,Z2025⟩,⟨Z3099,(R Z6474 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z406,Z4183,(R Z7482 u108 108),Z406⟩,⟨(R u26 Z1293 26),Z4996,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2237 u108 108),(R Z5857 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3271 63),(R Z6734 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4496,(R (R Z7593 u89 89) u98 98),(R Z615 u108 108)⟩,⟨(R Z1446 u90 90),Z5140,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2471,Z6102,Z2471,Z2471⟩,⟨Z3525,(R Z6958 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R Z7174 u88 88),Z88⟩,⟨(R u15 Z765 15),(R Z4751 u20 20),(R Z7824 u108 108),(R u15 Z765 15)⟩,⟨Z1817,(R Z5440 u120 120),Z1817,Z1817⟩,⟨(R u49 Z2920 49),Z6306,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4046 u126 126),Z7275,(R u86 Z287 86)⟩,⟨(R Z1044 u22 22),Z4894,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u100 Z2061 100),(R Z5697 u126 126),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3128 63),(R Z6536 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4234 u20 20),(R Z7508 u88 88),(R u26 Z471 26)⟩,⟨(R u26 Z1310 26),(R Z5033 u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2303,Z5890,Z2303,Z2303⟩,⟨Z3326,(R Z6795 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),Z4536,Z7637,(R u79 Z658 79)⟩,⟨(R Z1499 u89 89),(R Z5184 u120 120),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u49 Z2516 49),(R Z6152 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3593,(R (R Z6996 u98 98) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7206 u88 88),Z141⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4776 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5487 u126 126),Z1897,Z1897⟩,⟨(R u106 Z2994 106),(R (R Z6363 u88 88) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4098,(R Z7321 u89 89),(R u79 Z334 79)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z4917,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R u106 Z2116 106),(R Z5731 u126 126),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3235 63),(R Z6584 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4348,(R (R Z7530 u88 88) u98 98),(R u79 Z539 79)⟩,⟨Z1376,(R Z5056 u126 126),Z1376,Z1376⟩,⟨Z2345,Z5988,Z2345,Z2345⟩,⟨Z3403,(R (R Z6843 u98 98) u108 108),Z3403,Z3403⟩⟩,⟨⟨Z702,Z4642,(R Z7673 u108 108),Z702⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5220 u20 20),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2551 49),Z6192,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3641,(R Z7048 u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7098 u89 89),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),(R Z4708 u126 126),(R Z7713 u108 108),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),(R Z5264 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2668 u36 36),Z6234,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z194,Z3958,(R Z7233 u108 108),Z194⟩,⟨Z951,Z4834,Z951,Z951⟩,⟨Z1981,Z5606,Z1981,Z1981⟩,⟨Z3083,(R (R Z6432 u89 89) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z379,Z4148,(R (R Z7406 u88 88) u108 108),Z379⟩,⟨Z1191,(R Z4963 u120 120),Z1191,Z1191⟩,⟨Z2198,(R Z5829 u120 120),Z2198,Z2198⟩,⟨(R u127 Z3259 127),(R Z6688 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z589,(R Z4458 u120 120),(R Z7577 u89 89),Z589⟩,⟨Z1428,Z5115,Z1428,Z1428⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6060,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,Z6916,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7130 u98 98),(R u1 Z41 1)⟩,⟨(R u79 Z752 79),(R Z4734 u20 20),(R Z7753 u98 98),(R u79 Z752 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5306 u20 20) u126 126),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4018,(R Z7253 u98 98),(R Z269 u38 38)⟩,⟨Z1010,Z4857,Z1010,Z1010⟩,⟨Z2030,Z5655,Z2030,Z2030⟩,⟨Z3110,(R Z6494 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z421 1),(R Z4194 u20 20),(R (R Z7492 u88 88) u89 89),(R u1 Z421 1)⟩,⟨(R u26 Z1297 26),Z5000,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2248,(R (R Z5861 u120 120) u126 126),Z2248,Z2248⟩,⟨(R u127 Z3296 127),Z6747,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4504 u120 120),(R Z7615 u89 89),(R u15 Z619 15)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨Z2478,Z6112,Z2478,Z2478⟩,⟨Z3546,(R Z6967 u89 89),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z7183 u108 108),(R u1 Z103 1)⟩,⟨(R u79 Z785 79),Z4757,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1863 100),Z5449,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2932 49),Z6320,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4054 u20 20),(R Z7284 u108 108),(R u102 Z291 102)⟩,⟨(R u86 Z1052 86),Z4899,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2071 102),(R Z5701 u126 126),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3166 127),(R Z6546 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4242 u20 20) u120 120),(R Z7515 u88 88),(R u106 Z489 106)⟩,⟨Z1341,Z5043,Z1341,Z1341⟩,⟨Z2318,Z5954,Z2318,Z2318⟩,⟨Z3352,(R Z6811 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z671,(R Z4544 u120 120),Z7642,Z671⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R Z7017 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3864,(R Z7211 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4781 u20 20) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,(R Z5498 u126 126),Z1912,Z1912⟩,⟨(R u63 Z3025 63),(R (R Z6383 u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4106,Z7340,(R u79 Z343 79)⟩,⟨Z1130,(R Z4922 u20 20),Z1130,Z1130⟩,⟨Z2128,Z5741,Z2128,Z2128⟩,⟨(R u63 Z3240 63),Z6608,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4358 u120 120),(R (R Z7541 u88 88) u108 108),(R u79 Z550 79)⟩,⟨Z1392,(R Z5062 u20 20),Z1392,Z1392⟩,⟨Z2352,Z6000,Z2352,Z2352⟩,⟨Z3432,Z6884,Z3432,Z3432⟩⟩,⟨⟨Z708,Z4674,(R Z7688 u98 98),Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5241 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2606 49),Z6200,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3649,(R Z7063 u108 108),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7083 u88 88),(R u1 Z5 1)⟩,⟨Z715,(R Z4684 u120 120),(R Z7694 u98 98),Z715⟩,⟨Z1606,(R Z5247 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6210,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3875,(R (R Z7217 u89 89) u98 98),(R u100 Z176 100)⟩,⟨(R u86 Z902 86),Z4802,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5504,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z3050 127),(R Z6399 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z356,Z4116,(R Z7355 u98 98),Z356⟩,⟨Z1154,(R Z4931 u20 20),Z1154,Z1154⟩,⟨(R u106 Z2181 106),Z5748,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3248 127),Z6628,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z562,(R Z4368 u126 126),(R (R Z7552 u88 88) u108 108),Z562⟩,⟨(R u26 Z1398 26),(R (R Z5070 u20 20) u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2375 106),Z6032,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3451,(R Z6896 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7106 u89 89),(R u65 Z28 65)⟩,⟨(R u15 Z741 15),(R Z4718 u126 126),(R Z7724 u108 108),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5288 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2693 100),(R Z6244 u89 89),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3980,Z7239,(R u65 Z227 65)⟩,⟨Z964,Z4841,Z964,Z964⟩,⟨Z2002,(R Z5640 u120 120),Z2002,Z2002⟩,⟨Z3091,(R Z6454 u98 98),Z3091,Z3091⟩⟩,⟨⟨Z397,Z4172,Z7423,Z397⟩,⟨(R u26 Z1238 26),Z4983,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2209,(R Z5835 u120 120),Z2209,Z2209⟩,⟨Z3264,Z6714,Z3264,Z3264⟩⟩,⟨⟨Z602,(R Z4468 u126 126),(R (R Z7583 u89 89) u108 108),Z602⟩,⟨Z1439,(R Z5126 u126 126),Z1439,Z1439⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6080,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3498,(R Z6947 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7146,(R u65 Z62 65)⟩,⟨Z758,Z4743,(R Z7765 u98 98),Z758⟩,⟨(R Z1789 u36 36),(R (R (R Z5311 u20 20) u120 120) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2880 u54 54),Z6284,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z275,Z4032,(R Z7260 u108 108),Z275⟩,⟨(R Z1018 u88 88),Z4881,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5662 u126 126),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3121 u108 108),Z6512,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4208 u20 20),(R (R Z7500 u88 88) u89 89),(R u65 Z437 65)⟩,⟨(R u26 Z1302 26),Z5008,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5866 u120 120),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3318,(R Z6759 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z4510 u126 126),(R (R Z7626 u89 89) u108 108),(R u15 Z634 15)⟩,⟨Z1471,(R Z5169 u120 120),Z1471,Z1471⟩,⟨Z2504,Z6124,Z2504,Z2504⟩,⟨Z3572,(R Z6982 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R Z7192 u98 98),(R u65 Z118 65)⟩,⟨(R u79 Z790 79),(R Z4765 u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z5459,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u113 Z2955 113),(R (R Z6352 u88 88) u89 89),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4072,(R Z7308 u88 88),(R u15 Z309 15)⟩,⟨(R u86 Z1108 86),(R Z4904 u20 20),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2105 u42 42),(R (R Z5706 u120 120) u126 126),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3200,(R Z6558 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4252 u20 20) u126 126),(R (R Z7522 u88 88) u98 98),(R u106 Z503 106)⟩,⟨Z1357,Z5049,Z1357,Z1357⟩,⟨Z2331,Z5966,Z2331,Z2331⟩,⟨Z3375,(R Z6824 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z689,Z4626,(R Z7651 u98 98),Z689⟩,⟨(R u26 Z1513 26),(R Z5209 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2538 113),(R Z6179 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3619,Z7033,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R (R Z7090 u88 88) u108 108),(R u1 Z9 1)⟩,⟨Z720,(R Z4692 u126 126),(R Z7700 u108 108),Z720⟩,⟨Z1629,(R Z5254 u20 20),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6218,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3880,(R (R Z7222 u89 89) u108 108),(R u100 Z182 100)⟩,⟨Z935,(R Z4810 u120 120),Z935,Z935⟩,⟨(R u102 Z1965 102),(R Z5508 u126 126),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z3061 127),(R Z6408 u89 89),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,(R Z4124 u20 20),(R Z7391 u108 108),Z366⟩,⟨Z1174,(R Z4935 u20 20),Z1174,Z1174⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5752 u126 126),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3252 127),(R Z6656 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z580,Z4438,(R Z7565 u88 88),Z580⟩,⟨(R u26 Z1406 26),Z5090,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u106 Z2381 106),Z6040,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3458,Z6906,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z7119,(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R Z4723 u120 120),(R Z7734 u98 98),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5299 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6252,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3992,Z7245,(R u65 Z238 65)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨Z2016,Z5645,Z2016,Z2016⟩,⟨Z3095,Z6468,Z3095,Z3095⟩⟩,⟨⟨(R Z403 u88 88),(R Z4180 u120 120),(R Z7446 u98 98),(R Z403 u88 88)⟩,⟨(R u26 Z1290 26),Z4989,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2214,(R Z5854 u120 120),Z2214,Z2214⟩,⟨(R u63 Z3268 63),(R Z6726 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z612,Z4484,(R (R Z7589 u89 89) u98 98),Z612⟩,⟨(R Z1443 u90 90),(R Z5135 u120 120),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2465,Z6092,Z2465,Z2465⟩,⟨Z3517,(R Z6952 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R Z7166 u108 108),(R u65 Z67 65)⟩,⟨(R u15 Z762 15),(R Z4748 u120 120),Z7807,(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),Z5437,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2884,(R Z6296 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u102 Z282 102),(R Z4040 u120 120),Z7272,(R u102 Z282 102)⟩,⟨(R Z1022 u88 88),(R Z4891 u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5693,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u63 Z3125 63),Z6524,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z455 u89 89),(R Z4224 u20 20),(R Z7504 u88 88),(R Z455 u89 89)⟩,⟨(R u26 Z1306 26),Z5030,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R (R Z5870 u120 120) u126 126),Z2300,Z2300⟩,⟨Z3323,(R Z6788 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z648 79),Z4530,Z7634,(R u79 Z648 79)⟩,⟨(R Z1495 u89 89),(R Z5180 u120 120),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u49 Z2511 49),Z6136,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3579,(R Z6987 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z7203 u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z794 79),(R Z4771 u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1893 u38 38),(R Z5463 u126 126),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u26 Z2978 26),(R Z6359 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4080,(R (R Z7315 u88 88) u108 108),(R u15 Z320 15)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4910,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u106 Z2112 106),Z5728,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3232 63),(R Z6568 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4328,(R (R (R Z7526 u88 88) u98 98) u108 108),(R u15 Z519 15)⟩,⟨Z1364,(R Z5053 u126 126),Z1364,Z1364⟩,⟨Z2342,Z5982,Z2342,Z2342⟩,⟨Z3395,(R Z6834 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z694,Z4636,Z7669,Z694⟩,⟨Z1529,(R Z5216 u20 20),Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z6186,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3635,(R Z7043 u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7095 u89 89),(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R Z4700 u120 120),(R Z7707 u108 108),(R u15 Z726 15)⟩,⟨Z1645,(R Z5260 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2636 113),Z6230,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3884,Z7227,(R u100 Z186 100)⟩,⟨Z948,Z4827,Z948,Z948⟩,⟨Z1977,Z5602,Z1977,Z1977⟩,⟨Z3079,(R Z6420 u89 89),Z3079,Z3079⟩⟩,⟨⟨Z375,Z4142,(R (R Z7401 u88 88) u98 98),Z375⟩,⟨(R Z1180 u88 88),Z4955,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2192,Z5826,Z2192,Z2192⟩,⟨(R u127 Z3256 127),Z6672,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,Z4452,(R Z7571 u89 89),Z586⟩,⟨Z1425,(R Z5099 u120 120),Z1425,Z1425⟩,⟨(R u102 Z2389 102),Z6056,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3464,Z6911,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,Z7125,(R u1 Z38 1)⟩,⟨(R u79 Z749 79),(R Z4730 u126 126),(R (R Z7749 u98 98) u108 108),(R u79 Z749 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5303 u20 20),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2826 63),Z6262,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z4004,(R Z7250 u98 98),Z249⟩,⟨Z1004,Z4854,Z1004,Z1004⟩,⟨Z2027,(R Z5650 u120 120),Z2027,Z2027⟩,⟨Z3101,(R Z6476 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),Z4184,(R (R Z7489 u88 88) u89 89),(R u1 Z411 1)⟩,⟨(R u26 Z1294 26),Z4997,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2238 u108 108),Z5858,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3272 63),(R Z6735 u89 89),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4498,(R (R Z7596 u89 89) u98 98),(R Z616 u108 108)⟩,⟨Z1447,Z5143,Z1447,Z1447⟩,⟨Z2472,Z6104,Z2472,Z2472⟩,⟨Z3536,(R Z6959 u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z7177,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4753,(R Z7833 u108 108),(R u15 Z766 15)⟩,⟨(R u100 Z1850 100),Z5441,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2921 49),Z6308,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4048 u126 126),Z7277,(R u102 Z288 102)⟩,⟨(R Z1046 u22 22),(R Z4895 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2065,Z5698,Z2065,Z2065⟩,⟨(R u63 Z3140 63),(R Z6538 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4236 u20 20),(R Z7509 u88 88),(R u26 Z473 26)⟩,⟨(R u26 Z1311 26),Z5034,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2304,(R Z5902 u89 89),Z2304,Z2304⟩,⟨Z3327,(R (R Z6796 u88 88) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),Z4538,(R Z7638 u108 108),(R u79 Z659 79)⟩,⟨Z1500,Z5185,Z1500,Z1500⟩,⟨(R u49 Z2517 49),Z6156,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3595,(R Z6997 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z146,Z3860,(R Z7207 u88 88),Z146⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4778 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z5495,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R Z6364 u88 88) u98 98),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z4100,(R Z7325 u89 89),(R u79 Z335 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4918 u120 120),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u106 Z2119 106),Z5738,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3237 63),Z6588,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4350,(R (R Z7534 u88 88) u108 108),(R u79 Z543 79)⟩,⟨(R Z1388 u89 89),(R Z5058 u20 20),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2347,(R Z5990 u98 98),Z2347,Z2347⟩,⟨Z3412,(R Z6844 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z703,Z4644,(R Z7678 u108 108),Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5221 u20 20) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6194 u98 98),Z2594,Z2594⟩,⟨Z3642,Z7050,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R Z7100 u89 89),(R u65 Z24 65)⟩,⟨(R u15 Z732 15),(R Z4710 u120 120),Z7717,(R u15 Z732 15)⟩,⟨Z1655,(R (R Z5265 u20 20) u120 120),Z1655,Z1655⟩,⟨(R (R Z2670 u20 20) u36 36),Z6236,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3959,Z7234,(R u1 Z200 1)⟩,⟨Z952,(R Z4835 u120 120),Z952,Z952⟩,⟨Z1989,(R Z5607 u126 126),Z1989,Z1989⟩,⟨Z3085,(R Z6436 u89 89),Z3085,Z3085⟩⟩,⟨⟨Z380,Z4158,(R Z7410 u88 88),Z380⟩,⟨Z1192,Z4964,Z1192,Z1192⟩,⟨Z2199,Z5830,Z2199,Z2199⟩,⟨(R u127 Z3260 127),Z6692,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z590,(R Z4460 u120 120),(R (R Z7578 u89 89) u98 98),Z590⟩,⟨Z1429,Z5116,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6062 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R Z6927 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z7132 u98 98) u108 108),(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z4736,(R (R Z7754 u98 98) u108 108),(R u79 Z753 79)⟩,⟨Z1765,(R (R Z5307 u20 20) u120 120),Z1765,Z1765⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z6276 u108 108),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4020,(R Z7256 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1011,(R Z4858 u126 126),Z1011,Z1011⟩,⟨Z2038,Z5657,Z2038,Z2038⟩,⟨Z3112,(R Z6496 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z424 1),(R Z4196 u20 20),(R (R Z7493 u88 88) u89 89),(R u1 Z424 1)⟩,⟨(R u26 Z1298 26),(R Z5001 u126 126),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2249,(R Z5862 u126 126),Z2249,Z2249⟩,⟨(R u127 Z3297 127),(R Z6750 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4505,(R Z7617 u89 89),(R u15 Z621 15)⟩,⟨Z1467,(R Z5147 u126 126),Z1467,Z1467⟩,⟨Z2479,(R Z6116 u88 88),Z2479,Z2479⟩,⟨Z3563,Z6971,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,Z7185,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4760,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5450,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u113 Z2940 113),Z6328,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4056 u20 20),(R Z7286 u108 108),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1057 86),(R Z4900 u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u100 Z2074 100),(R Z5702 u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z3175 u117 117) u126 126),(R Z6548 u98 98),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4244 u20 20) u120 120),(R (R Z7517 u88 88) u108 108),(R u106 Z492 106)⟩,⟨Z1343,(R Z5044 u120 120),Z1343,Z1343⟩,⟨Z2319,Z5956,Z2319,Z2319⟩,⟨Z3357,(R (R Z6813 u89 89) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z676,Z4546,(R Z7645 u98 98),Z676⟩,⟨(R u26 Z1506 26),(R Z5189 u126 126),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),Z6172,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3615,Z7026,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3866,(R Z7212 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4782 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1923 u117 117),Z5499,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z3037 63),(R (R Z6384 u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4108,(R Z7343 u98 98),(R u79 Z344 79)⟩,⟨Z1133,(R Z4924 u20 20),Z1133,Z1133⟩,⟨Z2135,Z5743,Z2135,Z2135⟩,⟨(R u63 Z3241 63),(R Z6611 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4360 u120 120),(R Z7545 u88 88),(R u79 Z551 79)⟩,⟨(R Z1393 u89 89),(R Z5065 u20 20),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2358,(R Z6012 u108 108),Z2358,Z2358⟩,⟨Z3433,(R Z6887 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z709,Z4676,(R Z7690 u98 98),Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5243 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),Z6202,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3651,Z7071,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7084 u88 88),(R u1 Z6 1)⟩,⟨Z716,Z4686,(R Z7696 u98 98),Z716⟩,⟨Z1617,(R Z5250 u20 20),Z1617,Z1617⟩,⟨(R u113 Z2622 113),Z6212,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3876,(R Z7218 u89 89),(R u100 Z177 100)⟩,⟨(R (R Z914 u90 90) u114 114),Z4807,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u102 Z1959 102),(R Z5505 u126 126),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3051 127),(R Z6400 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z359,(R Z4118 u126 126),(R (R Z7357 u98 98) u108 108),Z359⟩,⟨Z1155,(R Z4932 u20 20),Z1155,Z1155⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5749 u126 126),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3249 127),Z6640,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z565,Z4424,(R (R Z7557 u88 88) u108 108),Z565⟩,⟨Z1400,(R Z5071 u20 20),Z1400,Z1400⟩,⟨(R u102 Z2376 102),Z6034,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3452,(R Z6903 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,Z7107,(R u65 Z29 65)⟩,⟨(R u79 Z742 79),(R Z4720 u126 126),(R Z7726 u108 108),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5289 u20 20) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2695 u114 114) u120 120),Z6246,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u20 20),Z7241,(R u65 Z232 65)⟩,⟨Z965,Z4843,Z965,Z965⟩,⟨Z2009,Z5641,Z2009,Z2009⟩,⟨Z3092,(R Z6456 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R Z400 u88 88),Z4174,(R Z7429 u108 108),(R Z400 u88 88)⟩,⟨(R u26 Z1241 26),Z4985,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2210,(R (R Z5836 u120 120) u126 126),Z2210,Z2210⟩,⟨(R u63 Z3265 63),Z6719,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z603,Z4470,(R Z7584 u89 89),Z603⟩,⟨Z1440,Z5127,Z1440,Z1440⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3500,(R Z6948 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7147 u108 108),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z4745,Z7775,(R u15 Z759 15)⟩,⟨(R u100 Z1796 100),(R (R Z5312 u20 20) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2881 u54 54),Z6290,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u86 Z276 86),Z4034,Z7264,(R u86 Z276 86)⟩,⟨(R Z1019 u88 88),(R Z4882 u126 126),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5683,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3122 u108 108),(R Z6516 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4210 u20 20),(R Z7501 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1303 26),(R Z5009 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5867 u120 120) u126 126),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),(R Z4512 u126 126),(R Z7629 u89 89),(R u79 Z645 79)⟩,⟨Z1473,Z5170,Z1473,Z1473⟩,⟨(R Z2505 u108 108),Z6128,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3574,Z6983,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,Z7195,(R u65 Z126 65)⟩,⟨(R u79 Z791 79),Z4766,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨(R Z2961 u89 89),(R Z6354 u88 88),(R Z2961 u89 89),(R Z2961 u89 89)⟩⟩,⟨⟨(R u15 Z314 15),Z4074,(R Z7309 u88 88),(R u15 Z314 15)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z4906,(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨(R Z2107 u42 42),(R Z5707 u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3201 u54 54),(R Z6560 u98 98),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z506 u90 90),Z4318,(R (R Z7523 u88 88) u98 98),(R Z506 u90 90)⟩,⟨Z1361,(R Z5050 u126 126),Z1361,Z1361⟩,⟨Z2338,Z5968,Z2338,Z2338⟩,⟨Z3378,(R Z6829 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z690,Z4628,(R Z7655 u108 108),Z690⟩,⟨Z1516,(R Z5210 u20 20),Z1516,Z1516⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z6180 u88 88),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3620,(R Z7039 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R Z7091 u88 88),(R u1 Z12 1)⟩,⟨Z721,Z4694,Z7701,Z721⟩,⟨Z1630,(R (R Z5255 u20 20) u120 120),Z1630,Z1630⟩,⟨(R u113 Z2633 113),Z6220,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3881,(R Z7223 u89 89),(R u100 Z183 100)⟩,⟨(R Z939 u20 20),Z4811,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5587,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u127 Z3062 127),(R (R Z6410 u89 89) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z369,Z4130,(R (R Z7398 u88 88) u89 89),Z369⟩,⟨(R Z1176 u88 88),(R (R Z4936 u20 20) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5823,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3253 127),Z6660,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z581,Z4440,(R Z7567 u89 89),Z581⟩,⟨(R u26 Z1407 26),Z5091,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2383 102),Z6044,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3460,(R Z6907 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7122,Z35⟩,⟨(R u79 Z746 79),(R Z4724 u120 120),(R (R Z7736 u98 98) u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5300 u20 20) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z6254 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3998,Z7247,(R u65 Z239 65)⟩,⟨Z998,(R Z4848 u126 126),Z998,Z998⟩,⟨Z2022,(R Z5647 u120 120),Z2022,Z2022⟩,⟨Z3096,Z6472,Z3096,Z3096⟩⟩,⟨⟨(R Z404 u88 88),Z4181,(R (R Z7448 u98 98) u108 108),(R Z404 u88 88)⟩,⟨(R u26 Z1291 26),(R Z4990 u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u63 Z3269 63),Z6727,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4492,(R (R Z7590 u89 89) u98 98),(R Z613 u108 108)⟩,⟨(R Z1444 u90 90),Z5136,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2466,Z6099,Z2466,Z2466⟩,⟨Z3519,(R (R Z6954 u88 88) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7171,(R u65 Z69 65)⟩,⟨(R u15 Z763 15),Z4749,(R Z7808 u108 108),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),Z5438,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2885 u54 54),(R Z6300 u89 89),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4042,(R Z7273 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1023,Z4892,Z1023,Z1023⟩,⟨(R u102 Z2058 102),Z5694,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3126 63),Z6532,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R Z4230 u20 20),(R Z7505 u88 88),Z459⟩,⟨(R u26 Z1307 26),Z5031,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2301,(R Z5871 u126 126),Z2301,Z2301⟩,⟨Z3324,(R (R Z6793 u88 88) u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z4532,Z7635,(R u79 Z656 79)⟩,⟨(R Z1496 u89 89),Z5181,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u49 Z2514 49),Z6140,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3589,Z6991,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R Z7204 u88 88),(R u65 Z130 65)⟩,⟨Z810,(R Z4772 u20 20),Z810,Z810⟩,⟨(R Z1894 u38 38),Z5484,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u26 Z2983 26),(R Z6360 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4090,(R Z7319 u88 88),(R u79 Z328 79)⟩,⟨(R u86 Z1119 86),Z4915,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 Z2113 106),(R Z5729 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3233 63),Z6572,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4340,(R (R Z7527 u88 88) u98 98),(R u15 Z529 15)⟩,⟨Z1366,(R Z5054 u120 120),Z1366,Z1366⟩,⟨Z2343,Z5984,Z2343,Z2343⟩,⟨Z3397,Z6835,Z3397,Z3397⟩⟩,⟨⟨Z695,(R Z4638 u120 120),Z7670,Z695⟩,⟨(R u86 Z1534 86),(R Z5218 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2549 49),Z6188,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3637,Z7044,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7096 u89 89),(R u65 Z21 65)⟩,⟨(R u15 Z727 15),Z4702,Z7708,(R u15 Z727 15)⟩,⟨Z1648,(R Z5262 u20 20),Z1648,Z1648⟩,⟨Z2645,Z6231,Z2645,Z2645⟩⟩,⟨⟨(R u100 Z187 100),Z3885,(R Z7228 u98 98),(R u100 Z187 100)⟩,⟨Z949,Z4832,Z949,Z949⟩,⟨Z1978,Z5604,Z1978,Z1978⟩,⟨Z3081,(R Z6428 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z377,Z4144,(R Z7403 u88 88),Z377⟩,⟨Z1181,Z4960,Z1181,Z1181⟩,⟨Z2193,(R Z5827 u126 126),Z2193,Z2193⟩,⟨(R u127 Z3257 127),(R Z6676 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z587,Z4454,(R Z7572 u89 89),Z587⟩,⟨Z1426,Z5100,Z1426,Z1426⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6058,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3465,(R Z6912 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,Z7127,(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R Z4732 u126 126),(R Z7750 u98 98),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5304 u20 20) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z6264,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z4006,(R Z7251 u98 98),Z258⟩,⟨Z1005,Z4855,Z1005,Z1005⟩,⟨Z2028,(R (R Z5651 u120 120) u126 126),Z2028,Z2028⟩,⟨Z3106,Z6484,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z414 1),(R Z4186 u126 126),(R (R Z7490 u88 88) u89 89),(R u1 Z414 1)⟩,⟨(R u26 Z1295 26),Z4998,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2240 u108 108),(R Z5859 u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3273 63),Z6737,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4500,(R Z7604 u89 89),(R Z617 u108 108)⟩,⟨Z1452,Z5144,Z1452,Z1452⟩,⟨Z2475,Z6106,Z2475,Z2475⟩,⟨Z3540,(R Z6960 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,Z7179,(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4755,(R Z7847 u108 108),(R u15 Z767 15)⟩,⟨(R u100 Z1851 100),(R Z5442 u126 126),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2926 49),(R Z6310 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4050,(R Z7278 u108 108),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1048 u22 22),Z4896,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z5699 u120 120),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u127 Z3162 127),(R Z6540 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4238 u20 20),(R Z7511 u88 88),(R Z481 u42 42)⟩,⟨(R u26 Z1312 26),(R Z5035 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2312,Z5942,Z2312,Z2312⟩,⟨Z3328,(R (R Z6801 u88 88) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),Z4540,Z7639,(R u79 Z660 79)⟩,⟨(R u26 Z1501 26),(R Z5186 u126 126),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),Z6160,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3596,(R Z7000 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z152,Z3861,(R Z7208 u88 88),Z152⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4779 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5496 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3018,(R Z6372 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4102,Z7332,(R u79 Z340 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4919,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2122,Z5739,Z2122,Z2122⟩,⟨(R u63 Z3238 63),Z6592,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4354,(R Z7538 u88 88),(R u79 Z544 79)⟩,⟨(R Z1389 u89 89),(R Z5060 u20 20),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2348,(R Z5992 u98 98),Z2348,Z2348⟩,⟨Z3417,(R Z6864 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z704,(R Z4646 u126 126),(R Z7679 u108 108),Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5236 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6196 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,Z7052,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7101 u89 89),(R u65 Z25 65)⟩,⟨(R u15 Z734 15),(R Z4712 u120 120),(R Z7718 u108 108),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),(R Z5266 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6238 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3974,Z7235,(R u1 Z201 1)⟩,⟨Z960,Z4836,Z960,Z960⟩,⟨Z1990,Z5628,Z1990,Z1990⟩,⟨Z3086,(R Z6440 u89 89),Z3086,Z3086⟩⟩,⟨⟨Z386,Z4160,(R Z7412 u89 89),Z386⟩,⟨Z1202,(R Z4965 u126 126),Z1202,Z1202⟩,⟨Z2203,(R Z5831 u126 126),Z2203,Z2203⟩,⟨(R u127 Z3261 127),Z6700,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z591,Z4462,(R Z7579 u89 89),Z591⟩,⟨Z1430,Z5123,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,(R Z6932 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7136 u98 98),(R u1 Z43 1)⟩,⟨(R u79 Z754 79),Z4738,(R Z7758 u98 98),(R u79 Z754 79)⟩,⟨Z1783,(R Z5308 u20 20),Z1783,Z1783⟩,⟨Z2866,Z6278,Z2866,Z2866⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4026,Z7257,(R (R Z271 u22 22) u38 38)⟩,⟨Z1012,Z4877,Z1012,Z1012⟩,⟨Z2039,Z5659,Z2039,Z2039⟩,⟨Z3115,Z6497,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R Z4202 u20 20),(R (R Z7494 u88 88) u89 89),(R u1 Z426 1)⟩,⟨(R u26 Z1299 26),Z5004,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2252,(R Z5863 u120 120),Z2252,Z2252⟩,⟨(R u127 Z3300 127),(R Z6751 u89 89),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R Z7622 u89 89),(R u15 Z622 15)⟩,⟨Z1468,Z5166,Z1468,Z1468⟩,⟨(R Z2501 u108 108),(R Z6118 u89 89),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3564,(R Z6972 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R Z7188 u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z787 79),Z4762,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5452,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2943 113),Z6336,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4062,Z7289,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1063,(R Z4901 u120 120),Z1063,Z1063⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨Z3196,(R (R Z6551 u98 98) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z496,(R Z4246 u20 20),(R Z7518 u88 88),Z496⟩,⟨Z1350,Z5045,Z1350,Z1350⟩,⟨Z2326,Z5960,Z2326,Z2326⟩,⟨Z3359,(R Z6817 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z679,Z4548,(R (R Z7647 u98 98) u108 108),Z679⟩,⟨(R u26 Z1507 26),(R Z5190 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2532 113),Z6174,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3616,(R Z7028 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3868,(R Z7214 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4783 u20 20) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1952 102),(R Z5500 u120 120),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z3042,(R Z6387 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z346 79),(R Z4110 u120 120),(R Z7348 u108 108),(R u79 Z346 79)⟩,⟨Z1135,(R Z4925 u20 20),Z1135,Z1135⟩,⟨(R u106 Z2168 106),(R Z5744 u120 120),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3242 63),(R Z6612 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4362,(R (R Z7547 u88 88) u108 108),(R u79 Z555 79)⟩,⟨Z1394,(R Z5067 u20 20),Z1394,Z1394⟩,⟨Z2364,Z6016,Z2364,Z2364⟩,⟨Z3434,(R Z6891 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z710,Z4678,(R Z7691 u98 98),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5244 u20 20) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),Z6204,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3661,(R Z7072 u98 98),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40915 ok40915)
