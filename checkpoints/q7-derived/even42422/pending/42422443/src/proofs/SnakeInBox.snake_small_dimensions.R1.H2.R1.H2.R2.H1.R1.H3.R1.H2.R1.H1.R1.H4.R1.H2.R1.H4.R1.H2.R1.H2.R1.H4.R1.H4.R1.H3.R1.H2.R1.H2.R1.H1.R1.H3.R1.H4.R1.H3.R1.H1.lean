import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s28000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 9150368766067990708240) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 1008919578711539770) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 93467615510536) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 7084387479601361141788) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1062970472298791052) (lf 747674510333100044) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040714415) (lf 120956211920916) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 3539313) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 837764092583641132) (lf 135802102669491) (lf 135802102669491)) (node (lf 134154513055892) (lf 990885382885965866) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130791) (lf 134152767569976) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237069845) (lf 878307492667850806) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 1008923975952810030) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 936856481008582724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719037) (lf 846777890921480248) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3326229) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8043645186436697161744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973254153) (lf 1117015865776078912) (lf 5973254153) (lf 5973254153)) (node (lf 15906726091) (lf 7305739390291907379208) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997286160605188) (lf 3162443) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 774711498374479912) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 76972190007308) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 103365233573926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243022086335799300) (lf 3391869) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 66524816023605) (lf 7896071249239915102252) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 14966898758) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 120959433146436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638229) (lf 1116999922857476160) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044787617948) (lf 1135007169977434164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990891) (lf 1004417079401119814) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 7674728343549600366652) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1220741) (lf 3424553) (lf 1220741) (lf 1220741)) (node (lf 31338833174537) (lf 7084306414808068325404) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698537163) (lf 1008926177660452950) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 8560280116893024223240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3359063) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1134999473396023336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16175079633) (lf 936830092729516052) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 111062083518506) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 774704900767768604) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 1135030262943416364) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 15570821224) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 129755928952906) (lf 2056315) (lf 2056315))) (node (node (lf 778267) (lf 1135043458626453624) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 1117005965339246644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1941733) (lf 990902975072010314) (lf 1941733) (lf 1941733)) (node (lf 2023647) (lf 8117504244514963456060) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 1008901984511967260) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611403) (lf 9127321608) (lf 15906611403) (lf 15906611403)) (node (lf 9298240007368016167084) (lf 7748461250260765179916) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286613) (lf 9150512894450206359592) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 1004423674323501094) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566708) (lf 115460666966066) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 8043618181331607306286) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 860290895269298232) (lf 15101304989) (lf 15101304989)) (node (lf 68727732084845) (lf 16375513176) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564815) (lf 9297915697060171284496) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 1008911881861595190) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 1044943972181147718) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 11611218053) (lf 927820693310439440) (lf 11611218053) (lf 11611218053)) (node (lf 7047012421) (lf 1135030263882940474) (lf 7047012421) (lf 7047012421)) (node (lf 1080992019110461608) (lf 107761266884616) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 8855301932278463594524) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 9396019212) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 6789203541226405904404) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 123156845461548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1099000916034355242) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 114361826410556) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 9150566940944269787182) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 107758515585092) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 7305793459875714990136) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 9298023783451228373008) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094281) (lf 9298276011418640646208) (lf 7047094281) (lf 7047094281)) (node (lf 16846250187) (lf 8707691939896383438856) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246859) (lf 3293515) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971431) (lf 8855211866882985787432) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 1044912086343999500) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011597586640) (lf 11140792358) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537312389) (lf 3506557) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719529) (lf 9150449846254446313516) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 13959299135) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 111063962566726) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730829) (lf 1117005970372755534) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898615964) (lf 1135009369000722484) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7315726437) (lf 122608834773062) (lf 7315726437) (lf 7315726437)) (node (lf 909407) (lf 7453376421863937851452) (lf 909407) (lf 909407)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 1006706695) (lf 1006706695)) (node (lf 1333122667058085896) (lf 8855193845887406506012) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14698504331) (lf 1135030265761988694) (lf 14698504331) (lf 14698504331)) (node (lf 139104127639725) (lf 101164465455116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 3391835) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 1008908582387138600) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080987069898670224) (lf 122605479329812) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 120957688315946) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376981) (lf 878304192388087836) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 864786790262145070) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 15838576735) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 120960238452816) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 702640710196887568) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 1135024762163740724) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 945870277333106768) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 1098981670956761148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2751602697) (lf 3506487) (lf 2751602697) (lf 2751602697)) (node (lf 90068884478223274941366282) (lf 819740897712701468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513093) (lf 882780300131205128) (lf 15906513093) (lf 15906513093)) (node (lf 7584211023) (lf 8117414146134136815628) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512712200) (lf 3195245) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11363716799950966136882) (lf 9298122875837170237480) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482323) (lf 1004400584847409194) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028069) (lf 129754318340146) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107389979) (lf 123158389964846) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 9297996778346138517550) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 122607895248952) (lf 16980353181) (lf 16980353181)) (node (lf 68727329235005) (lf 129757942218856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214830097) (lf 8043555114444149587984) (lf 2214830097) (lf 2214830097)) (node (lf 1876165) (lf 1008919578443104310) (lf 1876165) (lf 1876165)) (node (lf 8121032807) (lf 127558314950744) (lf 8121032807) (lf 8121032807)) (lf 17248952513)))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 1106053) (lf 1106053)) (node (lf 15302230184) (lf 1080943082922737680) (lf 15302230184) (lf 15302230184)) (node (lf 5436399625) (lf 8855365002464456196160) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 115457848393736) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 11611234445) (lf 1008919576698273820) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 846753702135431180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188991568) (lf 6936804515414115024916) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 6863008545114027376684) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 14966784056) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 127555966140476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 1080971125435793466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 9150666020136072118318) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 1044942872669577284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 8707773031077955321912) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 1008923973939544080) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593296392) (lf 9150548944137946316878) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1941613) (lf 7674692286165279014920) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 3440975) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260750) (lf 8855220874082240544808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465169) (lf 12819005460) (lf 5436465169) (lf 5436465169)) (node (lf 7986896947) (lf 134151559610406) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 8855364991469339918380) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003407855819) (lf 14094426194) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 120959567364166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 1135024766928781398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 123158187737140) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 1062958370959122502) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 8707755018878469062716) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 4765048839) (lf 4765048839)) (node (lf 11342766217) (lf 7600833263271384809500) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478159274122) (lf 1117024664016584816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823917) (lf 114358605185036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 3244381) (lf 13892706443) (lf 13892706443)) (node (lf 133053390676114) (lf 1008911880922071080) (lf 133053390676114) (lf 133053390676114)) (node (lf 12470512451469747699730) (lf 1099000914557960212) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867109) (lf 6936804527508742930474) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416360585) (lf 1135014318951071772) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393243) (lf 1116988373152989230) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 16376389748) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 14093582418) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826977) (lf 6420223621556246741008) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 1135026961187029044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 990906273606893648) (lf 6912794663) (lf 6912794663)) (node (lf 8658067521) (lf 9003056046445689634876) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9731907717) (lf 3391803) (lf 9731907717) (lf 9731907717)) (node (lf 129204361732267) (lf 963856087936040988) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513037) (lf 1004417075240370184) (lf 15906513037) (lf 15906513037)) (node (lf 16175194347) (lf 93468420816916) (lf 16175194347) (lf 16175194347))) (node (node (lf 936828446616682632) (lf 3342701) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 1080987067146436648) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443400341) (lf 1004410480452206634) (lf 16443400341) (lf 16443400341)) (node (lf 1135043461982863588) (lf 108863999754296) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698127515) (lf 113254932701236) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 1008911881324724270) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1004417078730031164) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 8560118010396182773810) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805813393) (lf 9297933711458680799248) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 1080987068085960758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161833) (lf 1044956066809110620) (lf 7584161833) (lf 7584161833)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1008906381753237520) (lf 1368103) (lf 1368103)) (node (lf 5973352517) (lf 1008926176184057920) (lf 5973352517) (lf 5973352517)) (node (lf 7315742763) (lf 129751499767816) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992653) (lf 1080987066341130268) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967751) (lf 1004411577950584844) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856721) (lf 9002857866071852417044) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243008891726479364) (lf 3539321) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737953558569) (lf 7084387488397454164012) (lf 35737953558569) (lf 35737953558569)) (node (lf 999917328870719638) (lf 13154115652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 111063828348996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186389) (lf 963877535526600768) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557073053) (lf 864791188308672564) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876163) (lf 1098986074036666436) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 1062950674377670712) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583082487942) (lf 1135030261064368144) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175256455500754599946) (lf 1080987069696573518) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 891787498916200456) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988677) (lf 3227987) (lf 11610988677) (lf 11610988677)) (node (lf 32439284441139) (lf 927833887449972776) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 1004410478975811604) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 97867943788586) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 3539327) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 8855401020266358947884) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 1826904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 114362765934666) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270351) (lf 136354475827320) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 963883575726948404) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 945866978798223434) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 8560199080687033729084) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027415693) (lf 860264503768612872) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 129751768203276) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 7896134297435675148328) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1004410480183771174) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 103366038880306) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 101165808402580) (lf 878307491996762156) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227824150620029098) (lf 8855256906177794457646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843421) (lf 1004413779524010034) (lf 1843421) (lf 1843421)) (node (lf 16846250171) (lf 134154512400466) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826971) (lf 8043537100045640073232) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 1117024657037197364) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1099000918584492112) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 9003056050843736145988) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 1134992876326256668) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906611341) (lf 990866691188293640) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 107762072190996) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 9298275998224501112872) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443285653) (lf 1004417077522071594) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 12348751928) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 131954482479156) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977629) (lf 1008919577906233390) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 891820484734795844) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 9002857882564526833714) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1581217) (lf 7600842263873569800208) (lf 1581217) (lf 1581217)) (node (lf 127008023044231) (lf 9298276005921082507318) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404841) (lf 76974940848136) (lf 132506789404841) (lf 132506789404841)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9297942718657935556624) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 8043744288718243676218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 97865662087176) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 1008908581581832220) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1062970471896088716) (lf 765688908842614796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8855513644349823500462) (lf 127553281785876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3178869) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 864785690750517292) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 1004423674591936554) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130775) (lf 107764756545596) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069837) (lf 123158390030390) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661785629) (lf 8855401021365870575662) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397716005126304) (lf 1004417079266902084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224653501) (lf 8560136028093227171896) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1008911879311458320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7046995977) (lf 1135030264285593664) (lf 7046995977) (lf 7046995977)) (node (lf 15906726059) (lf 7453313342881852227592) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3195211) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 6715389554328785485864) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 122604942458892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919587536) (lf 107763280150566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537312403) (lf 3416479) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 8043645201829859950636) (lf 66524279119913) (lf 66524279119913)) (node (lf 189124053770326) (lf 13557555274) (lf 189124053770326) (lf 189124053770326)) (node (lf 113643491687329514818043960) (lf 127556503011396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914654638221) (lf 1135014321366990912) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730668) (lf 864793387331960884) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925315) (lf 1004418178912763974) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 7748515319844572790844) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 7600815248872875294748) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 9150566962934502342742) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 81373255860236) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301739535) (lf 3424599) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 7084369471799921393704) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101206673) (lf 1004417076045676564) (lf 15101206673) (lf 15101206673)) (node (lf 16846315731) (lf 114360618450986) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 774704902311346204) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 9150666019036560490540) (lf 67623924949035) (lf 67623924949035)) (node (lf 191323345494106) (lf 15570108511) (lf 191323345494106) (lf 191323345494106)) (node (lf 8389615707) (lf 134153975529546) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 6198808649475800924176) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 1135020364117164084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004423676739420234) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 8707800054874742849596) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 8855220867485170778140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832722061) (lf 12818907144) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524332597) (lf 9298086847040151207976) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605092909203) (lf 12819185706) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 11946098738) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378251) (lf 878307492130979886) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026805) (lf 1008908582789791790) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 1004410481391730744) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 127558113624156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1826959) (lf 774698304234946576) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 120952655151192) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 1044949469739286608) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 15369347241) (lf 963849490866274320) (lf 15369347241) (lf 15369347241)) (node (lf 4765294601) (lf 7896134310629814681664) (lf 4765294601) (lf 4765294601)) (node (lf 1117020816129425576) (lf 108860778528776) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 14966423564) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510992464) (lf 6936777493816350752788) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1080958476085526572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254355) (lf 12819251250) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781975) (lf 115461338054716) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 1080987067549089838) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 876647) (lf 122608700555332) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 7674728341350577111096) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 7896134284241535614992) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159817) (lf 8043744299713359953998) (lf 7047159817) (lf 7047159817)) (node (lf 16846250155) (lf 9002839845076273135624) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988683) (lf 3342667) (lf 11610988683) (lf 11610988683)) (node (lf 131403384938639) (lf 9150359772062875484200) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 1062926485121916940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 120957419880486) (lf 1990771) (lf 1990771))) (node (node (lf 1286293) (lf 3539325) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 9298023798844391161900) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 13960208464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 114362497499206) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6936696433977169445004) (lf 1135020368882270286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 927847081589604404) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 990900776048754758) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 7674737350748855124028) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378440712) (lf 9150341751067296202780) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15772246155) (lf 1080987070501879898) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 103363488743436) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745239183) (lf 3490139) (lf 11745239183) (lf 11745239183)) (node (lf 102266796662930) (lf 7600923341861002149928) (lf 102266796662930) (lf 102266796662930)) (node (lf 1728595) (lf 990873288258060308) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 127554758180906) (lf 2007157) (lf 2007157))) (node (node (lf 12416376969) (lf 878307490923020316) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648923) (lf 927837185984856110) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 15839518828) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 127557308317776) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319063) (lf 7084252365015470014480) (lf 1319063) (lf 1319063)) (node (lf 869299194305118368) (lf 123159932780596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274567) (lf 1004418179583852624) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 8560280145480326545468) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061023700435124228) (lf 3211577) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 837755296490618908) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027366541) (lf 1004410478170505224) (lf 14027366541) (lf 14027366541)) (node (lf 7584210991) (lf 8560136003903971360780) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059465) (lf 3244397) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 1008926174573445160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 860290894329774122) (lf 14832787605) (lf 14832787605)) (node (lf 16980582645) (lf 134152364916786) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361555) (lf 107214866432052) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 7600923345159537033262) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353181) (lf 1044936275599810616) (lf 16980353181) (lf 16980353181)) (node (lf 68726792364093) (lf 134155988795496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346525) (lf 1008900884195016720) (lf 4362346525) (lf 4362346525)) (node (lf 1613957) (lf 8043744286519220420662) (lf 1613957) (lf 1613957)) (node (lf 8121032805) (lf 129749620613208) (lf 8121032805) (lf 8121032805)) (lf 17248821441)))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 1138821) (lf 1138821)) (node (lf 125355869667460) (lf 1116971880478572560) (lf 125355869667460) (lf 125355869667460)) (node (lf 7047159879) (lf 8043744292016778559552) (lf 7047159879) (lf 7047159879)) (node (lf 7449976939) (lf 9127526408) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218155) (lf 8043744272225569259548) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300615) (lf 882810539720867852) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107241) (lf 9002839851673342902292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3424633) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 12819333180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 129754989428796) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 1116999922454822970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 9298239972726016966702) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 1062957277017636932) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 8117504242315940200504) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 1008926172962832400) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9298122896727891165262) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 846751502642413576) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11611021453) (lf 3490127) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664227982) (lf 9297942731852075089960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434513) (lf 9932890132) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332435) (lf 6936804525309719674918) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838921751) (lf 3441023) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 9150512896649229615148) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 127556637229126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414155484147122316) (lf 123159933640794) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 1080969471201902644) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1062972120894373958) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 7674755365147364638780) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 9597689991) (lf 9597689991)) (node (lf 15637749927) (lf 1008900885000323100) (lf 15637749927) (lf 15637749927)) (node (lf 14027415749) (lf 1135039062526099568) (lf 14027415749) (lf 14027415749)) (node (lf 16980517101) (lf 9395961868) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222791) (lf 3277149) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322962) (lf 8855301938875533361192) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12470512453668770955282) (lf 12819152934) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 7453313361573549899818) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416458889) (lf 878296496611885096) (lf 12416458889) (lf 12416458889)) (node (lf 102816351084699) (lf 1135002771930906670) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 882810542271004722) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 120960372670546) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 756683905725431824) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 131956428636212) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1044949469739343952) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 891820484265033796) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11342520453) (lf 3440955) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431499) (lf 123155771719708) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611397) (lf 1004418174752014344) (lf 15906611397) (lf 15906611397)) (node (lf 16175194343) (lf 97866467393556) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155233932) (lf 3285391) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772698647) (lf 1117015864165466152) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482309) (lf 1004411579963850794) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 111063023042616) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 113262784528436) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 8855301942174068244526) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 122608163684412) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 8707691962986127622194) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12953329821) (lf 783705503489703952) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 1117015865104990262) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 1062970465587028060) (lf 8121032745) (lf 8121032745)) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 9150404794865009737744) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094341) (lf 8855419045659984740416) (lf 7047094341) (lf 7047094341)) (node (lf 7181262891) (lf 134149546344456) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652990688889487364) (lf 3375433) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906349229) (lf 1117015863360159772) (lf 15906349229) (lf 15906349229)) (node (lf 114912858267791) (lf 909804096918732812) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 8117504222524730900500) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243022086335799314) (lf 3187075) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 66524816023607) (lf 1008908582655574060) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 14966882372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 114362363281476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186381) (lf 981891934036115520) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 927841584031383604) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 1099000917779185732) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 8707854095871248138296) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981128999046) (lf 9150666003643397701648) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328513094792527882) (lf 1117015866715603022) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314407980) (lf 8117459179931387346952) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11611119757) (lf 3277139) (lf 11611119757) (lf 11611119757)) (node (lf 32439150206995) (lf 123156577026088) (lf 32439150206995) (lf 32439150206995)) (node (lf 14027448465) (lf 891794096455729172) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 101166478721066) (lf 16443662547) (lf 16443662547))) (node (node (lf 1761431) (lf 107212047810576) (lf 1761431) (lf 1761431)) (node (lf 16711622825) (lf 1008926174841880620) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 14765514844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 13556711498) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 778273) (lf 138553499082876) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 981897974504865844) (lf 1564847) (lf 1564847)) (node (lf 1908965) (lf 1004418179181199434) (lf 1908965) (lf 1908965)) (node (lf 2056415) (lf 8707773033276978577468) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11208351879) (lf 11208351879)) (node (lf 12416524425) (lf 783712100559470620) (lf 12416524425) (lf 12416524425)) (node (lf 14832722117) (lf 630578720997998600) (lf 14832722117) (lf 14832722117)) (node (lf 139104127590573) (lf 134149814779916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 8043708250025619996712) (lf 33538661834773) (lf 33538661834773)) (node (lf 16309248211) (lf 91265841168422) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681396) (lf 107764085456946) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 101165137297544) (lf 927848737165393964) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150620029082) (lf 7084387489496965791790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 122607492595762) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 14764703832) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237135) (lf 1008898685171728400) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 1135039055815114804) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 122609640079442) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 9003074065242245660740) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 2885787659) (lf 2885787659)) (node (lf 837765199746654346) (lf 7084369465202851627036) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062970472298791108) (lf 1044909887320743944) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943791) (lf 111060607123476) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 7084333445201925619756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184259268) (lf 945860936517435434) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986798679) (lf 120958627840056) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 136352529055796) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 8855364992568851546158) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 139105067049149) (lf 9002947954557074407474) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1843361) (lf 8043564121643404345360) (lf 1843361) (lf 1843361)) (node (lf 1035945575865442498) (lf 1008911882130030650) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 81372987424776) (lf 136904835915945) (lf 136904835915945)) (lf 3293443))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 352291) (lf 819734300642934800) (lf 352291) (lf 352291)) (node (lf 5436399685) (lf 1008923976758116410) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465828) (lf 101164197019656) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 9297996768450533867548) (lf 1417261) (lf 1417261)) (node (lf 1062970472298741900) (lf 9395757068) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3195253) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 927836086473228332) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184144532) (lf 1062942977796333610) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712130743) (lf 108864268189756) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 1080971125167358006) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810925) (lf 1008926174976098350) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564843680) (lf 945863680263340100) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224522429) (lf 8707709980683172020280) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 873778601320824964) (lf 3391773) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 100617059377319) (lf 8855301925681393827856) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159889) (lf 9150666030031676768320) (lf 7047159889) (lf 7047159889)) (node (lf 16040943819) (lf 7748461248061741924360) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940491) (lf 3244363) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 7084324435803647606824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191291231262545068174) (lf 990868890211549196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731837136) (lf 108862791794726) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220755) (lf 3441021) (lf 1220755) (lf 1220755)) (node (lf 66524816023593) (lf 1008911881190506540) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 13556768842) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 129755526299716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386137229) (lf 963883583041880142) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 123157785034804) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 108857557303359) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 882808886963765308) (lf 974959) (lf 974959)))) (node (node (node (lf 1613957) (lf 3506473) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 7895963154052764991516) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 9298140915524447191126) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 7674512144379207122956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 3211609) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 1008906383363850280) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948497) (lf 945837291984273428) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 115460130095146) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 107212853116956) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9298239971626505338924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 191321265094684) (lf 15571083368) (lf 191321265094684) (lf 191321265094684)) (node (lf 8389615675) (lf 115462680232016) (lf 8389615675) (lf 8389615675))) (node (node (lf 778255) (lf 6346382602065745772560) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 123159664312372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007269) (lf 1044946171204460618) (lf 2007269) (lf 2007269)) (node (lf 1958111) (lf 1044938474623008828) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9150368772665060474908) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 14966390792) (lf 15906463885) (lf 15906463885)) (node (lf 7584211051) (lf 9002839847275296391180) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035389081661512728588) (lf 3211625) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 1008923975550156840) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 11409285162) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 120958225186866) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959660571) (lf 123156979630115) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 8855274920576303972398) (lf 35738222026797) (lf 35738222026797)) (node (lf 2072797) (lf 909828286174543928) (lf 2072797) (lf 2072797)) (node (lf 68727329366109) (lf 129757136912476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627507527822) (lf 7600833256674315042832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 122610311200856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 1044956066809086040) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 15369314437) (lf 981863889644191760) (lf 15369314437) (lf 15369314437)) (node (lf 5973352519) (lf 8043708263219759530048) (lf 5973352519) (lf 5973352519)) (node (lf 1117024664621465768) (lf 111059801817096) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 9298023790048298139676) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435743043599) (lf 801717705861644300) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242064) (lf 7674647256766074994708) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1116987273641361452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587159) (lf 14966734898) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 12617187388) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 981891933633462330) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187757) (lf 1117015864568119342) (lf 106115557187757) (lf 106115557187757)) (node (lf 942183) (lf 990899676537126980) (lf 942183) (lf 942183)) (node (lf 139104127525053) (lf 8560172056890246201400) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 1008919575892967440) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593296452) (lf 1008923978100293710) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15772246187) (lf 7231970428395444469768) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3359055) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 7600842277067709333544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 1098983321835044876) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 127554489745446) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 7896134299634698403884) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 13959422032) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 115462009143366) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117288054694580748428) (lf 123159665205334) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 963875879145439284) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1004423676470984774) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 8117459208518689669180) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 1333122668064743432) (lf 774704901304713244) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 129207314800843) (lf 1117015867520909402) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 107761535320076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3178845) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 7896071247040891846696) (lf 133053390700723) (lf 133053390700723)) (node (lf 12470512453668972421186) (lf 1044916484390510612) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 129753781469226) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805747849) (lf 123158389817372) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393267) (lf 123156979679278) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 16376127604) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 129756331606096) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319055) (lf 1008892088101863440) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151800) (lf 1080983764853276724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 114355585351760) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 8707854098070271393852) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9731907719) (lf 3326265) (lf 9731907719) (lf 9731907719)) (node (lf 102816082665643) (lf 864776894657495068) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611409) (lf 909801897895477256) (lf 15906611409) (lf 15906611409)) (node (lf 7449927759) (lf 8117504218126684389388) (lf 7449927759) (lf 7449927759))) (node (node (lf 114909770817673) (lf 3260781) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716799950966136852) (lf 8855419032465845207080) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443400389) (lf 882810541734133802) (lf 16443400389) (lf 16443400389)) (node (lf 16712114405) (lf 103366441533496) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361547) (lf 107215269134388) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 7896071250339426730030) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1099000916973879352) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 134156257230956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 8855211853688846254096) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 1008926175512969270) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 129757338239064) (lf 8121098345) (lf 8121098345)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 15302197380) (lf 1134986279256490000) (lf 15302197380) (lf 15302197380)) (node (lf 5973270537) (lf 1008923977160769600) (lf 5973270537) (lf 5973270537)) (node (lf 8255283307) (lf 120955406614536) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 1008923974744850460) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967755) (lf 882782499154460684) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107217) (lf 7674692292762348781588) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 8855256905078282829868) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 14966816828) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 134153036005436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 1135014320964337722) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 9298276001523035996206) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 8560226100085774745656) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 819750800968704134) (lf 1080987065535823888) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 58829979639883) (lf 1008926177123582030) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930605) (lf 8560136001704948105224) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 3162451) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 819747494782468136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 14966489108) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 8117414160427787976742) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 3473791) (lf 1237139) (lf 1237139)) (node (lf 12953526441) (lf 9298086849239174463532) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675210) (lf 1564760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 129755660517446) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 1116998268757737524) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1099000917913403462) (lf 15906709733) (lf 15906709733)) (node (lf 2105535) (lf 909830484728037436) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 8855211860285916020764) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832771275) (lf 1135043460572610680) (lf 14832771275) (lf 14832771275)) (node (lf 139104396091565) (lf 120955675049996) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892706439) (lf 3293533) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 9150449844055423057960) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698602707) (lf 14966636582) (lf 14698602707) (lf 14698602707)) (node (lf 66528306044981) (lf 7453331375972059414570) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 828750302433935496) (lf 123158389915688) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 138001260109995) (lf 7084369475098456277038) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353243) (lf 1004410480989077554) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 127557442535506) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 7084306408210998558736) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 136354475212852) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1062963868517261392) (lf 16577798375) (lf 16577798375)) (node (lf 8658034753) (lf 1044942872669519940) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11342585993) (lf 3506491) (lf 11342585993) (lf 11342585993)) (node (lf 129205167038635) (lf 1080949679992504348) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672909) (lf 74773166751752) (lf 14832672909) (lf 14832672909)) (node (lf 16175194319) (lf 101165002326036) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155233928) (lf 3375473) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424767508519) (lf 9150666016837537234984) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832672917) (lf 909820589593149482) (lf 14832672917) (lf 14832672917)) (node (lf 8121147507) (lf 114361557975096) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 117660831105076) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9150449847353957941294) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 990895278490615868) (lf 1843423) (lf 1843423)) (node (lf 139105067245789) (lf 9002839868166017318962) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15100813469) (lf 6862972500923845558288) (lf 15100813469) (lf 15100813469)) (node (lf 118211393151111) (lf 1135030263614505014) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 1062977062656868447) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 7600923328666862616592) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383241) (lf 9298140903429819285568) (lf 5436383241) (lf 5436383241)) (node (lf 16040960235) (lf 6936804508817045258248) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997286160605194) (lf 3408201) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15906218125) (lf 1135030261869674524) (lf 15906218125) (lf 15906218125)) (node (lf 131405666967695) (lf 936825694683004940) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419314385) (lf 9002947938064399990804) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243022085866012676) (lf 3219847) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279136297) (lf 9297996777246626889772) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 13289119814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 115461874925636) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506572230797) (lf 123158390112320) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 123157516566580) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 909835982755938374) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 8707908139066776682552) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1155205) (lf 3375401) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 6420223628153316507676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328519691862294538) (lf 1135030265225117774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 8117504215927661133832) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6346382602072256233604) (lf 3293523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 63225878470707) (lf 1080956277062271016) (lf 63225878470707) (lf 63225878470707)) (node (lf 132506252353743) (lf 1004411578487455764) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662515) (lf 103365502009386) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 8855419034664868462636) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956382669815962) (lf 14764728412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 120959835799626) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 221207) (lf 1117024662070427760) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 123159127375924) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 111057050468426) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 7748569363040101335100) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 13355835527) (lf 13355835527)) (node (lf 15637881001) (lf 6862972507520915324956) (lf 15637881001) (lf 15637881001)) (node (lf 15906463941) (lf 666607518017028104) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 6936804511016068513804) (lf 15906676909) (lf 15906676909))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299827) (lf 1008919577503580200) (lf 64325524299827) (lf 64325524299827)) (node (lf 14698569875) (lf 122606687289382) (lf 14698569875) (lf 14698569875)) (node (lf 13724918087124272316468) (lf 111062620389426) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101165808402568) (lf 123158389948460) (lf 101165808402568) (lf 101165808402568)) (node (lf 9224227824150619963546) (lf 7600896323561772761134) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304989) (lf 1004423675128807474) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 15570108504) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564823) (lf 8855193839290336739344) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 1135043453861691444) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 990907373118521426) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 8117504250012521594950) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064430763) (lf 1008906382558543900) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990906280788394124) (lf 1062924286098661384) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040911055) (lf 114359142055956) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1008901985585709100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960373522580) (lf 1004418177033715754) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 138546787147828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 9150512897748741242926) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564942032) (lf 909834883244310596) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719085) (lf 7231970454783723536440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329809) (lf 1008901983706660880) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 9298023806540972556346) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 6936642379230459625480) (lf 136905372803301) (lf 136905372803301)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 417827) (lf 864770297587728400) (lf 417827) (lf 417827)) (node (lf 5973270597) (lf 1080987068354396218) (lf 5973270597) (lf 5973270597)) (node (lf 9150666052579048063144) (lf 103363220307976) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 1008911880116764700) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 12818939916) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 134150351650836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 963864884029063212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1062972119015325738) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 111063291478076) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129505521685) (lf 878307492936286266) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810909) (lf 8855419035764380090414) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 1004418178778546244) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 9002857885863061717048) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3440925) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 9150449830861283524624) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973352457) (lf 9298239982621621616704) (lf 5973352457) (lf 5973352457)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 3260747) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 1008900885805629480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125297806) (lf 1044940126306500620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 114360350015526) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537312403) (lf 3473789) (lf 10537312403) (lf 10537312403)) (node (lf 11511308765289750364200) (lf 8855301941074556616748) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 51133398278219) (lf 14966931530) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955257345633878072) (lf 134153572876356) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572181645) (lf 123159128334414) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 1116994970222805044) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1089999768121016514) (lf 108858027212870) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 974943) (lf 8560172059089269456956) (lf 974943) (lf 974943)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 8043537106642709839900) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772377291) (lf 1080987070233444438) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 93467883945996) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956875) (lf 3359067) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 9150404808059149271080) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353681) (lf 81370236518420) (lf 132506252353681) (lf 132506252353681)) (node (lf 16309182643) (lf 11409227818) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659209) (lf 878301993364799516) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 819750793317351470) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 15839256684) (lf 15101305051) (lf 15101305051)) (node (lf 8255332411) (lf 13959364688) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 6420169578360718196752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 1080981565829988404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876165) (lf 1062960569982378058) (lf 1876165) (lf 1876165)) (node (lf 1958079) (lf 1062952873400926268) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 9297942725255005323292) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832771269) (lf 860290892048072712) (lf 14832771269) (lf 14832771269)) (node (lf 7584211047) (lf 7674692288364302270476) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035389081661512728584) (lf 3178861) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524299797) (lf 8855401018067335692328) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832787653) (lf 14966669354) (lf 14832787653) (lf 14832787653)) (node (lf 16980549875) (lf 127555295051826) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 123156979802158) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 9150422825756193669166) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810589) (lf 101161445818424) (lf 1810589) (lf 1810589)) (node (lf 68727329366077) (lf 134155183489116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 7895981161854204739600) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 9298023804341949300790) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 127550328922200) (lf 1908841) (lf 1908841)) (node (lf 17248952545) (lf 9003074085033454960744) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544100996) (lf 123154966413328) (lf 11544100996) (lf 11544100996)) (node (lf 7047094343) (lf 1008919579114192960) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621449384) (lf 114358336749576) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624369291) (lf 3260741) (lf 13624369291) (lf 13624369291)) (node (lf 12684992683) (lf 7896134290838605381660) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465358) (lf 860288693293219852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 8560090972305744085012) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1135001672419278892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 12819300408) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 120958896275516) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 123158390063162) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 1135030263077634094) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 1004423676336767044) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 8117477220718175928376) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 9150512881256066826256) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532530699875680264) (lf 8855401038958056620110) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 9224444023324234301610) (lf 7305757404690416893960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 3408207) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 1008901985317273640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965263) (lf 1099000914021089292) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 129753513033766) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3383707) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 1008919577772015660) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 14966980688) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 13288276038) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117414157133615939732) (lf 1117010368419266646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 981890277923356724) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 1044943972181205062) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 8560181066288524214332) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 12416524455) (lf 7084324429206577840156) (lf 12416524455) (lf 12416524455)) (node (lf 129206509461643) (lf 1135030266030424154) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177957) (lf 111060070252556) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3195229) (lf 11745222795) (lf 11745222795)) (node (lf 133053122240658) (lf 8043645199630836695080) (lf 133053122240658) (lf 133053122240658)) (node (lf 12470404365078690807826) (lf 1062930883168428052) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306159669) (lf 134151828045866) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12416458901) (lf 1116999920441557020) (lf 12416458901) (lf 12416458901)) (node (lf 103916399583387) (lf 1080959575597154350) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810651) (lf 16375513183) (lf 1810651) (lf 1810651)) (node (lf 16980599003) (lf 134154378182736) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564833) (lf 9297861653864642740240) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 1117012562409111604) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 122609505861712) (lf 7986798631) (lf 7986798631)) (node (lf 8658067569) (lf 8707908141265799938108) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11342520455) (lf 3359035) (lf 11342520455) (lf 11342520455)) (node (lf 96218878664843) (lf 927827290380206108) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832771213) (lf 1004413776705437704) (lf 14832771213) (lf 14832771213)) (node (lf 7449731119) (lf 990868890010189836) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3309933) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 14161584277) (lf 882798991828877354) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 107764488110136) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550643867) (lf 113254932578339) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 8043645202929371578414) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 909830485197799484) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 6936804531906789441586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 9150359758868735950864) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 9150566945342316298294) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642281) (lf 134155384815704) (lf 66528037642281) (lf 66528037642281)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 1597573) (lf 1597573)) (node (lf 15302230148) (lf 7084369458605781860368) (lf 15302230148) (lf 15302230148)) (node (lf 7047012361) (lf 8855401031261475225664) (lf 7047012361) (lf 7047012361)) (node (lf 7315742795) (lf 127552476479496) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3211591) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884139) (lf 1008926173768138780) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858300559) (lf 891789698409218060) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 8560136008302017871892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 9150404810258172526636) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951430) (lf 13154902084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 108864805060676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 927848738507571264) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 837769590141796404) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 1062972120760156228) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 1044936275599753272) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122437) (lf 3162407) (lf 1122437) (lf 1122437)) (node (lf 1035927981531660455) (lf 1117015862554853392) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328519692063694914) (lf 8855419053356566134862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 882780299661443080) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3195219) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 864783491727261736) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 882786897200971796) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 8560136018197622521894) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 136902151184553) (lf 1008923975818592300) (lf 136902151184553) (lf 136902151184553)) (node (lf 8191345281055680184474) (lf 778328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 134153707094086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270359) (lf 131956429316208) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 1135012667535654964) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 936859779543466058) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 8117477222917199183932) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 9150359765465805717532) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906513099) (lf 1564767) (lf 15906513099) (lf 15906513099)) (node (lf 16175177901) (lf 127552744914956) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892968591) (lf 3318163) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 9298023796645367906344) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 882796792805621798) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 101167015591986) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970997764232) (lf 1080956277062172707) (lf 87970997764232) (lf 87970997764232)) (node (lf 7010609527555859234970) (lf 1008906383766503470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 909824987639660594) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 129756465823826) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 7895963147455695224848) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 138553498501172) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1062972121565462608) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 8707908145663846449220) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 756683911430455428) (lf 3326269) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204227498123) (lf 1116978477548339228) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906414733) (lf 122604674023432) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 103364025614356) (lf 16175194287) (lf 16175194287))) (node (node (lf 936836693155217544) (lf 3408241) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424767508503) (lf 9298239969427482083368) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482261) (lf 1004413778987139114) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 115461069619256) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 15033983028) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977645) (lf 9298023799943902789678) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827035) (lf 1044940129527726140) (lf 1827035) (lf 1827035)) (node (lf 139105067245757) (lf 8560136024794692288562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319057) (lf 7084333429808762830864) (lf 1319057) (lf 1319057)) (node (lf 127007486173319) (lf 9150666024534118629430) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803303) (lf 1099008064269221996) (lf 136905372803303) (lf 136905372803303)) (lf 3227907)))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 7896071233846752313360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159877) (lf 1080987068757049408) (lf 7047159877) (lf 7047159877)) (node (lf 16846266603) (lf 7231952413996934955016) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 3539273) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062952877763674252) (lf 9298275991627431346204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532717255) (lf 1004417075508805644) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464107210014928) (lf 101166210285606) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836931262867980292) (lf 3375485) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 7600923344060025405484) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 13288333382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 13154058308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 1080971125838446656) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905906333) (lf 1080963973643681844) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 1004413780866187334) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 7305793462074738245692) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3408169) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 756690502795198492) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 9150666037728258162766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358828) (lf 1044909887320686600) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 3342675) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 1116985074618105896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573265) (lf 909808494965243924) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 107763548586026) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 123158389719056) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1080987067414872108) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 127556905664586) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 221199) (lf 1135039060579942512) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1080977167783411764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 122609103208522) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 936852082492309564) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 11208417415) (lf 11208417415)) (node (lf 15637749897) (lf 7084333436405832597532) (lf 15637749897) (lf 15637749897)) (node (lf 13624713357) (lf 1004384089891045384) (lf 13624713357) (lf 13624713357)) (node (lf 16980484269) (lf 7453313345080875483148) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143082815497) (lf 3260771) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412501) (lf 8855364989270316662824) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 990883183862710310) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798452) (lf 114361155321906) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101165808386184) (lf 1080971124496269356) (lf 101165808386184) (lf 101165808386184)) (node (lf 9224227823600260169882) (lf 7896044228741662457902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 1099000916571226162) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 15838576728) (lf 2072701) (lf 2072701))) (node (node (lf 1826967) (lf 9150341744470226436112) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 7084387493895012302902) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004423677276291154) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 990900775847395398) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 5033517067) (lf 3440961) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981860438154) (lf 9297978754052024352796) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062963874826322060) (lf 1099000913752653832) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040911023) (lf 9932832788) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 3506545) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 819749693805723692) (lf 101717107957927) (lf 101717107957927)) (node (lf 134155184259220) (lf 122606955724842) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130803) (lf 129754720993336) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 138551552344116) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 9298086850338686091310) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714698912) (lf 1004413780731969604) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224719069) (lf 7453331383668640809016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100813457) (lf 8855220860888101011472) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 7896134307331279798330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 91268592222216) (lf 132506789388457) (lf 132506789388457)) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p28000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12962bd84a4894715ec25144a98af612a2184c3b906110c361dc830c861f0ee4187435f876e0d7a1acc3b706b10d5e1db835689cb0f8c272440187be100228fc5790a3d14762bc851c8a3715e428d430787720c1a185c3b906152b1e0678ac69ff70edc7fd440387be100a1ffc3df07fd0fee1ef83fa87fb0f7c1fe45178af2145a28cc5790a310f361da83cc87970ed41e545818aea16027fec6751ff914f62bb853c8a7315dc29c45378aee14da29dc5770a7515fe2ba857e8afb15d42be45838aea160a879c3df21e543ae19990eaa21317142c2508d83e6423281cc5792071410e1dc9042a20f248c490876ea11f16dc37841bf8162423a0c8c1bf032144160f187c8906320c40e351038b6e181c880c59d0de1210648a884090cf245443350ff8cee1a8287ec1f701e943ee0f983cea1f307e41e750f7903e242a87ac6410c9a169a155c7c905560792879c0630bc6100a878c0d3019e0092877c0170b32084a876c59f003a08e2875c3b90e0a04e418550e99d023c3c0c48e54905b221c41650e78bb2182a872c6730ce2169a871c3b902720c1a489c915122542562e39094a1c31ebc3db878ea1bf0f8c1ee8500a1bb05b405381aaa1b71f6c32a8790a1b315e425f85e10e16147286bc59f003a08ea1adc3b706b543560e481d302a9238e30c807b0b2209a4471884f90f2213a869d0cf21a307bc0e981ae8bc3015c11d45dd8bc217743e442bf840e0afa867c1ef02a943363a8835aa1971864102828920a1418e3ed9062a19307dc0ae489582720c32428c3df0bae0ffa11bc5d9046d1ac644a88508b9f030415342f98b9e1ac417c859104462004471435d876e0d72863c3b70ea20d72862c16f0361430e3168091050143063e686d30edd42fe0f880af01e50ace1dd82b2a17b0ed40f983caa177171410b50b5a16a3f5285cce471c960a2472c50b7855e19fe33f867b0b4d3f56102807b04d53f4e85b8fd5082e3f4a423c28b108d42de211840b1fc10f463f583d0a16b406c40350b38f6e1eb439e50b18f9e1dba857c13b0a3540461ec861b202242a2856c02f214542ae0e481d302ad42a6102807f04d5429e14c9098a14b1aec27e50a38b620f9a423c5b10c320f54102807b005e09ac42383e69123235c44850a18392074c0ae509f8b8e011410a509d8b8a1bc240fc8d7103d426e01e820ea13300f410b50978b7a1e24378482190f2208284ac04504253ffe2cd859d0eb912fe2f18ffe894f15d425f80cd094d424e3f58201079d424633583b301820a92847c0cb01e542361ce908b8fbe0f3a844c7d10785421e0fe83cea0af01ec82b50198b5e4062842c74b0fb21f22841c3df0af615e4201415f8fd6057a42dc72b0e661f2207bc91b10b503c607b81cd01e11616020821482bf15d4100858482b7056c0e5815ea103044c27242fb87620bea83fc5bb04250b1e012813d058e0c2a83ec03d042541ee012816b03c941e64978850904b248c412507783f241d609d815c8e971d343a585a6a0e718943415071876a1f9419683d0a0df0ed41e8506d8b6e1cc4303506b837e0392834c66b0d1d407e2bd80d7203d419e3a48169068941961db875920c719c43e4455d8aea15742c0506184020f4282fc6c702260b3a0dac0cb03fa03ba0d9c1b3039206d2828c59120a218f282ec08d0b3e166c14181730049200e48e88028e7f19dc352473b8e7e1ebc39d505b8fb61e3a82cc7650c79415e01380e1013541562cc859307fd414e2c8905191ce246c46d504f8c2e18e2826c619051618e2825c1f902b120760f781588ff3223c3fc881d0231067e05e8197033e0792824c63d208f2234475c90f11d541063b386de908f410442350458ff2242436f50438e1e05141854f9788363e5a450c8a12083246c444503f829a051c0f2503d8b6600c41f3503b81fa047a81cc70f028a146a81bc8f3103940d6450891b100d40ce394872d0f9140c625c902f8cea1a92816c1cd03960acc3df830ca05719dc15950298e9e14e2813c5bb0421409604280bc8d5315d42c2463f8bb2095c181c30300be08ea31dc63f0b0e18ea351c6a30f621aa2811c6170c79040e082810303c9408642d891b1205407e34084a685630eec15847998af61a0425547978f2e1eb43cc483b8af6129a400c8011075402e8058846a03b1eac347892d112b24bc47a47f19206088648d88a0800f1fc444a4001800e00042e68220a037246c42350138c32404a80cc7670c79239609d81e490db200443648bb8ff222ea3fac7f511c9225e3fa8896a02f171c10b5015914a243c45c501391ce18f2808c43b0ffa2132807c63d201b2284805c91b11cd4026781846b1e1122a63e7868e9073247441c485f9c960a6c72c42ad87760ab23fec7fd1151212641c891d109120de48d88369097217c487884a902b23f440a5007827e050c012413d828204f40125005826e04d401243cf876a0f3a801c0c101cd400635285b50d4d3ffe031823a9ffb15dc25c8441094d3fee1c781f3079d0f161d683c497cb041c1674ac78f6a1ec413782b095872b0c1908313063e2b1a561cac317ca0c5456a4ac3862e0c8c5614ff9820e3fde35e82ce9feb16ac38b86d69c731024211841f1c713fce3da87ad02de0d6a7f8cf130d0e3c427f7c7b50f663fb602d805f03c93fae197813902b53fa614682891c8d) (q (ReplayFast.packedGroup 6 0x4666509848f17aa1f741b0855f235246645da51a9891e2f543ee9177157d469e83c8812a34b076c0aa51a3827a0c328d0c0c50921466653b857d22a6220447d88831166205c3eb81eb22574664895448f891e2f528cfc7e922ed46763ad853ca2ef07e48bb519b8ca2169a8c4c07501e145fe1f7917b8dfa04cc28951798cae1a8a89fc075225307dc077488782720c2a247cbdd14ee2afc8bc912917b245ec26087e706c2195c81886a50e7e2f0433187c716a203144438bb50fa207ac8be8a13231e0f1404a848e910f221c55f5129957e44a48ca83a8a2532f743e7917914ee0d848cb8bb5074a07ac8c48a1322a6220c4408817116623ec894855923323d242a08bcf0eb605ec8bf853b178210cc334913ea33312dc5e086690186124420b868ea3131f3c0ff84c3016603cc05f80cb019a2d445e0866b2312454c318848f910622cc2478559086612028cbcabf232b1fac1009176a327005416751918b2e0b3a8c7c0c1231b0f148a680e4a3171d540b982c906bd46263359180a30f09b41585181a2a624043465179957e45e4509918117b21f9c8c2865722f54616818918389622f028c0d17922b945fe220817b0a7545e68bc8bd922fb1f9c2ac9136a2f70ea41da8887866a221a8bcc1ff157e45d405983a90fd645de19a906e905b20b44955175895a03cc06684af1781444e0ca911301c944863ed9120957f2afc5ea516d839a076c0ab506ba0d6065255fd16d157e45ce3f385590af945c62ec8238a2df45341e2516d89822afa8b5c55f0af945a60fa85630b05459e0fa910ca237175c25150018cea03343539001223612a255fcabf17a945962e08210a2c705c429d515789aa14d28a7c06901cd2afe89087cb157e0d843f58bb522c607d42b091570afe130c25b8a13178207b4034914ea2af458c0fa8bd9095a12bc25a9156a2c72f6455f91210fd62ed43ee8bdd0f621f2c1b08a7707520e940f591531106205c8b19165142601a4894516594ee2ed455f9153110223ec0ff84c3016617c434790690cd22d445e080d701e5458e8ae8a77176a454c4418879095e2f04253843308822f3c8b0c1670a8214ae3a1852aa2bf110429d515d896a284a8adc1ef025606b28acc4450125455e5098bc1019a02c4079515588821e760bd875b0a751a4605980f28d171a443ce868aa2a707ac8a8c7d70789453e06183c501ce453640b8882a297032c1585149806e08528a3c6590dde1e3a8a2c18b1d05450e3299030a283032c893513f8186123a89ec8fb0d1d44ee3a7853aa27319a41f7849092032214480513783fe130c2c15135806e4222899c0bb213544c60fa858088630fbc218512f80e2083a896d05900ed44ae25680e7018612dc5e051298876039c5a880bf018609b415886811781206640c80e6a24f19dc15851258d020ac2891c1fb0b0144865ea911f83f6446288ec5b92237175c30551198ab2160288bc2992135445607388190d1d444e40a8828a2231d0c294510f83b605721e8c3b507a144362b08582a16f224441950a3808242262dd8214a0c704940ac50619dfe3aec77788471c914166029805503c91fee3fd8832a0af07e4837502d838e2382808c0e50d1a206640c8900a00702a401249398186039a49bc037041d24d672b8f6905163b2a499c8fb0d1924be33b82ae9247044c36382d092431dbc2d7877085570eec155419f8076067a471c20511c50b1e1dc82c6912b0ee444a42f984060be248ec3bb216d246e2d79058837f07cc0df474d8e9a418a48ac07f2021173e1d985ce921f0eb484448fd87aa428a46cc28b20ad235e3f486a49197073c81648878fce41821e3c3ad078d0a961d982a484d708141354269840a09a221fc3d9087d10ee0f6900285fb0ec417e42238406088a10fc203043d0a9e1d982a685830f6421d4207840e0b021e1c3ad07850f061d683c0877f0eb41df43e787aa0f9a268c3db09a10fc61eb83f0899b0f6c26644cf87b6133a295c56f0a55123e2b9848e905f221c4174885910e221242cc88710b120664438818838f23640e3482b91b220aa459c8d9116521e646c88ca902f236440b400f90f2003a43bc87910ed204643c88108ff7235c3fd48d591ae2352407c8d7101d22f646b88bc91f723f447d485591fa2152421c8fd1085218e48a886291872454461490992462482464c923119121c6491887091bb24bc46e47ff925e1ffa463c92f118d230649788c0915b24bc456486f925e21ba432c92f10c923ce479890891a723cc46948d1921e2342452c90f1149202e487880a918b2474462486b923a21aa41ac91b10691fbe48d87ee916b246c45a47ab926a1eaa498c9390f5524b649887aa91c324dc3d548df92661eaa46ec92d0f55164646f859091b723742c8483591b61642419c8e10b21071e41981c6905f20d40e347ff905e071a007c7ff001d1fee3fd800e8fef1fdc00747f38fe6003a3f7c7ef001d442e22883af892612121a2c3af06890d1e1d783468a5315bc29445138ae2144a248c573092110e61ec8438887b0f6421e443787b210da269c3db09a540a62bb902887a308041e850af8af242ba866c3b7219942a630d90a8a1031b1c840503d87aa40f22aec1f50ab9415602c9054a0cf0ebc833502b877640aa157c3bb055d0ad61dd82b4895715ec25545358aee14d2228c3e108a1) (ReplayFast.packedGroup 6 0x286a306c60d0b26183a835c1e9102e20ac835521788a2120a90ac125025a0092909c4d50a3548462de86f0a41f0134111520d89ba13f2429c68110a5482e0ed830ea4131d0c3b850c581760e4c862416b81760e8a093c16b024e06b2903c2b920cd481615c8344a407041c1655201828a14728ffc12b035d47ce87882b2a38b471426a87b70a7147be1f183e10a6d473e2b383990176473a801c2b91db1214e06b82b2868f099c8488853068d04be2b381d3026e04d48ad812f2005477637e82faa38b135429b851b0892401a861d01f2186284a8dac44902f214ea831d06302ba056c0969004a0c701bc039900520c6009255fc441236922c655f88b0a3731fac2c151b58f5a1ec48c1c53b22d3075441d4bdd865241bc3d787b117b9459e4168194a257153c8aa485390e2214a892c5490b011fee02685cd0ff542fe01d80bca0b309bc158501183aa14ea5ecc225055e0ab43df8bd89ffb153c3d887ad01ae110415984ab0a6a08a41138bce97bb08941598bd983b60c325eac5e300c610025e7c4d508012f061c691b8976b09b4509c0d72249235e4088892911722943fb439d8fea222a0dfc65711ad028e0df80a3095a459c1ce41bf97b206fc50980a3095a0e740f891690afe2f5253bc75904ea0d724bdc3b723b9129e01a905900490e7653b91c5176a2f5405184ad22d225ec0ff85830fba2f741c087e717b21ec41ce8f0f014615045e784af178211042534ba783aa03d2586c5df080125ee4bd8b0d1426028c25681bf17b21f6c2be8bd4961b25ec2af8bd492f72f74509916917aa29dc8e28bb50702028c25681bf17b21f9c2c181cd12f6028c2a08bcf1ffa460a4bdc39d1e1d143643c81670e86071c2868528886b20940ca41bf896a028a056c13902b1028e21a901103e244ac1ce897b1a5e34ac78490bf161a06fc5da837f06ca2f745d3816f0ea20d6c86391b5014602b45a8827f019603d40f29059021600928dac16f03e203c40799059018e47ca0dfd0bf161a0e748958f09086a40440f8908b23de0f3c5ee8bd90f5a0dcc31a8ba71e9a05bc1ae8623016206fc13f80c701e542fe1ce9011086a02bc89590bf12f6032406391f301e140468da9011161947f62e28210a38f083c10880130b2a09fa808d01114ee10d4895839d21163c241be8bb4a36b404421a80b323f940468088bdc858709cc16151af806e463e2e08216a2d315645ea501197aa29dc1ce9011070246d2808d12b073a3c2233dc82b1105039606180e4886b10d48e2867b17692d462ca90988cf744ac586839d1e120df453b837f17ba2d445ea4435a38a10d405d8bb522562f5433d8b518fba45a233dc1f522560e747848bdd06d22e9c2b090c4886b29dc14291c5176a284c8e3912b073a3c241c0836717ba2e9c8fe8095231e2d441368ec3218e07540bd817705622f3c33186770cf61a045ec845117821f5c79c80c3086a42a407290112036205c47388ff0c7a16a4347518f942629dc8e28bb5073a44ac784838117ba0d9c5d391fd012a1d445ea87dd231e2f6432a91aea3fb0e748958f0914ee39440c785651e9147161ce91c4a3f71fa487c51f98b7609742c251f7839a0f3a8fac4910d1e105c07351f383e201c4012816b024606aa161c2c3004947c62dd860aa3df1fa4843512ba256130c5ea51a982ca46a28f6c16b02da00928f5c13b0a3946a61ba91a8a3d301b4012508b83fa422a8f3c8c9115d44562f88069222947960b790c6a3c705ac09381aea3c31ebc3db8794a38718f48d9c81111e144ae5ea84c123c22c341ce8bd521262ed48d98a13238e2f648e191e30ac21f5c1ce912b08e245441b2837f174e2f743ee87510f29478e1ce9093176a07d4725836506fe2e9c5ee8563218947868d980bb073a2f548d98561239d477e38387c8a3bb1d541ad86c18d821f228edc1f323b31fa41e751d78cde0a928eac79723a7010485d51d18082085a8e7c12b036547368858482a3971ff441951c9805e027a8e3c39d03da2ed48e2d09317a9470e3eb91b303ea284c1ce8095225615841e290c506ca2e9a8e0c62b050546fe3ac835ca37b07bc0ae51b187021f441e2518f873a424c5da87d703d20304335918f20220d9c1c08631174e46c45ee51b3a36629da8ddc7df21f146e687c91b784da1eb43d8835d03aa461a8d9ca13073a2f548d991b5a1262ed28d9c4c117b207a41ce87d7225645441be836707022c345d38bdd0cbe46c63a887dd235f157c3ca51ada18e099484851ab82ca46a63a28346a333188c13e48e58af223928b3cbd5221b1f9c8b3448f8fa246621cec39d091e2f543f381f5221946661e28771232f242443e510da21a13041ce51898252048c012518589ba00928bac8b311c12afe4618512873b123c5ea81f517b20e7455f8a13016245d255fc39d096a2f621cecbd517b2123c1b08abf073a1f748b49137176a284c3eb81ed2256454255fc48f17aa461450980b10986462455f518597aa2afc8c281ed232a2ed28c2cbd917ba1f3c2478bd50ac207d41b09185232e2f528c2cbb522a215fc895c88111f6220c45988172255457e0b8915ea24305c48ad412f816e04bc0d6448f891e448489b8bd4a3031f5c8c051378fba157c89b515d855a0acc33d8280a243123c5098bd50fba44848ae8bd90ca646128aed15d224346645ec9121091d))) (q (q (ReplayFast.packedGroup 6 0x341c6c385272522229c45d8d7725de3552683c61b0b5a00bc1f3888904424a446994cfd8d7a33de08382d099d31eec0ec8cf119ee33f468185ad005e149c1f388891126223411088b5102223ac6bb928119d2341c977c6bd020e0b44976d2bf06b94ba627c809525d2120a940c07d0c2e10f4940828523a54a0603e9280a5d7025424152e98526474a973c25b22914b962e292e3806e085a46bc28b24c6235c47e503b8d5a43dc81d47f78fee229482052e1914223f296fc617117222ec452888f087a000c47e52dd85324b3a96dc6170a4e10da96cc5790af644c2822d045111d4b5e14d8216a5330a2c94c52d58aee15ec3fcc0910c5a1142287c6bd05a1123601680fd07b61fe4856448b8a22143c246848b20594b4e00c80bca5a34afc93481aca59f171484c52cd8af215dc96252cb8af215dc2bd83fb07fa166c00c8450a1ef43dc36f51d7818a475a964c653099144f618682cc9bd341bc60a4ca38ca61a8263bc7d70cd207b42598801878e17ae89e888085db077c2ba857903a215dc2bd85eb0a422b946168c4102ae057408b812b06220cd454a8bc5182a059c0f583790faa0f0c43f88831102218c41588fb032614fc2a08c4905da18c43298c470bda19a4257868885db15e42ba8521178a045c3dd87b30f1e1b2c17645eb8af215dc2bd8de918ee17a42f584290846105c6e78d8b1b5243cc1fe83fb19ba011c00c801b0b361674101845109ca36fc6ed846708d211ac1ec8de51bda328c2938617004e01f421e88ab0ffa20040078833250e03f408086ad05de33246ad8ff91bdd4b1e08484e4a58b0f8c84052c38b824522960c29b22c94afe14d92bd8b824742898c05907f9158e3ee856322614aee3ad817b06b94ae630b92a38b624a8a886c4c122194ade0fc92b5867241ba959c7e10e794ac6197830ca55f163c26946b38d661ad41a252ada06e2032955c7bf0d3d49f6829927ca5531d3c29a52a780fa026a820c07d0c2e0b0240fc2e720820624485881f20753f5630c828b1fa94a9617f823aa50f1734907525790721fca4bec2ff059d22fe4be88bea44f1c3c913500f80fa185c80782c09bef09cc0bb83569b27055c13081589aef040435a84d299f70bc41934ced8016081a675c6190c7932b61b48b02994f221448c4c9391e623b2647c7d5078d319e1c08b1c98b3047c81b888f07cd25f6410811c91230edc1dc83b5172e2e641b38a688db3149c269421d912223bc31e40f9a54235341db83b9059a165c07c90a7190d03e694e92a1195a0ee41db82cd0b420eec165801f0506316465886ab01f218c464992730f7a1ed43c8821d19da33ec6c98cea843b0b9430c821d0ece344a10ec23504060ee41dd83b516a62edc5d0897d043a0c6c41a89030db1316694e8cb1076e0ee416582cd0b2e03e492b8cad2542324c9398d1718b2429c6338d3098b3323c12d825d18b2108c6534c678c621ef43da87911b26358412d825d18ce108c6bb4d9380620edc1da82e70ece41045d48bb712160d9c9434cad995a351a6a9c29124bd32b69348c86992732b42d985af192649a46c94cad876e0ee46a985b124d632b49348df68c73186431c52a387ce411c31c4891912240f2950c3b7077249aa94fc6190c7a0dd485450418d5a41026a9c2b71aa54a761db83b924054a6e38b86dca533186448d529180fa149c21e5281813e15048114d1d80fa0b02669cd1708ee351a11ad2911a82334c11a92811a3a105c6315297a366408a426c84d101e498a94ac0fd02394a4e0ee81cf02b94a461dc8cd30776094c11b526f852649ba11ac25104694a3e38b80a29b3316843784d53876e0ee46cc926b1aa54a3603d809aa51718b40488282a513186441a5287903e047a942c61b05814a0e1278584a4eb16ac16f86af24e94a061dc83bb24ff178c031823c8cf719ec0c9527d8d0e18e293dc059080149e603f861b087949de03e809ea4eb1c5436e5273876e0ee408986c705a549c635384710d41497e1db83bb24bd49be1db83bb233149b60ee81cf02a949ae35e82cca4d3170414e9098a4cf0d9c5d45265a366027a931c07b013d49860ee81cf02ad29ae5368a6b06d229e292fc08504f5497631c858b0be9496e18d8ba2a4b31d7c0bf83a4a4af0edc1dc82cd0596165c92ac0150429494e01b92518b8a085211ac3b90776015c11a5243897a490a927c37b121d46360f6918ca49b16741ff84e30a3d1b163f086030d411b0636286c0a4971d143b85059804a43c482c52498fce07fc263858284530ac415982710452169a923c1fb027616043d7851c8e3b1bdc290871ca48b19ac25a868ea4871f9c35452418276055a91fc7af0f7e1a8291ec1f9079548ee0bd875b0a7148e63ec86eb0e7148de3f18738a46b031c0648024a3d301c48f4514da29a0f1a919c1650e8a0d12918c395218d46e610091b8a2331f8c88c4fef8f623fbc15942fd8dfa04cc17e522f866e48aa8d5c2b322ba1ec47fd42678712099c8d5522d90ce21ca915c7e520dd48a62f68af8a44f051428f52258dee1c82086c111021a079261fc3b702de079251dc16f06b928be51784b1096a30fa517ca3b095e28ba911c12b02ad48866288a37096630ea90fc68101ae12a290ec16d22b303448ac51dd8266477290dc1a102054866438887ca3cb0e5c8f24a1b946e12c461d460f8626) (ReplayFast.packedGroup 6 0xd7a963c5c7214d09a603d861904d148063879200a56f174c2ea87c885f71be417d52af8b76098a83fc25f20fd4a3e0b88538a51307d42bf522383de488a940c59f0b32181293ec06107f949360e981cb0359488600d813f249930e691084b1096a30e2910ca2d095e28d2312c62508a147d62ed83fea26b01740f250f384560c32865c4b1181d42de7a38e1301c2394a841c25f2269420636082d09bdf15ec06681e49bdb234445c4de586c60d9c53942eb85720baa6efc6690186220c4408817116623ec8fa4ddba13609746ebd2690d45370e1cd908a9b7f19e42d34dbb8a92110455f85830392073429d87b9107536b631a87cf0d19368e06184b30cd212426cbc2010fd61602042c0850501363e3d887b90f1d362e3ec87349b0f1f9495b4d8383fe131c0794691897603340fe86909aff1abc15f46d981fa1b6266ec5e70bd2337467c8d769af71aec2724d77822e34ba6b9c6bd0de135c614782b09adb094403b4d69850a085a6b1c527255e4a426aec6170019337666e841319a9356e2a08a949aab165c10a4ce985ce33a2690c33b213d33562bc857b1a4243cc66a4d2f83be07440ab4d03872e1e4a67fc2e5251d33e6128925299e333c42f44cf380360b3a678c11702ad31ce2e585c918e533a60c6876920753386127909e99931bac1d44c739a4215e42bd83fa945f09542f049b5810a09fa41ac2ff059917a64da82ed8bd220d423c8d450bd220d417685a90b5a11d46cb42ed906a13ac6a284f505da361c20f8dda85db20d42f4846f09ea351466482ed1b42106c6bd42ed87b61f143d9846f0d3e1f0427b873503c615e40e8857b07f60ff42c985c900b2161485391d1047e0a4407a82ed145e375c6ec8d7118e633e2664c83509ea351420984091b1517a62f48c8a97df08142d49288906b17a43dd87b3106a2fbc3c787950b8a429c6454bef996a20d42f48bef191633243d98299034a445c8bb83a89993352c68a876b1a7d32f6083919123a131be167835e97df32d441a85e91a8a1f143d986a118de0a142ba8c8b1a9634fc14c82910b5234546738cbd1a4e11645f78d2e997b1864811807f11ce406c11090a9087a0d042938d0d259a34ca637c7b3008235142ba87c1217631bc39b8d511a221c5c62a4c6f8082474410785c704b6346c2118c6497df1a1c62948358bd249a464545e98bd220d422e84571a8a31bc68d4835996a35146a585a90bd24b5465e8cc909d633845f78d451a9617a465e8cc9083e20d2670c835083e338241ac4eb106a376c35684f71bdd33862758d870d5a13dc6cd483589d616a496a883517df33c45f78d87040a0a2c30c83db24fa11546c14835a5aa33fc1ea85a9040a18648568889106a17342e58dac999332f496a8cc919e24b546a28409259633ca66cc7650dad332665e8d4519b21aac6b98cc91aa233843558d73083e376c35a8d5b19fa0cfc4234cd9997a351466c8ce1a596338266cccd90b9a172c20f8dac99b316a466c4ce19b76362a66cc3d50c3208146744cc98c3208142d48cd907aa33246708ddf0d5a33a685b90ac99b3186414582050b52361c5f78d8f07b61d94356905099930f5494c9047215932f627c8d510f8213e43d987350f7613d43c792d51a8a15d465e8d0319fe1d9438a8c54997b13e427a85c709de02546a28cc90e2a32f46ed4cc98f8213e43d987350f8a1a8422981e30aea07442bd80f3244234ba65ec6ad07b6186414582050b521c5466c8de525061d9466e85cd20a117a66a285e9196a13d468d841f1a7131ce3568767219531c6311828098df108c204841b1b424b6463840db81b61a1426445e98bd226d66a28cc90856104c62f92d9197917a66748d3f136a31bc2f484ef1a8a1ecc3e087351aaa13bc6ae85270856104c63992d91b4535762ba8577189935562ba85771bb6149c62645e99a7e33a44da8c6f09de35146aa85ab0e2a376c3568d450bd217cc00682ed0c2e4b646f68da908d2103c6e74d558aea15e42bb8def1bc2149c2908c4099b3336438b87151ad133666f7871b1ad931be6a28dbf0856104c63792d91b3d003629383d92522229c3fe88bb106600342694bef8af215ec2e685cb19b243cc6bd49b59a7e33a46a287b30af21f042bd87351aba35fc6cd8d8b0e2a35dc6e189b50a4e361c2098d731af616741fd49b599b2077c2bc87c10aee26d427d90811aaa0c3c0a88bef05e2358a6e1cd8b0af215ec8798dbb882635ea6bbcd451b1610ac6354d5d99d234fc6a28d771aba1c5469c4dad8af215ec66e90f31b5135de6bb8d449abb35746bbc41f1bdd35ce2bc8577258d357601785ad07ce223c47984fb0b5a15e42bb810909ca1aac2cb86d70eca1da48e8841f1ae60a6c6f64ce18af215ec2e685cb19c243cc6d64d598c461982674cce91969341e2938d7699d313e49758d4509f213c49748ce900f608146838de51bbe370c6c783db0c3616b401783e71112224c45a928119fa357408086b509a2003c41a8509008e17248418dac9a0f351427c84f125d233a403d820503b21eec6838dbb1b7e35fc2d6802f07ce222444988b525da163c97892ef1ab14bc62788dbb07b636fc2bc857b020213440078509008e0ff46cf52ed916a0f6c03d8205250233f46ac81010d6a134400788350a12011c2e490831b3d4a063dd81d925d9341e3dd81d90c36)) (q (ReplayFast.packedGroup 6 0x16ec9a946838bb612643414b1b96364f327d3cfa7272d4fae0fb8f7502ad1a363469150a7d3308418e8be0a7cf2b44562831b15e54f9677e8eef08463812346c9010d194a1603f9284a7c700ac95c53e188ea1e3a9efc6ad0dbd4f469e88f1b27be38229e8d3d127be101470553d1a7a2383a9efc411083a3c5a9eecf2f1e3e102c70953dba7b6109c20c8e08a7b7383c9ecc4211e3541ce8398f46a7af3cbc70984171eb94f569ea8e0f1e96108c78d53d5a7aa106c2148e08a7ab385c20e8f22974f4d9c5d380f51bde3f4a572caf30a422b92839ce13083a3c7a24fc49f20e54f4e802815ca3871864145807b2386026a9e6d3cd150d4f462058f2aa79f4f3c9e88f33080e3c8a9e8c413083e3c5a9e7cf2f1e3e10247ae4e399c6e38e49e2ce1708423c8a71cc42b1c7238228a9d153278a3c8c2028f32a2a73c6c79584091e953fa675e828b1e250a1e1438fe91d9917ae3eb85eb22a54f365fd837116491c8e3ea8723078d4f2e2f6868ea7931efc2ed814326054f1e3eb83c68d1b1f5c34653c5881e106c78b53c39df23d7438b8f6096372c6c541836514a54f06480915096370df41b38b1aa77f4efc1b4838115054efe604836715394ef6059847ea777044c280534d8e86059c2a08528a65302cc99452f386ba4bcc1ac43458e4e4d3217dc1d303b6024c80241bd85f606f41a24723994e1c8a987cca7261d4ee65148387140d4ede15c892d10e248ca9d8c39f0f721ec42b593b0a76b0db41b78a8ca2c715348b153a38faa4e8a416c3871059489636987cd03da0c849278ca724494ece5db831717cd196e32d85a6a763197c3ca4a1788de1e522a5c54b0f1d183e3078a17144d183e307832106362812307c60f01454cce37c831b262901460289332a75f4ebc1bd838113914ebe4e7837914294eb62a793ab89ca1402865d0cb14454ea683781cb06194e9e27e8505274b1aec84e46518bfe194435153a38f9a308a9d0c27301250f0e3ea83c2a73f2a1c5fd837518454e7606684a4a62b1f5498a539b89b2146a7d3cfa7083e10ac7164fa79f4e108471a5399870e30a29cbcfc51f4a108c71940ef8b724d42057c1f1015e03ba9cac01f05a14c0e2ed83fa9eeb072c9814e9185b63dd25eecf871d220b7c7b742c78f721ec4373879082830504163479b97ba1e6a9c9c36306f20dec542536783964d9a9bcc6bd26f14e3e9c789b8a72302cc078538f8a4226b29c6c29f06b60a0a9c5c6ef1b1d2d4e1bc837b153d296e52d838116a54e261bc837b14cd4e063e387b90f8a1ec49c0538786be0e929c2c6bd21394e0e041808103c90d2e087834b05953f4e02e83fe8a271bdc1f78fd30a254e062ee823ca6ff0b441874ba783922e9a9bec4fd0a0a1aec378537b87c60f7427d5379919614029bbc54f0a694d960e59364905b1d0c2a0816710594dd601e9024a6e7174c30453718f7e1c9c5ee90e4a6df07ac1bc83c2a6db16742d08682a6d72424860482d832620b486053698ad64da283ed07d042600dc07853698ca6363a050c7b90f6202829b3c1db01e94d960ed80f28143194c050536389ae146a9b0c1c9079d4d7e0f880cd016212ec079535d89b6110429a535b8c3a19829acc56703654d5e31389b4a6ab15943c953538ba6181a9a8c5d30c0936fe33e8dbea69f29541c08b44a69b2f742d3534b870e293a9a4c201245d41ee802907aa68f135c0a1c51b0a2e050c1ff4bdd87c60f7c28b48cb87c61b1c2d3432986522f7411288ca92bb25742d34749916644e20b4c74902d214a2248c4b1018612429a2c53f0a091e6e803851c8e4f135c85747238e4e1e6c391534382e206b299ec64f26794d062aa853aa67f022413f533d898a1a8a248c13307de1bf4248533b8702294a99cc01f0036036292bc07d24ad4cde02c84a4a66b15242be48b1839214e2248c8b109213f4e0e184909c6f3f4c71b53338ba20fc2998c14506194cbe50884b1177d4c4e0879312921f07ac1c0890ea65b232443e532b8ace456a994c1ff098603ca993c16722ce4822992c3ff01a60ab250bca17062e281a460c08311814c8e042838f20494c86491830ea63f05b40bb83a6a63b096c49b531b89b2009298cc5550f1d4c5e0318238a62b0f0c65387249c6f38fc71c8e36a6270d2c168531185720bea987c7cd0da61c82969c01125a54c2e23580f4962f4c2c58b8313165123060cd80bc91370cd419c860c88631bdc29083ef0862144c460889aa61b0d3c140530b862e0c8458953098ab2365a983c1a90a094c161f78512a607076c077530183fa41ba97fc01f017902862b2878e813b043427240038142000c04e485180b2214297ec0cb05592c7697e837b06c62c7297ecb1906de2caa97dc1c903aa03ba97cc10b059d4bde02c83fea5eb1abc07d8206a5e7043c16752f1893247d26efc041041d33ce07d8d7e85ff0bfc67992a48cff12d46ef42298cfe08a2471c28b11c50b1e2d282c6a53716ac94d4cd98b5e3362977c03107cd207e2d7881e825f072c09752ed805e0f9a943c5b120453fbe0698feea28f15948a35139895e44e2134c28b04d143ce3f4906e828305048794245848a4a1a958c139256148ce1ba9232a36307ac8d852eb83f641d28afc55722bd42b61ea90aca0ff00dc83f4dbb896e36ea176c11705d94ba60e481d501e54b2e1d183a902de) (ReplayFast.packedGroup 6 0x15bc2b88c41008600e492054938ae615bc61a84ad292620ec2b88c4129220fcc1f194650886135c2d354958ade15c426b8c40a92715bc2b88c410ae630d41f1946509ae36faa48c56f0ae630d42b88c4107c612b4a4884a90f7e47aaa48c56f0ae630d42b88c4128ca12b40ed94390a3a1efc38384a3291f110c2d3548d894612943df81db0a3d522e0ea853c974f07dc5d3548989464e7433a8a31096a311a808c4a3094a1ee4808519d8a6a14dc3dc916882f705ec8ce45518aa24aa2a40d4811899521e2b88573185a15bc62089ad0f7236fc26d93768ea71d4c3ab85a6a90b19d441d4daf9b5e10146c854838b664bb2a40c6d3179551fe9a886050bae12a2a3ec5d50e0e169aa3dc285202d51e6450946c9a6f109469b5477a8b651d60c588a728e7234c2a254718fc615f2a37c6210b4d51b62b9856f00fe186c21f546b8ae2301459b837318914a6e172929aa8a35174a289462a8d31f84a10546587d25192a2dc5730ade516a69ed4631a79519e2b785710d5a1332a32c5bb28ca106c20c8de6a8cb16ec6c884251b1137b62b785710d5a518c6f684cca8c715bca2f5461810e0092a2fc7650a8551762b9856f0c2e10daa2dc07d087151660c594551bda1512a2bc18b0a8951562b7857101fa133aa29c43928a30884466544f82120092a26c703215d0afe35a82bea82b15aca0a544b8fbe0f32864c06d219110f630b843ca02f011480b5449a04e41fc2dd91d1288f09740ad4d6d806e015c6b6544587721c143e4519b84320aca322c6452335510e3eb9304a877018ca1d544183f615faa1fc5fd0bee169a7f6cfed047940ee0c5903aa87b151c6cb543b8bc60ffaa1cc70b0a3950be33b902b285e0abaa1bc59b0b2a182aa1ac4c102bd50ce36082cca863101c70546c38032033c11d902a8d7f1b0c35f87c8a85f033c140542d84ba409a35bc6b90d6e1f22a15c25721cd50a60f48389013206529aec75326b9509e3a8835ea84b07b41bf83c4a29f07b4258914e8cb71c0437f85a68c93192432d4bd985262f628a6c1ed2299508e1998894a8431c0c39a541fa54e40d4820514da29a039aa0ec7d90f1d4f2e3d2868ea78b18ec8d98002a74f1e340d6532f8e061472982c66b018244522b1c5631c263d742118f1e8ac74f14215841f1c11067e2b1819ea43f0fec98192178bbe1f228bad2b70c0945be0708e5a833f07d42b08da5033e04ac8ad93a7249a42ac0ac916384b6427a899d0ab03590036356800c8a27148428942558256095283dcbd505661a049814da58fc61602599c12902460eec87881e502da46222aec4b7243d09560fa8561033e06b4855819f0ac207d42ae93090256456c3d887dd0afe06cc92681d502de05c40b684b70986056415982b104aa015c03b83eb16660e8a6bdc02521e2015c1594b33852e2cca504d32f096a12bc5044c7783da1a3259ac3e107ba120a599c271242d2cb62828d7b09f92c8e0f683c4964307b43eb867f07892c7e33582a70d6227c63e993ca91f3198424145138cd21f4c2f6868f11f223fc461851293df04e40aa49e9896e407a289c8b30a25279665684a2886317b4392419fa26602a405b8561221a07d42ba8d970b0215fc2b187af0f5a1ed43f184ad096e11ac22c916308620f7c0cf913100b24c6c857419f87be02a405b9005283a067c02e9188886310c44f280a9016e401491149e58b321694378937a833f02a40cf815692770c4463b44318f5e47ac3da87cb016202a405b9423086201bc033809513d2507c0f28361200a24ec4b689e5231927a6a129420886302ec0588095086227a41b08377070a0daca0f816f17f927a605480b713d2051c80283e309f927a6054819f03ca05640cd82611f29279e37b8521260927960dc80c313ca45bc07449e5932e41ea218c067164627a40e1843101862cb458f8b3516661484912443193ca27b44f789e70bda10c24f4cb21075a46344f289ed13de27a44f389f10ae619a489c87430dee45d2591c361163a05bca0f4b2196422c9c58f8b2316562ca42b886f707de148433491390e8636948ba542380de076ca11942584c24f3aa11c15923124a049e7542183a6065c0ac541fa07e06ba7e9c59d1fa55076920927d02ad506e2c9859b0cc1506603b805300b212a2248c669092132b6200805d10752c0658e8b01195a2c3aa0bc05900ed50561cf865f0f2d504e1cc9086a82307a41c48099264d46ee1cd91baa81f1ee43d686a0a64315943cb4145828a480481c93172641503605d81b2a8173fc478454098bfa17dc3a5540782720c3aa02c8b310ad500e2fc85ff0e95337666e8d448d5307ec3f186a882431f84353411b8242001408d54018bae18220cfc0bb0162067a9dfc18b031e39da8a2d1451cad4e7e9df939ea7ff2a1c611854118314ff66258c530a822a627cacf031e2210247824f8b9f16107c7ca481f805a207a9b1c70726c5468633791a0a4431c1c91047278e0e1c9a998c70f26614c5e2f19316891715cc245450d8ade143294fc289253d47168f791c4a22b12d488a53fb9dfa3bbc2048ef0a7f34f0c38c871b1ed54fbe01b93ee8ba7174c2dc8608a7ef092c420887ea3eb01648fa53f583a614e29f9c54327e323444464533811e14cc0be53ef8b82084a9f4d3e927db0c641928bf2a79b30542908c20a72f174c2dd8608a6a7)))) (q (q (q (ReplayFast.packedGroup 6 0x21fc440891311f64f2c39252898fd20f328ecc39b2895376e6ed80f0a38b0dbc0de519d8f721f143d892b720d90afe08082bea32f17ec30085a69fcf16c42d685b31fcd460e2cd85950c0d15862b09288a2cf480498b9330a0970eec3f386770f91369e38288949b1747b40d54d79a1ca1a826b5c2d5172d359e24988509a6f00b40c4809e98f74efc721818d1c9531160f1857503a215ec0798c38988746cc9314c13840a01ec3f74c03a55a0472430c4770d49134e3758d8a85d31ab426941bd862e0ae43a286d3037a21841744beb866a412a432c7e90d4106f6432886f03792afe37686e50b4d1cbe87286a6889b175c1fd41ff83fe1cbc27984ad288211322aac555236924660bc8d36922300cca30444d8e5e11342b99465134e15c4616856f186a07fc27984d507d613848e2870b03a6484a3d3c39923b11cbe226949b292221446d3472183de055a250d1670edd1136256844d0942153c55f456d953212d44e644a1a92a15bc256844d094215b4a3289b30ae2310418887130f621ebc0ff813b23d642bc1f983f509e213b426c834502b2056ca489437039a01cc41d844f004915b6a4a84a1089a15bc3978721189e1f7c3ed8c190ada312a390c72f09421c8448c8885292a15bc0dd87a717d630623d3c44d0ade1fa462584b50c6a28cc3488b3a8e5f128439089111212525422681ff0d961e8c2b781bb0f3e1e9c62584b50e5e28cc3ef8691189e2cec9af876d07122a5a3d3c7db0fd2313c6018c188e4307fc36587a70f3e1c84212871e980724644428beba49e2f2a397c56f0ae231042508713089a07fc2568685096a17b43f68a330efa03346fa8d790b6e18122b6c1ff0d961e9c0dd879f0d0e4c6a250c44d095a12845f5856c8943113439784a10f6215bc25689b3189a1f846259465096a28cc0668d79291e20ea5f5c3110e5e1ebc09d81fb28820564549c4eb215d15b6226872f0f5e07fc256856d288213a4857472f8ade15c462087e3188515b622687b50f621eb40ff856f0ada3134819872f1ad610946b344a1889a31ec3f587dd0fc612840ff86bd0f5e1b2c3d1856f03761e7c2b884ad230631146098c43288214fc549919706220c6c4438bea952715bc2b8836107020da45498ff31805465e3b791970785460e22681ff0d7640be3d790ae98f712840ff86bb089a1ebc2b78571215e3102250c1ff0d7611343d887ad095a1104250469fa32e0f12250c4a3094220ea226c69f0e4e113234fcc7b0a9e1a7a63dc69f089a507c0ff856f0ada12b44d984e909e6525c1f9949128ca36fc2d38c7b0f6e1f0c38191750c8640ba63dc51b03b6077441d86290f911a7e226941f0ade46744d9869f18f60fcc3939465291d31ee2268727283e11348ce856f18f61a7c4d984ad1b7e12a40ed84432872169a63dc1ff0b8616dc63d469fa83e15bc8ce89b3089a07fc25691830d3e523425186bb1b7d1a7e2268727283e46748c1856f136636fc34f518383fe12b42e191828d3f4674a0f856f089a0fcc4d981ff095a20ec0668a33096a312c34f85a70c8640c28cec44d095a110426a919ca30716f423d51698882460a226d46f283e15c44d6856f188207fc256948726ba11048ce84ed08f616f46df91690899521e2b78571188211042b78571188207fc256919d202213b42eb9490889b1d4c2d3844d0a7551bea0f85710ade153c620541f8ab212b42be533586720f3234fc5bd0b6e1a7a98dc3c71b5f329c38f4d798cfa0fcc2544c7b9b5e106c2078d7894570f842de946e83ff12b498d8c7b266a12b498d8c7b03fe1ebc2a39213039615fa0ffc4ad18f64c6c2b98571283e151c2be857f0fce07fc61784b51455507e63d8dbb2635461631a941e9a6f05d40124c7ba63651942b98571230a30b44d38c7b0a9e135438584e18ea613842d384470a6931ee2b9918518f615c48f58c2c89c3138469b4c7b8ae646142b88c2d18f6521ca448d378e0e050a63dd31b1a6e1c2c2eb8de72922109c63d80390a9e484c0e991c4a91315cc8c289a70ae230b498d94650ea6169ca439377888e4ddaa43c4d52635461698d949909aa46126d3d4871b1210146d35487881a10646bc5185a6361104a4491852922175c93d949aa30b4c6c22094891a6e519425691851bce175ca4354898ae212b4a445185a6361104a4c84ad084e46142739010a30b4c6c22094991a6e51942569185290f100402e9486a30b0f8c33e85d707ee20ec63d80d100724612a4cd31b08825262a4dd49b1b12107463a549b884e10646345487a90e20eaa4cc4ad2636153c8ce5481888220ea250c1d5094214f298dd4650ae615bc2b884ad263652544d98c41186a5204a4b83f32932526ca4e851b019a1ebc3838a330b4e12d462586470d495266a4a931b29315276a4a856f095a4c6c2b88c410ae630d4a4b83f31366519441d949b0a361c1ca47549b8ade15c409d8c40a92f146428b81db0f7e12a2a40cd4f292a15bc6279497290152662b7857118821efc8575497a92a15bc2b88c4126365132921c1fb248545ae3ee916aa6374c6ca4ac4ad29271564a2054919a6e379c20c8d90a6370f8ca3285730ade15c42568c41186a52441fa83f32926073406680d1094228cc25a8c4b292e4c6ca4a85a70c8611fc01d803324814c6e2b7857118820f8c98d54978ade15c462083e32636) (ReplayFast.packedGroup 6 0x25141ba89b9037a25da1e9c3df07c614644c542bd8b4a166437883b10ffe071c411886910ea0af44ca896b070e064c08b90de857b0af44bf89c1062e4c4215ec92b0762533c15083d30e8a0dd4a2591a924660ae415e897301461f3437c924b124224c433688e28a3f0ec40f4882f026204cc28f89be928b361c099813121260d8440a8975131606f44d7481587be0f8c28c451f87be0f8c8ca91770a3e26b23c6c3df07c626c428f91768ef716942cc85a30b3e1dec3c6919512b9147e3d7851e8f1b20a4a67877b12b6030c4b081e90b4a16642d1859f12a62574a1a895f0cd21f3c88a477ba1de467c414809902fe008400b80bd0b32168c33090ef0ef6396431a919513751dee8ca89b68557095407289451052157c0bf82ab299e1f7c87c853f06c20e440f485a50b32168c2cf895d134e263c4db8099018612cc0b29112860b1f7c82b42ab8042168c15590f3251207341c88281224d0aae3ef85a5004600842d182ab06520b3c9b08281102a449c3c691f685571f7c01085a307c20f8c18283cf07221dec14082ab2916449a182c677077607340e8898520561f2418290d6928b46ec12a48298ab224fa26ec0170b32085a072c25501ca365c49f40e584aa039484684dd066a20a247cc5990b460f741f0839911f1137641494c70776169400e80210b46167c4a286770fd213747fd82810eba50bc158823b060a44124a2d4cf21de0e6484983dd07c202ec838482983e60f2c0f990f30b4a16642d183dd07c20f8c1cc88290de2140c47cc1a511f120a60f9922a902b43fc12b942e81cb09544bc8021002e02f441494cf12a225144a4809507ba0f8407288151376197c264847a902b361c40a40e5a99e251c5e0941101c920a64de8295166920562cc859f0fd2195c9af40e583d20394a25898e81cb07a4414881501ca269a4a8c9790042005c8f780bc929346544a4494f8f5a14d24a4c32903d22f0404a898f130646ec4dd92812896208c4379233057225da4a3c3dd07c212b423d8657136e12cc4d349458042005c4bc80bd23722f041948947129225146c3894e928b46ec4a891c5128946e6a6789790b320f742cf83e1237211ec9a487e921fe361c30553498042005c05e84c923df0a6484951b988e246e44a6497992f226fa59ac3e107c647bc29a81d50f720ac24dfc599002e08524dec3e107c647bc29a81c90f5a0f3a4c2c0210b461ee43a8828105610aae011801d0042168c2cf942f050205f411d9127039a078c0ed906f060a0aaa4bcc3dd07c2120c4bc919f0b32168ca664979a9a60ca45e094d5166a195c4c28991137e25e48e289bd269226daa6ac65f1669534ea67868507ba0f8423e91950991533633087df22ed4d863ef839126c24332940cbc1250150464a6854113654a06194894d0a8226cc4c7898312ee47bc8e281c9245e26e2913c13b0a3144361ef83e30df21bdc4c092271331095612a910d133944661ee83e3025613f2886c93d0fce130488c873f0abe268c2a4899b221a252c29f84c10c62195c4ac94110f9a1aa44d05119a21a130401083dd002e0f8423d847d0cae02f23a4c1fb2231095649e8255133a019ca678997133e19a425980c307ba0f7c1f1913913461f3c71c85e725021a3ca2688ff0e92266289cc1fb0ab5204e0fd8da484ab24f44cf899d299e265c33484b3018609540738813102e22b447f913913e22664a6689a0a4970dd4925425583d209544a5537b8dd64dea2a8c3e107c61542a67c681299d53464c3874302f6266aa67c3df07c2035c25554cd87c65132a65c25f2211532633a84a2a98f05c48f754c58972128a3ccc0d70f313fce7f990faa053143c491810f2051530e2c9859d0bee35e2056c33301592aae5528aab06422a82a60c1ef187d4e4e1c08a6aa4cf29ac9c99266a68707bc9a154bf897250eaa5ec65721fd41c6264847c8b0f07f483842c18b0e0b02a5dc5df0e1e49ea9d0c177274152e63f18735293a1cf2a5bc5df0e0649ea298c5310a0552d633a91f48c3b187430f87c8a93352641e754b38cba192c2d354b18f5e41baa57c7d90e7936662ca8d98a95b044c81c54ab89b213f2a46c13f29194e6e381939a8dd31efc3d8873c889f034422746e38dc61ba42d350bd873242f2a54c4431075529e221862ea94b0e1c5fe54a3874a0a7a983d2dd260d528614790baa93f0a3c98e549d84b6494aa4dc5650a0952660e682b2a75b4eb42824a2b8d7628aaa4bcad106362b12a48c291136933b63d787bf0d4d09ae1a08ced04d5113e227883aa91f248c821548d8e06146a245c3b30916468218ec31d17310a1e1b08287217121364268fd4a9133db472d828b1d9d521e0fc89eea45b09d43ac835ea3bb0dbc15c9207245a47722adc55b0fba1602a37c49324f951962ce85970c09508e3829422a8c3403421e44318dee1484218544f866a48f2805c2890c7a402c854544b82ca0dd40ca53278a824c9aa0fc67507ea12a299ac7e52669429685286f094d729ac9c993b515014e9e1db81cf03ae0ed414d83a1274e0e8a448c2f105aa22429e5c2b91edd477e2bc91dea6bf182c87f531b8b3a165c30552d78d820b4a6c1c7e70cae130435244c78196360c3f39249098e11e435247a781964ca226ec1f30f4d05d60ba84dd0a6d06e62de92d681d300d4a2740e381c606e407447258fa6)) (q (ReplayFast.packedGroup 6 0x161e2a083268abf1f548a6455b8bb209642f04551a976225228fc7bf0f621cd2288c7010bc9143601c80768a17005c3aa8759287d137626e8415084e3f7226ece3d081a38ea263cc7b21d1122e1ba8bb68913399c7e0818b1d290f8e0f581e914450f8600b81db01a203540ae80e902b10f763eb8800867319fc9e342eb8fc252f215cc6991c71095623781aa836f12ac26441a983f6157c6d2417b84424a12065c43b234e173a057c7b90f25008e382830c804307bc0d5401d8fbe4c0200bc0cb036e005c1ee83e309121374409894d09f613f428586cb022e25dc4dd8387003a26dc01181a9136600844158929064e0952010c1670fc20e3c0c9802103d20ce4980893e8047005c26e8813003a26dc28589bb091225344bb838707c60f7427e811709f61b2c2d2802307c205ec29a898f05a243ac4c182b9246621cc43182eb06220c54859860312a9007600b84dd1026142c4dd8977003a12244a684c70ae2169401183e107c6122c3e780af02f614d44c782d10e8243ac4c186fd276d02be00b84dd1026142c4dd87cf091612244a68977070e0f8c1ee84fb0d9600742638571035226cc0b38743216224a448f8879015e2372285c01726f5131e26389ac89bb4e3c263c3e3002e0f7427d85a50b3207ec6d2855b0de1122688c80178ab2005a080c6b502010f7e0f781ab0723074c0ac4017836e4e3c1c883610ab2153c4d98567129a15944dd853f0b32005c10a89771b0e0cec01087d107be045c27b838f0e762094129887d1b4e4dbc189898287bf166400b821506760f741ef815b21064f3a1c8c559036e26b41c8848907be107c20384211f5e420c71743918ab215944dd8567129a06dc9c78381072100761d683b3003a25a2261c7d70d1d122e334866b134e533c4b4448987ba0f7c1f18fa30a123e7a1e9c67b16450f361d6850d110646c21c8d33500410e3e0f5816703250c9e3a187d10edd0c2690c9232860707643e442bd90ba21ac19342ab8e0a0c22103c73b014504060808341040e212c85440cb8b32005c10a80cb04be0f741ef93ce84cf4e4c93342559b0e00820fec809100601aa0dac7e5079904c6280878b09f9039627b848281970f741ef93dc818b1edc3d6873880432674010913913450086010899c815f142c29440218042067c4a5402181ca00744b183b307ba0f8406289a1221a1f34065899d00420dd40fe88dd125a247c438826712b202bc0f4893d098602cc9de847d0c6214fc3b840af804203144d087cd01ca032c00e8963076644344ce81fd125a21c491982b71262059405783e107c620bc09881b5133204cc4c082551336152429a87b7110e0c3c19790ec84ab00744b183b3018a268488687cd01ca032c4ce81fd126200840b280af105e06d44cc88e110f20f7c2a085290a1a14442ac8fde83fb15bc2b9899b1b76265a010c021133206de09d8814804307f40db8021018a26843e680cb003a258c1d980e5221a0f8c1f0898702f6266c2b788df1186279a0fec02101ca0f8c1f0898702f6266c2a08167018a26843e6910d003a258c1d980cb0ade238443c85290a5622cc498899d015e20bc0da8999292a122a0dac131102900861f183e1130e05ec4cd854102ce039406289a10f9a443400e89630766032c2b788e110f214ac3d5885511ba208c4ce83df132e008425b899f273a24f4a148915212103961f083e30e8a5342065c01d12c60f7c1f086630cd619bc4cf94c5132d03163a4899c815f00744b183df07c20304062893d132e12ec9ce402187be0f8433a84bd094500760728021003a25b401080e5003a267407280cb036a4ca405741b58cee131a057c0e5015e008400e83a912b20f844a589a3070e533c4cb85990b460f7c4cf86610c6a3ec47dd848909863f0a00ec5a5004613745e082d1019600742cc83dd0b3e0f8c6c381bd0de207f411d92fd05661ec48439301052a06d40a8850083fb032c8bb944f227e1ec414a914a835350444dd4021815e03940d4855121160e4401085a31b860a048a587c5019645743ef930103fa0eec011859f02fa07948bb83028353267489b80e482c3159424140af81ca02bc0b087a71339058687780e5019602c489f40af83e2032c2d280230b3200842d183dd07c642340b080af235606a416790d707a648bc14086f12282452c3d8825521f506a60578161211a16942cc80210b460f741f183290b0e1bc40d4838f0502450412ac8f90a0506a60658021015e46ac0f8801d0b46167c1e783cb0f624a948a583d3050102be2cf90bd065602ba0b0c599002e0aac06585a5004600842d1859f059e02bc8d583d30502452c3d8930121f628bc0d481b4815f032ca0980af217a1ec451782b281cb095407281610ace0af21e9c38f1fe50af64df833507a22532155c329042907ce0f9922e82c3095407282ab0ef62f0441494cf02c2030c4d589891b0e0af44b991c5135105863bd8bc1105214fc0b082bd8b4a008c16881bd0ab2260a0dec1f9065604e4a58830a82c3533c15e8bc1003a167c1f083e305de0ec40de816102ce05944c68995131214f46c387410f5a1ee44b5899322ee43e41c387cd0df2430418b86d30476249448f82af1226237414b871f0cd2179c87f8990857b0f7c1f185710ae6489c4d241bd978207a428f8d87057a04c409983d3037a1e344df41bd9b0e) (ReplayFast.packedGroup 6 0x13c8324103809e040a273c04f0f91079602781e4887b07bc9268158813b013c35f809c852f196c39c40db809e26cc1ff404f809e036c6bb85790af6101420c91311b51078e142907e81b734e40f180db1a8a107c02740db809e35dc63d8d3f0af621446d0843d193211542368d9f1b6601f4856804f0b6200bc6bb857b0aea224c446881111d641fc142809b01b6413a0f1c407009f31ec69f8d1b08e6346c14b87c50f661a9463d8d3f1a36013c23a82971889013e68d82971b9e013c2738dca809f078c68d82971bb21ab463d8d3f08ea327c6bb92d91b42142427a8cc301fa00b402784d089cf31ec2738d3e8aef16742cb8608887b31ec2378d3e809f03f402788be866f165c30342ed8d5e0bc46799021253509161488b511369077e32186a483a3097484f404f85da013c21e8cb5048a33542bc85771aa234349628d3307b61ab40e88c6504b6420ca4f909f2582351419b8d4a83a30bb421e81df03a2019c0ab4337866e31cc5f78ce6866f22246498d1a852f31ec2338d3e848b31ec69f84f71a5e0bb20f1cd1b18f613cc69f41d98b7a0a5a027ccd518f634fc660804f09d24b346af404f99aa343466082ed087a1eec0ec8d1503c60d74122908304ba16ec84f9027042a317c1428011002a00f4696850f1b6a33446f08caf1a1231fc6cd83d7009e03f40c48c13100e0cda122ccc105da36043dd81d903c60d746608c7b1a7e091480b847508e60a7a122cd45048a31fc2118d9a848b0bb43e086bd0b8a20d20f1cd1519820bb421e81e319e2354435e949d0b8a33741228c8b05da527411f8c6519ba351463985e925aa1cbc693807d07b200b410186bd1a6603f43f987ef1072201c90782ef059e005485d82851a6d091610185e91a8a4b5484f821518be005416782ef18ca34cc6458d270e5e09141ed80fd24ad33c6176843d19e120d62878835059a0054958821483c700f417687c503c60a4410b909b0b2a093c1599490998333041738d1485db0bb46884d2fa93a34ba66accc11b1633526d2c263213d335608b8cd49b17330416f8d771b0352746a84d779aee3302678d0831a5d330665a82ed087a3442176c2ed21060c440ef81d102b90bb618881df05da330263dccf105da31ec66a4d6385ca028a65cc221116a358a635c5bb04a6161262fcc6b006200ac62f4c6b997200a46354d7ba10605526bcc2f1057d34b62bc857b0bae100a678c1d118f6077c841815c99ab077c660c1d102b121862358860993b1764304443da3f20bb212bc2570b76439a14bc6230f120a5c33042e9887a002c1744c7b83be31ec12d81d104ba33c2649c5ad25dd208641088f098f731ec8fc85bb0a7e15e42bb909f042a00545964c7b85da14fc2bc8577213e141459685c524a92f06398860c966b006403b472f809a013c66a4651945e2f5a298c5650dd64382297c52f0a611916328895d0e5e1a942fc86448dbf190c32785a68cb3191c32c865a84d71abc2d787670c321b7c481901b01ee09aa06ac0d101aa258a599c5b30eca411447e4abf8b6e1cc46b94a2f94e615045e549c18e061ce24dfc0bb265526f60f7915b02560e424ddcceb201a49e24dcc7e7223d26de4ac81569367018489a49b1864207b41ee49af813246320f8c1f10162159c4c381ac84ff0244316827e935b07bc86a81aa9357035401243c386360f0a4d4c06500490d461a883a4917b22f447749a78d421efc3d88736934b151c2c081cb2425206640c89f0934717644a849a18d7a171428782cd002a089410a499f851e405a4cec5db242d266e26f86bd02291b8e190930f249d005e00b86e29333005ca594649802e19224cbc0172985265600b91f281d3005c0744993802e465a4c8c017157d244600b891089c3005c2704753802e1d4a4c7c01728f9263600b8d789233005c48c498b802e362a397c0170e5d262600b8d7a930f005c8f64985802e500a4c1c0172811196e00b865a9303005c599497f802e468a4bcc017287d191600b864492ef005c9e942fb802e0bea161c017058525d600b8dbe92e7005c8f4496d802e41624b5c017246908a600b822892d3005c8c44963802e4852097c017025d129e00b84a692c3005c831495f802e43d24aec01721c9247600b891c92b7005c842474b802e1d2a09ec0170279256600b900492ab005c8034025802e00922d3c0170b4d254e2f6871c92a3005c819862b157d2536356929919263362358c6b120d1252e3dc86a68607075c18148298b2e20a22c3c3810b0d130e33584c284cf0ef41334949a4d24e9a4a3c7c7233910c63e98430928b1d3c98c493f83da510a49ec0c3229d20263838808925b0354a0f492b8e9e4d02195c32b290d24a609b90c8924b07b49e3491f8aea412a33cc54f26b9113e33c844e91f307fc66048e383fe34b246fc1ff1b0121c60ff8dd290d707fc6e8486983fe3272431c1ff1ba921760ff8db690ab07fc6e4484b83fe3732417c01721e120a62ce9378902b0c449fc41418e120502404c59d268d200e14a932290030d8c9da46378b6218da066c0cd10751e9e1b187a68f5724ac44291b08f4f0c4c9e5478d82e2154c8ad477b83de47fa19bc02f24c506d619b81b48edf04ec99746b5a84e0e8233dc7d128491786061914c867307b43eb83388b4b17b42f545a3864a17bc1ee459f82de4caa2ccc541071d))) (q (q (ReplayFast.packedGroup 6 0x4d9c06380c903ee258c6c940f181e201d46ed40f1a26e44b40788aa724921f9c8008caea26f44b4078917d06762a9a886cb0f221a2c0a52cca5926962caa269c65b09a51e563ed87949f8b3f1459251358cb6412c3b984e696530c8c8898b2880bf017c11c512d847e370a1a6c34d10b50c0e0b88302995f1a8c3538473195d44661d48eec96330dd458c5113863e0c940514c6786ce319a886c381149944163a784e6a0171ee43ca4fc5a6762d02181c1d7060605bc8054a5986f60de452c4fbf9c663f142148fbea1f705cc4b946b58d6a0ea287ccc8b011e25ca2eec2350bb943de4c08fdc81e30a140788dc29eef4e147bb50f5923214da09ec1d3012604f2879c38314da0dfc53c50f18856382a7cbc4191f2d42e638585e495870edc0f2431d95860c72030c0610276100a546c7af2555040e081810d0a012a164ac802502060562540c4f509010dc61b88a8515020dcc5464fe99e06108470349a38fc21cd43e187e10e6a51a43db87f2863b268c051832506393a7e7248eff051a3bb2143c2871fd242e25d3c5d50e211b0e361827c950b0d941bf8a8481e303c48798477098a43c474f93d5174e4f42879c4c501e20a1435190ef8bfe4262078c4c5050a03c412f90ee86e30df41c4837117f92e9e2fc8ba6a1e31314142907f21df46bc351438386ee0e0c1c28a8c9d4b3d7420d8f1e8b9317242e685cb07fe3a92876cebb1dfe0a2c7244f7b884a3c8a74ec81308da1aa2746ce9d05b20b947464e9d9d3a0b5c7bd50e983f243ca872c709110d437ea16907f24d918fe0ed863f05654326864833ca1af023498650c9a41640aa85ad1d102b50c3e384830ea16305bc1d150918c5e169a845c12f219d421e64c9128a0db1ecc83650858b6e1ddc428508186be1d54778507d8b6e1adc37850718b764742832d2af214d418e35b86bf0a01264e3df87b10e711d663aa8759132541662dd90a6a0af52b48214fa38bae50e2284c5091f4540863db9020a097196c39a47078fb61c1c27350458972415410b503f8fb6328a819c61d0cc140863178708a01b042c69c500b8c3a1d727e1c7db0d41257e0d08fc28e0f2604200870712bd401e222883aa00b2ec43698c20934f1f844d3494b8f5a252a7fdc27b04fa004c2ca82169f8747440cc8fc29fe7523c81c4feda3a6056a7eec04f08013f263db834d061d08ee02d823a931300644c44fc38b26036a7ddc0330f893ec60af846d1b2d3eae33b83bb0fc2196c2734fa9839a0754968461f8c3e3e8e3aa85a6931300444c44fa1a3be1c2c2d34db39b6630827cfc5a105013e068a587b126013bc63ac85a69c5f1f644a24e2d88d64d9a384c70d0e12169a1a7c3bb04f20d3c4ac81e49ba7246429d44059ba63bc471784051c593bc6208841d1f3d145603085149c3b38747be84211f013a7e0e781e101e93a5674a8e9f1fa21c647e24e9f8e2e1c6c7e4411fa1ee047a74acf871f061c547c04e3da326085a041c083017938ee1eb83d91f5138c62e08d589bc30b8c05147c9843208d40f2813d0f91262600d89889bb307540e681ae9bab1edc3d6873685930b242d34dd39f5638c42058fa08af3196c2bc495b92b2256a6e8c77d0d6d373e80a8d069b9b4acc39d85bd0cb5372e4c381e49b93041c0124dc3898a41f42dd933c9b7f1d943b58f148943059c3a184a09b6f014c99b4db5a16a4a3240ec959103936ce18b8be0962f2c5c57f8b031b530c6c0514d799af227aa6d3c9190a7136863a985349b3f1ebc3df86a49b370cfc4914d8b831a1dac53c4d81826a04526bcc4b1165d35de3f892909abf1aa461c4d518f861ed439c41438e06050a6a5cbc5014534267788e9f1dfe080c2e88d089a8b264414b4d099e02342477d408b811e022c3dd4d3f9eb61d947b041dfa5621ebc38481df0b4d236e7978ea90ba2236a0efc67103bd304e9468c13100d34e636082ce9a6f12bc62946298c521142699c76b0c7534be30c900a9a5b4fdc1e34d27987a12c451c4d1b86aa0a7a08dc07d031600b404f92ad023534563a9853a9a23185c1ec85af0d5a414c8274d0d8982204c306450b876e142c2734d099de60ba477b48db9ebe3d4479d8ea91eb63d8410182e88b23248c3ce92c485d316bc30b83d90a4e1ab446d8591114a22ec1744c03805a300c9534bc58a422f12052c96b004a139405289190892024a679c3b50fd21eca678c4e70f1e339e1db83a483e304ac0f84cdd889214da66ad3ed279933460bb8cc382e60092660c7390dfe0b3a65ac67526e52b764ed84b115b9145628a8b0c995f454c8fa93d4993f19ac4f84c99839a4692645c3b90272079263fc0d1018e132263dc4d526ed31ce2da940098cb0d244914c5f83f6311609d8158987f0b646bc405f80be016c0f24ab5811a07924dac0c30cd244524d9c33b02b5268e5618ab501460c6c55b404f809e26ca4cec04f13452606027899c92a3013c4a8497b809e50ca30ec04f0c39256e02794c0917f013c96b485b809e4202428c04f22e920e60278980906b013c9c146bf809e1afa35bc04f0d6d1fce027921e8f93013c7f647c5809e44b23e0c04f28891eee027903e8f67013c95b46c1809e1b023a6c04f24351cbe0278c3e821b013c08644a7809e129a303c04f12f517a6027874c8bbb013c2ee457b809e216a2bcc04f12b515d602790328a13) (ReplayFast.packedGroup 6 0x17fc14286970d3a1a1494990a11f463a6430386110c5a38cc5358f1f1ca63d7c04b92a29c673ed47198fa527c63f1a823c2c926e65124147815b0bf217fc87486990d3a3a647c4d18d1fd13de609d82c926e651242ff82850d321a5c34e868525263e8c31690469d334c649b34e8b9d320b9416c8e8a9d333a6416b8f788c0f181c7c492eea6eb126c06d537385921a6402f536f8a9e120a877d0ef204d37f6018802b1bf94d9e3a58790a6c312e4226535f809e079406d80d1004936ce6d9831306422fca9aece4b1e120384703534b92b201929a4c70911294d1e00a82d0a683035464c533d92b2433a55ac08915694bbe30392eea5ff005497f533b816e02a44ac5337820e216a910c7030e7905f691080db07fe00640be5335930a416a673cce720f94c06380930084ab09540d7532988661e622eec3550bb9475678a8f130eca3c3a31bc63711f946267428e710516390a823ceef1c0a3bfc9f18ef29d134ebc9dc89ca9c6f3bbc77f8e4919ee3aea70fc02f254533de0178cd58c324a8a09ec1db027931363a883a095cb47540d9491f85ba0b9c7444637a08e18da191c5411899017e02f9329247e1a8c8c4933517aa38da02fd329281e48fc8c48219046a428402f90e9221e056c70f9329247e4acc351918926220c8c33b9187266a2b9467b888719a9017e3f381fb123e017a70fd3291c3d4cd6a5f91eaa3134ca491f92b321d2225418e932927c9389e37386ef0b4d09062e7824101cd387e7138f8d0856387a713c41f0842389a7d1cfa30b4e263c8c45329a146056a7c4c2750b4d38867108f891c3d021e04382770c5d459e01e908886470c748b38d4b15ca0c8c18f8c20a6471004226805d295132b6656844c9353024c17d89a88bbb18ac3ae405f8bba017a93ed43b24f90e9e095815a869f0d3c1d3531989ee13c48f090ae8a2b1454255531389f20392887c1cd221d4c466ef815a9653444c5948b02a61f0b64051530d98de0e9a8f6c5a108aa111c8f653078f66169a93ed33107f649f42ef830ca5e31a0497853018e061002978c0d705694bbe8df85a68e23139c4c087108dc3189c31585748db71b842c486daa2d3153c8b452d9910223ec96852c58e024b1296bc54114654b5638192b29c4310842038e20a5a318d434552cd8b725002962c6ff0dbd4ade167905f29194ab64ba84a2a5572e941b48bd6a3df16848f7436f97f60dbc611529b98a628e42598c3ca51b112408651a583a64692940c4750b0549b67a584131e5548be282922f0a0114f648c853ca4cf1a1c74252578f861ed439a419b8346066c0f25255902a028a810c7bf204144062c99100a49f39dc78a82df1db1370e0858dc2a37319cc2f247378f861ed439b47a1a3721e821ccc3990365492e2de861d0ee61982314c7750e9e18a42414353a6260b441a9829ea4933fdc35e8ac3821e042c56182cca46b45147b1522f8a5a1392915ce751e020b7c76b4ea5a4ee39ea20cc4191d49487e01b90892292171439d51058fbe4412906c54f2419486e1738f6a9ef716548a44e4d9c9a00c40178e42883310647bd8f1a8833106490cc41f1e95485e1c4837d176d485608393ba865b1f94382832ca37317cc8dc8c248f4346e4569448f8f42123a74dc7d90f2539b67e08e6d03123a6a905c76b031e4f128ffc59b0b2a18228f9c42523e547de02c92f08d931efc3dc86c912e937be6f780c708fd47d62ac8504866f167419b44db89b636828f9c40d1e6544d63ec9134a3df165c3304815902a4f0c77e87151e0147b627284faa3d325d42544e4d9c9a00b473c51df8f6e1ee42f251b98be217b456a40cd897603324bfc70912fd46ae7868f6105ce39fa8d3c7d10bc10cb619693a8a34b072c0d5450b8fc2142a176c2e505d926be1be89aea34704e49bf500d85ba09aa1f0c1cd07c129660d29306907307bc41c438387062962718c1dd2019327e25a8c9e92a71f4c4a94513895e144a46bc02f11ad20a62d0882899ef010467b4c7b85224dd23abc75718f533761498e3082f305e466e4949a57e252209fc13f273544ce1a48597051e16549ca82808bbb08642ee43d383d20f4a1e6c54107992136145884c828b1c3c0a2507383de44ca164d3db20e508ce8218233119505ce0b982c8a33b07bc86e881ca32f3c347af8ee31ec209ac7635193811202343dd48479ebe3c7c76388471ca511fe23f84510a9e121259ac013166946368c68d55a3260dec1c08a7295174e645454cf79aaa33da8c9cbb1070e2a1a8c6ca9d18460de45eb5005a00a308a098c395124604c27c4c4151f11462635f851aa2fb0a3c9c3517584e60d7a164c2c906b9370e08781e481e303c48418dc298df007c0bb8c6e9bcb45d46f28bb106da2fea6f2cde506f22e928baca871bca2a0a8a7cb8f16ae2e345a691c516c5452e3e686d30e3d450670d84211e4d0b2613a82c906b5122e2458ba290032004a5251378b4218ac5d384e692ab255428d512d89aa14da87ec95d2121436e4c1873121b5265e3ed89970d4219c400b851e898b29141c08ae8821b13f40868b2c81e313140784dc3898a370a078d39101e1370e8bc80f1898a03c46e1807521fa031c06489631931400638194ae9f43261427340ed81da03ac0f24ddba35e098a657cfa109cd2a9e4c1857a84c31f844cb40f1898a03c46e1826121fa)) (q (ReplayFast.packedGroup 6 0x544a4d452d813a4e4403a91490b2a4b0407a814b03ee0edc0a2c1e501da37ba04ed39100ea45242c9815101ea5274280806d00e224642cb811109ca420c0ea81d7028a027498e869125ee4f3a04ec075067a054407a85010a0a01d40a581f724520794296809d0f0a43ec1d245338a66120a04ec5012452147ca10809ca72b356c787539194d64faa978c7af0f6e478427b879086fb2ec4584837d14e50ad65ea82b525e24c0a925c7b70f5a492a89fc567137943e64ac8f7592c60562047c2d1011e4e8207ad39101e938b61f49148811f01b40388dc921f2023c90183b70f752fd689892f70e1642ba07acbf503ee03d4716815c97eb07dc07a8f7502b92fb64b5831327fd25ae5fa8a7d0a822fb207ad13f025a04940fb8151272a25ac07a539588d64e52799ce17082a3cca9cad13f02a229ae092812d14d54e4e19a909e8e4b17b4392539180ea427a0a2c07500e207dc26c920112d625cc4728177011a3c7c0a2538f8276356c0bc8958a707074c1d483a506be09cc4ac50fb82ee43ea985c13902ad356e19185211892356c620513fa13e01d48b6807503ee4c2c89f537f9e4e3afc76d82891e494dee0ed811513554de68c383a4a6ef00f410a537383aa449a043c08704ee0a7a90bc01f09b22552112c22510a543ce90b90f2a17328648bd8a309a7342e469c536da24e08ec1574c2d8ae215cc61653678a9e46d2834c4691e0b195c8344d6b85e235aa6b0c4131e0905ce00f81730505330e1ab8df7198520061dc8801063a35828e3c8151f7e028a8c9d01f1e9140368c98962868b2b0c1a24b1d851e471a1a6c7ad06990a26144900c870b0e1458e521d81524872910c7e3244144161da9104903312d440c50f983ee43e2842c7812109357e2568d5e8943150425043cd83d60f32119c23326610d363dc834ca6c34fa49f34b4196822cec2a08a529cdb0504116899895373c340c78f5a86470c8c54d41b1930e06c25fec09914e50e161bb836b070a2ff271ec5c11c7912262448e6ca64b0b3c166810f218d27be19789ee95871ebc561461f8c3e0d727dfd3251f7d3a2e0518bdd9d162f729aec2671d2a028a9a5ceed1e020b7476b5325a64a3a1c1708f14a64b0b8c1728e769f7f3bb478082e71ce9370e6e182ca9c6b38d47df448b8916028a71ac425084e38d298cc83b094a19f420052ef9d92245479e52aba0d23484006d069001a427a4e7c0570a19003614d825b20d20034239940d0cbe11dc2349493098e29cc54d918d26ba3c5436989cea54b26ac951c9751075495e2f68a749c8b3d3c3b48f4889133914244501f9c2a038472a400da3f20032785c0d50951003614d906909de197c834847708d21174239863119c20a4ca20812b231a3af4006861b1e0d0aa611382a892db089c4b6485fa876407c7e3400d90be3c4478a8ea11e1e3c2c78385cd0b56003211ec96d04793f167e2833ca4530ee492b833c92fb00544be859d254948667938f3708123daa8f6c9ab095144de5e984b5141d42e61db82caa00f00944d59006a0d341a4718c5c125cd106620c90b886a30e941db8350961b1ebc7188b0c9a6b345c69a841f1a81438e2ed927aa1733d1c90c8f1aa0f726ac48884a48c931df432450699c12158c834833b18e53c5e78f927e9c134f7470484212861382670484151e2d0d460f2835109cd3c7e5098f1e81a741ec06980d707f920be48e918b105d3c7e78f943b0b264c924c7c98f23d5422e0e68580a0d309743064e45831a063c72250658ee61df44285047802242227e9d34b00493a5e14992ba98ab062c0c78e96905f20bc15642a9855225b2191c32318a93f1e5ea903924fd3f163848f889e3f284ca1d891d1fa60ab25a9d3a107492a2e85787c31e3d29ae4b5912890030ed41db826689172d4c5454267891629ac13388008917099c2458a6a9f6b3fe482f84fc9f4b19ac47049ab81a226aa341c61d0d06139a74cc9751d3102be3d880ae9f13501c19e4e9987e642e224ec2cb12f60b346e1849d26d90dbe9148af686c73a641b7837b06c63022480c901278d3de6a26903906793c7e09d851b1dab1ebc7184e99a5562ec271bc5ef20d138ce0b88536836f115c0db4e318f6e1efc6574b2997ca38c40ab4533822214ca480c9010d151926373877313021922561c7b70f7e1f0c657483995860b3a118c23110712aae5948aaa907304e441c90ce812f25a4867405f9c66195c04b826300bd38ce71980979c6e195c04b8603262138de04b860300bd30a69d98c289b0748fc44a4097812e098c8748e370cae360a71bc0971c67098c98843899f8a38cc6118389150d38ce1bf837d1539360e91f8895063a025c9f2462f8c32185c76a410185aa040204bc097025618ba673c2d505c63baa317d08b012f0b2434b90e92892025c1dc815b21c6041c34e885b26e617fc44a870904ea1a643db862f08b20a7c1ca8ce7266247b204bd44905921a5c6c190e9012e38866d980a317620c6c5ce40979df2025c16493611c41025e04b82c926e651241428e3320ca1a643428e369c67056c16493730bf217fc34c90e90d3a3a648c68e1c812f0b248748699012e4dcca24828f0bf217fc34b869d2526428488791370c0e40ac2d382830d6e00649b384011f124f7204bc2c921d21a647bc80f10c1e411c09d937328920a3c148815b0bf2) (ReplayFast.packedGroup 6 0x344c6a68d0b19c60a246a347938bb61e4c04a81e101f2354c4308d0b1a26338c14484791a8d21865d48d4c8f2702540f080f91752354c2ed87b50f7a1e4c1db8d4d1a1634ec6718d130ed20d0460445db812a078407c82991745078600e8c5910c22ea422f8d4d07ca1ef43e381e10f6a176c235847519a634ac41d8d3b0eca4a6a62cc7b5039e11ac94048618f8e1ed4938886100764222430c7c70f6a21844c14ba9a2122ea412e908325252ea627c8d349747497c0eb83b5034a1ad253bc0a317420c6c5db42c586ae29dc1628b0f8b4e2c0611693488d2700c462c43858b7a1a4c83243738676056c12f873a86cb0e141b98bb7161e0d945d443738ebe2c041b9837f17453fa605a89589fcf07bc0958fbb025e05627ddc16f26561c8419d801d03de05bc1db8fba9fb7413c7ecc07d24c93f5e25389769f3f3fe46604f87856e43aa7c2c61920a618e276accd1218d34e684f85bb21063dd2180c7af060234e2527c1cd03b6293a705c6571c16405c4c145179daa145a705c6571c153e060e681db02b11c86095812f0e41382e2da8210881b10342138e0a827b04f4810830c9efb11b414f4c9d84a632727bac60d21ce017a7b7c01d282d015e12c80571d6700cc03b4e9b803a048c97f4e9388d61a8a748c253208e45c272ec25d21112ade0d19375033528fe51f838707022ada51fca3f06f62902657ccaf03e137463d787e91f1133ae03e92872366472248fc91f1d223a4a5f7c0bb17de13e4a0a421384263f0a5f7c39f1655295e1cf80bb282a442459547d58efe1dd435b93068e3f1f5438f498384ba2fba3ccc983281d0ad615a8798810b021486b81ac94ab12dc3fc4a53a7e20f9a528d263236633aa28ac1db0a29293e01a8158949b01bc4b442ff8b2e164c17f46938fb616dc3b986410d26374498349c5803a00dc12f941692872fd49134941928212b4a498a52928329344a08e5d14ae294474d8a4f1d6629542f683211df9250672e8a571d36293c7598a550fae00744e281ed128625042f38a4d064226c49e387a50cca199c43f8881122623ec8a5871f0d161b3c2d790509e6708644294a51862200744e28e9b149e3acc52a8a5306722944768c4b729253ace4dc8a529d374c245294e5d8e92294a392c725124937be36292c50676180c9594dbf91120f9a08fc6af01f6047a6d4d27d2401232646491109aa312dc3544d1585960b3400f8f9e86130c248d844c3a782130a664c7d10ee131363d8900a97ef264439a49a58032004c03bc01d00ed22c62a384d5134a16043db88b097df094c12f805e96a70b7c97a4b2b8ad606ca58ec015003601da06cc05301b12c661f9851c8aa7154c7ff4a9383aa4dea535c3f30689031e0638f1092e73c9c70d84231ed524ae2b5879692534684a0291d680e311cc2df80708bb711dc9f0449f8bb6127a48ccf33082643c2400d34f164d140627f84670a011e46495941b1a291e163b48dbf1ed917767b287671ecd14c636085dd09cd03d607a8e788a5b2c6459543838a4e26ea1a8c027005a37ea18ec5af0b523daa18ad17d0751088e2e68222843b093c84d42138f621ee43c841f7876a527491441f193021002063cecb1ed63b9c1448f688167018c01240b18f1e31343cb4075863e0c5458940718e963a6a036c6bd2649007603a807100da07c400e4075a72202c400ec01d0166007406380752135031e00e80b3018d040e7f381031fb216bc7eb41038b5216ac7ed40f59d06108c6fd40ed8b5e0872064c38301d9031ea2480f50ac502967f48f0c813b0c4c1908bf6811f36a45cf408da3f2158a00ec01d03b6027406480c712c607dc0ac401d803a02740fb8929225201c403a80a5011e0ee46458a85011a14b2047c09d003a48f404740f388ae0bea047d12900ea03c407a809d003a24a405280f303ee04ec0ac812512c61c9c04792c312c637dc929921f02764364306831d020620041338f851d663df472e8f6f1f063e1c856900d1da217341ea86af17de2222081d2f115261e5a079d12900ea4b0c052912900ea0274494801d01ea07dc90f925322920c742cb80f3053e343c80640f382b204d49d640eda1e64432052d12900ea44ba00ec01d0536084c00e809d0206029429881f7076a079403880f312b223943dd80f501da0d3e14782fa820701b40fb81db0f0902961098075013a07dc05287c30f6a1f1c3de81dd02b20d448a38584814b07dc079801d042601c40368531013a03d43dd88e5150a02945a980ed88aa4a32052c565251a058200ec21300da02740fb89190206084c038809d03ee03ac00e80a5069e3e02052c53102060ed410980ed00e201d40fb80eb11ca04d43dd806d01ea4b9458e80a50a01040e081821300da02740fb891981e64d943c2c0c71ee9040e10980750a62027407a81f701e203ac3c28cc90e76354408185770f7623949d64785842603ac03a853101ea07dc078878509762394898860d279d1e161db83a0842702745359086814b084c2cb80a48a634bec03a92e92292164c841806d01ea12ec0a2c3ff279d04462989238813b4e440a5809d01ea527403a81f72292420c9618595123248a40a2409da722054407a949d0a0204444b9808d013a01d449b852da5860a7a04ed39100ea45242ca92c101ea52740a581f7013a14b43c283a512330ed40a2478581ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x342c93585e7030a342c94e8cb1062203e20c2c07b030a13e42f383111a9a1cdc38b930e830b0c440d5407b80f6179c69a40f99a9a1cdc67f40e184b607da04fc01d099101ee070807b1a2e08d41db81cf03ae0ee41dd8d411a26338c9458d23013e466492f827d04f6351c64385a1003e0a341698d0b01f20bc468791f9030903e614683b707720ed45888b1306ce0da4675409f87760edc9458d231a26345c11a8285043e03e4643802f00fa09ac0bf809f100e204407b88f1253a1d8c9378d0b1a1e351c17882d50c2e406415f8d4d09e234c2135c21f23f2344c10f82351a1e4a744488d0a843f1d8c0d5c1dd039e0562070c07b076e073c0eb83b501c2087c6a08d131a8e437c14e81ab0cbe099a10fc07b253a08d41db83b91a82344c6858763068235ac68740e184ca01ec31880e101f20a7c14391d3253a35046898d4d1a161d8c3aa826a830b06ac4a08cad1961038607087631a8103860ee81cf1af6350206fc06f00e6009203dc07b196235041b0823504320ee406f801d030a087c68587631a1e420c16b82f118c6017c5a380e11409087e68b83b7076a49cc9508d311a9a03f42d9903d111e23cc10f869324b24f7a10fc2e50ec6343a0c2c0df1962345c4a48d47030a087c939848d1a61087e6858cb101be061411a81dd07721d8c68782d705e229a484190ce81bf4164643407b9a824a74685801d06c2345c11a83b9076a16ec8fc85852106343c4c18c6305e2107403d8b990756281203dc23501f2350464392bf1a8e16ec2c2823f253a342c8fc8d0f05e247441478ce32106318c026821f1a2e16c41ea861905f20a1403d841d005e315c1b082d90576353406f84f719ee0d0c69d421f843e09a215dcdb50576304a3b1c1dd039e47e48418156875707b45a34343846a0a8c10183b707560ee41da84c317be0d0c15d901d0fde1d8c8094b4787720eec1da8b471732130c5cf4d538ca6084a4aacac312a9341e1738d069a6f007401d4d2f9c3234ae2158f5e93a700744e94d078ed229e23eac5bb04ba1cc43ea4947a6e60c523ead103128e460c3ea4abf8d3a1a5c83e430186021af455f877f0eea139c4ae906c99f73d7c8418e1904ba427c2108f248ff70f6403f87fa99e745bc7a74ce7a6fe3c0a669d4171f2932b60c48d12993b09748f842a78cd60a9a387c3b90e1e17a248ec5d912393166256801d01461aa489b4c099cfe0fa420f8e78909300746b6421f9092087a5d4cbef202d2e8e7058dcc856b035c15a4b19802a485a26dc59d09b5152e3ee854a86031efc18045158f7e1452385c70b163105de0bb9174869b1ef41a6417d8b3a05f25cbc253204d2936019907a8c53175c99143538ee618a2087c10f06a5136e2cb84da9377175c6564989851a482a48cc6eb2839152e3a7854a8d4f1a9c70586a4921b07ec89241b183de06c2443c33b0e7514cea0787db0f1e1b9c4c6452f8a66221c297919f213e219433a9303279d1d7648c93d68a67221c29788650d4604ec299875d23ee488a3aec52f110e48fc8f54533910e14bc432919f0d4648fc8fd81f90a660e348f591f71bbe4902299c8870a5e219433a86730d4648fc8cf91fb03f20ed485791eb23ee490427784eb01b6445c29940a181421a92297c52f237650b4874452f921a1a5c8cf91fb0b7608441c6909f0fd2161488b8d87076a41f4443931b286e182c679875d0a5e4dba486d19f110e1fa435286731b0e47c2443d19f258247ea28cc51b0a32177c1ff486d9a6e30f2430ce1701c23d2a3c9c5bb19391e1623b8e9285430a847e346dd8af64c420bdc48702f517764c480768617260c351423b83b60c2c11d45dba2e2017a080c6c9095502068ea87850bb900ee2ed810120e2405c07c803b010642fc04087bb0ac5176e054810120e2426c80b8a4d0ac50b1676c8f1505b23bb2080c5db0532513c16285db0202096c8fc829d053204ac36e856308d6524c8c646dda64213e42b142c58bb6040412d82991c0e47e4788842b1e1907867868f030283107c78841018bb600ec080814d00de02ac87c410183c213e414c80a502820a7414c92f103c20a44850923119fa221c27b84f10dd613e43af82850dba040422c82c882030b1408046dd90c23ba2162c2c51e7638342108f18858b0b147708ec51e3a0d042d88d2e858b149c1628eb91d7e4b7c68342c58a4e26ec93c85b1114e3b6c45d8d0682033bec7728ec91e7a04047a94141815602ec0f085db05220a644b184f900de4284052826702820d5a144c2670149078614c82c503c23b6414c8f15053a3c4c2d785db047e3c543578eed05b23c3438c80a30dba1cec4868c6b10da33ec75041e183c2041c2ed803b24060a2416842c58f260a7414c93210283041c2ed803b03c2480c1688267014e05020f0c5db04160a4414c82c5214207823c9c5db05220a6401d879319860d5c03790a08f270a6414e93210f25069e0d3879690c33bfc76682d50682028c92d8b96811b427c0a8808c8bb700ec84485da8f2702ec133475599ce4d2a2edc4790076505c844909f279d160e3f0873888f3427c2b142c5807601bc0558dc8851302ac0a041e186ba0b143aa8be481f302540f0828908c6176c6a980f91a2e2ea423c8d131a9a342c6718d471a4616cc1a087671a5d0a263da809503c2176c5d481cf0f26160c6a980f908e2) (ReplayFast.packedGroup 6 0x1e46a7890b0062231463e8b0b1bea37ac20389c51b612c2e6a78031118a01e420f8dea9217233400e890b0076331a583d08318b9242e20f840712162c1c01d8c5c960f00ec529c9c51975242e01d8ccc919b353c00e852311c610e403c8cab194a316ca3188cd000e0884a2e8c9b1ada32040288ca1192e107c6b38ca891db11646e048c58b66231246acd4f0b660f9c44788d328c6378a467cd4f0b6610e403c8cab194a2316529946290d300c436dd2e128b9148e471843908de322221cc8e31a9e21a421c802f0b5e0f9c44788d328c62224003852308aa378c20f8df10a96108463c454b938a00746b68dab00a2337a291c5af1142349221cc8691a9e15c458584390a96114c2338dc10eca518c46788d311aa2314476890b253233d458380451b7a1b6c6e285230e3239746b246db8e2a49d436d8d5705ce31946b74b07961610e4229854b09de32fa2a5c439161621a46a7854b1b72519c45c88d128c6119c6e0454b88a610e65858d4f10d235f421c8b0b1afa21a404a80791a9e15cc2b88b071b1a1d94a3188d311da4a646778b1114aa152c22084d518652c465888441168f13546164b11812218b403c856f0ae2442c6208c4f21c247aa583cb0b160d10e66c28ded08712c2e6a788691a32119c2b99041114e234c69e4b0788aa35f2028c5730ae20142582c07d0ae615bca29843690d301e46a445439ace108463e443988aa363203ccb111a3201e46a785b311422c14644407980f22c445868b051a9e326c42e8d7d197e10e42368dc088732c2c3b492bf1add01e65888b0d160e2c146a7856f10d201e45a48d4f160a2c1c5868b110a8616ac03c88a1172e21a221bc56f28ad01e643485730ade325464d846d207a3294444888f01ee0884469946d087210dc2a28c8300f218440c6828119220cfc1a48b531919150e4348b47192a326c65485b50d3211b481e8ca51112223c11088d328da150c641875f1ab12d1e2b78b47169335f4236903d1b822d244474b47968e2e5e2b7846d28b651d46c64b49831651ca434c86910ba237c5a3c5b311412c465868b051a9e11a45884b138ade31b4a3b8c78962321a442e8b1108e621aa588c56f28b6229c45d88d31622515c47c4b1189de519c42a4b0d88ae238a585c56f27e6520a450d45b11424bb2583cb051a9e0a4c64488e319ca11a468c85b311c62c1c22b8d24960f51e497645438ade150a582c47111c526de0f790dd136d25b6039806f083919ee02783fc894307a4250464da5b219ea320c64d0c8225b255fc31121792ae65908ab88603518431d407b80f60c023eac07b0fa92ade03d8abe956b01ec7eb438580f60e12045c07b01152a9e03d8ab6950b01ec55a4a7f80f632ba28bc07b0a2d07c603d81f08a6301ec2984a7b80f6370a534c07b2019296e03d8b0c8c9301ec324449d80f61272341c07b0d05281603d933693b701ec7d1417d80f605f24cec07b26bd1c4603d871092a301ec4a846e180f61b824c0c07b2495066e03d819a92f701ec553410d80f604324b6c07b2269257e03d90f6929301ec54248e580f6421245fc07b20c5224603d8fdc90b701ec4af470780f61c1a2bcc07b0af1036e03d80da809f01ec027485180f6267241ac07b130120be03d897a8c3b01ec30e47fb80f622fa3fbc07b10b51fce03d88508fdf01ec41a46bf80f61afa35bc07b0d6d1f1e03d87f28f8b01ec3e247c380f623923ddc07b0f751ece03d87b28d8301ec360474d80f61d32253c07b094d15ee03d857a8aeb01ec2ba44e780f6139a0f2c07b03c91ef603d87db0e9e1eca3dad21309aa4fd22f4c07b20b617a471345dba112427c00885da8ec70164759475581462c2c5828513160d1cde4ed84b515e11b7636e83330e762e5ca1146dd86663fb437692e28a5b0ea47f383a286e30dc4296469386661c143f1881303f602b427b87388a5b2504633852c85bb0b6c16e8e868c3701ec36e45098f6e1422300c07b029a129a295c013003e0ee213dc24f0416082413d45298fd21a9a246c73d0c02351220ec07b03de372a1eac1fb12c10eee33180bf23350ee64b68994876f195491f807b0caa1f6c7d086a0876b0cec39e4331866236a21d5c0391edd0e1e52d8b4886f7302474142bf847e427c15f4341806e0d021b3c46f0a090d0e22084aa857f0afc11f8037003a0d06a0b93ce85ff47ac91742f983de262a169c52f06790b1684f8f0522c90afe11f847884e7009413982168577093c17f8214850f01ec2da872d0e5217ec30e80172065087e161822b043d0556037815484fb09f41438b9907022e82143c38706f22f9a13eca7b14d20dec53f427b84da20ba13ac67513765322135c5410e86059c0f5888310fa20ac43c8909071e065429585291992430407e8635180508d600e8c38843f09d4139897e83ef0ecc7d241dd88de3df20ebc06f00e633420e7c755058906ae7a58ef51e9e33fc73e41858c361fea07cc3d900fa1fda070c453095501ee07c8d0f0ec635040c28d4d0b5601ec80b828501c2318c2e387bd0f8e1ed43e183b503562524853828f1a8e321c6718027039e34ec678876502fe29420e7c07b09ea49820d5c18501f2343c3b180e10f7a0edc3da83b51a2606ac9aa826683570774911418581f2343c3b180e100f613e493040f981f235048418311252503e61db83b9030a)) (q (ReplayFast.packedGroup 6 0x117c43192db10b906260178415082631a402b8d908017001401780790ae615bc2b89455099e133400580090b1e16341f88899114a10fc0c484f911da237a0c4c02f000f32dc23588f8800b101c0028889000e0622002c56f0ae206ec26784cd000a16241f341bb916e225c0c4c051081610240b8c02f18ea336c02b8de6805f05c4471845502e20da44718855005e331c20f84070842333465d8d6718b900be01781bb0a2e0da401781bb03ea238c26084b71b2e215464481ff0f5215cc2b88a8f1816062461741bb91c600bc26084b70376365c0b88855191207fc3d485730ade29546068c37038206260c4818b0bd6107c6f141c190aa3224856888f11a615bc2a288d71a0106ee0b888e30376115c42a8deb083e37d20ddc17111c6215422b8deb080e150c6d84171991205c40e2945b1146225c45388d303760da442a81c1080e108415a8cbb138a317215acb050a962c4a0e2c1bb02e20da442a8c890ade370465f818b0a8a234c4478c93080e10846e28d9d138a2c4a0ddcdbd02e23224a2d88a711a606ea0e0c855191222842d683691be210dc66641bb86d232246f18437198d05c62ac802f8ade06ec0b88a970ae630d41b488e310aa32240178493038a062c65d88cd08162c1c666402f837615bc0b88a971912238c2b98c35097628cc04c8b3b005e0704236829b06ea0e620e2c8e30ade15cc0dd8c350926215422a8dab080e378a017c56f02e206ec54b8c890312062c47180790f461e7c0e282b50c6211b40178d7511ee1e244848771189d0ad62b7817103762a5c6448189031621541f280790d961e8c3cf81c502c200bc627910711ed00be2b7817103762a5c2b98c3511c6322442a802f03fe1ea43cf84bb097228cc62580990d12491459d86db170a35bc1478a12838b215464485ad083e22846de41bb8a9e06ea0e0c369191221540178cbf0db6333a0ddc1bb01e21a140b8836911c6215464485730ade15c425c8a91145a02645978657038a07048568e1f1112163c45a84cd198a062c6ee41c18376238c25c8b468377238c42a83e500f206ec14284bd22aa110425d84830b7a26043c891b50a6a075463886bb12ea12ac27084d5050a1e8c0e08571180a51ac5188c47056a0d1c5c044e18b7a1df432388350b4d12f60dd8171191215cc5488099003a28b20ddc01d11c621541f280790ae21324220848303762cdc4c091568377238c26481bb10aa0f9422084830cbe01e433c8d8724210e661b48c891ade39dc5828d7486eb0da46448189031e332a0ddc17110aa0f940ff87a90ae606ec5978b3f164a27ac8aa84411636120c3188c76838b0da40e28c888377238c0dd844109910716667818b1be506ee0b8885507ca01e436587a30f3e120c3ce86310cbe4e7c0dd81c518a6307c3d5876c838b07fc3d4918100f21b2c0ff87a90f461e7c611876d1266249a0ddc1ff0f52273454c8c77150d05c64718c8910aa00bc03c817f06ea12e40dd85bd08ae11b40e281710f220a144628d24838b01e40dd836911c611b40d9878906c218c41ba84b909761b2c0ff87a90f4615bc3cf8c4b1466313c63b876d1832249c1cc88fb1b5a2cea0ddc56711c60dd425d84b906d221541f280790f5215bc0dd81c50f3e49342418497092611042708443189628cc88a8aeb0a3a2b0c2db896d1c710dd61ba856f0ae630d41b488e308aa4d0a1bac56f0ae630d40b88c2d0aae44b21b4c54d097a0da4471885507ca01e40ff87a90ae213dc278879d255214d429b8e330f6e1eb40e481d3242630b454a8c49180a12ec25c931306ea28c46238631130231dc7828de88a9b12f41b480790ae615bc2b884f1188230d498985bd289a42bc91387270de21efc1fa854c897b01e42b9856f0ae212f437684f10b4a30aa376c07906d213dc278894f121912f625b88e286d3233c471807909e212f41b486ed0926489a376c8e3119e01e427884bd06d2027c2d2d02f223d145e45887af0ee50da62708d9711c615cc2b884b7185e302c88f85710ae615bc615923b17fe07fc3d487ad0fba1f8c9478c3318622a3c1b485a489c315bc2b88c2d0882310225ec8e309c212f428b84411859145e26088e289c3238c260807909e2233c47185730ade12e461a87570dda16dc27085d70a2d1bb62b988e3097201e427888cf0ade30d491d8c010eae40e45f48b0d0dda2b0ca0787b48ddb01e42b986ed0dde2ef461d91c5187912f62b9856f0ae2310425e8c2a919f115447148cd8812215664480791a3213e446688f900f215bc27984ed10d6516442a48cd80f213e4233845309da23342b78dc1197e51646dc48cda8b6229c45d8cb3160a51546ee47738f5a1ed22a6c5bd0efa191c3b98a7e83eb15340b881f503592316a2d903524ed148e27688548873346427c80798a4610e403c88c51956238c6a7846708a63294a288c9a918b148c23588e28b6751746be45238a46242c466802b119e007401d85231216233401588cf003a238c03c8d4f0ade23142d984210442116446a903d1b8e37cc447946d11a634142a2817f18f516ce48588cd0056353c2d98dbe918b01e46a78ccb118a333a485c52311c610e403c890b1a9d233629188e3087201e46a788cd121732546ca8d8d28a223b622c8d7c919b233400e8523121623b401d8cca91db01e42918df311c600c436d88ec9217) (ReplayFast.packedGroup 6 0x3ffa1cfc15f18710e66157828f29310e5e32b830a87233c446b08f0c86eb13e439c43698eea1dfc273434780c2194c7e1938b0a65069e21a81a68617018435143018eb242ca15ac1c907210a061a285d7131d09d63ee912281d3007409d9075215e056402c8b3501d10986130806122cd098613092690fc2147c3504261a4d209843f086a10ce226420efc6c30501050e2ef83f9025f2c64012405380a612aa030c98300c2382c342814308d63d7c729812f09de13d427c84531ea23d6c7b094491e76149c3b2828500fa0c020a1c12f01e2420c030919f0bfe17e4301825304ba00ec85b81df0c1e3be2097d083288d0196095814280c301840f7812b025e364a030ce0b130601844c287db00ca02be84181d102b5019627a84f90f1d018670585ff233e260c2fc860300ca420c030869d0d2e114c23384b9015e0fec4ed85a1156e512412e815b214249f45f2922d074a099c0bcc1cf1dda020453b406180ca17fc030867526e24c0a030c5f900ca05e41fd80611306420c7058d9f0a3613bca2341799306019484185ff137217e4301817904ea2f54314845f08b611046ad825d2692467c30180f12326183c77d4179868a24b4227844312c645b4a424065a10617fc4c189b90bf2180ca23825309de010c27c8125244e352c12e90a1221e0194235869d0d2e114c4d49449051e073c3038a0480cb05e40e5806482f3511c4c184ef04ba010c27a89b90c0605749c784dc80cb511c4c18603137213bc91384f504a60734032896302f2356c26e42b1a0be13fa0e9c0511ae502be0e981cb03b602bc06d427989d6120a08ec8210239083665c880724ed07fe4e692d7147107d624b80d8826307ec64540af89725212042c5b90bae4b3488e87e1132603144e08d450f8e12e43144051810a1e2c3c48fb5003a0142042c0850f12007402880af072a33f409840af8b8a47449718fea810b17141089109213e04c2028c6bd03ea0b3404280af03fe0b4400a85c3042e0a3c028902083ff1af40fa82cd010a02bc3868923207208340ff82d10036100c89c84c9187249b47a3408583fe1af40fa82d1003e1e2c8148084841b07fc2e187810eee1bac3f941ff8d7a07d42e187810eee00344ae80af059a1c344ae87c103fe1a84305864508a60a3c87e41ff87421a848cf860a810b170c96e89750c4a021424041f7831639f20fac395202d071e2258480810b44e4264405188861c22006c08500a247f4006408580a2003404287870f12474c93481b2838b434c8688dd912d9001600281f68383001481641bb800a40720d3c0051061068600281c6833300143ff4171800a24c2094c00511c1048e00288dc815f1e043bb84e6810b003402892cf0ad607bc028800d23a617145d48ae50376085c97187810eee50b4008924103e24f3a028c65f03de2fbc1cf856b0176503452b93b1218a0a7c241812302520ee4945400da82a15ac0068ba90a09003600e819f015e4af43cb800d175247442dd84c910b6454a006d2bd0f2e06840cc839700a202140068171175247441068ffb090a120c2c9921d092e1d343e484a7255d02be0b887db015e4da465140af9c164cd204bc12b0375021604281ef0ad605c41cf8209015e478c1dc40858ad600340b881c11b1e021415782b1044e076c0678251012d02160b8800d0ad6069c0e0879703de04ac0428b510375069e0f7856b02de47941cb8279034e06bc7f7896883834af42b5800d02e249a40ddc1ef035a49340ea896d21a9069e3a88d02828749340f78157035a07544b6400d828600343ed817104ba069c9b486a0834f00740cf84b92591050e0068ba902e2194c185400d975205c4006825d04b64f52006c00d0ad62ea40b8825d04b600740cf8143090613242498e3882870034495941502e22ea400e803d213223042c9933b04ba096c0a1400d803a069c846800d202e05c412e825b27aa15ac0d3801d211a003480b812b02e2093c9348b2b072e463c0098fa922ba1de43c186470022170412e93cf14b61a0a0d3c33b02e1050e5538e3880eb2aac0a186dd00ea2a941898aa282e304ac0b841a59fb2408a0c4c7990f8105c652b90170ad214120a1cb0315422aac18c86dd15fd01e609c841c80a306940d3402f8a320ff2005c5bb1ee9001e2eb814308990016002800724d200ba003c02f11c635240288459196621a46924005800a00bc425846b1b1100160c48d43000a00bc03c803d04ba4942002c005000e045c0ad4005800a002c0c48870801700140178007001600c422c81710313107c00541719b8a1b6c2388df4800b27140028d1e80af07e4920400b9a32001c017846b005e11d4435857308ee117c005886310ba4b6c80a9454800f00bc02b80070872015e028805702e2107c6664171800a294a02bc05108423172028cd37005d0016002805100ae10246f34057880e001602880051b22104c6c44051800a00bc0dd81711b120624451889700a2335c20a805718d105c601781bb08b207040b88899114a101c6f5945d1b7905c62f3840b00a2101c0b841bb800a06ea0e0c005005e11c40ddc8df080e212a0c4c02f08e211642d98d94800b0014005c079005e11ac2914005805e002c002846b1095001600580051b11002e002800b116e225c02881bb0312335a0ddc02f08d6002c45c88a5005e11d4435857308ee))) (q (q (ReplayFast.packedGroup 6 0x173441986ab05aa05e439d84f9202e39dc9df8285081505e62698039058e114c0299163247a2124233846b1e1e06c425b84b909ae1fb40ba8dd322aa1edc8d1817885ab1d7ca3d900e82f3134c01c82c708a6014c8b1923d09d6119c2358f0f036212dc25c84d702ea455487a87fb09da05e2163c4d3090e13ac3df87b10932125433a8e3b07d211ac4ba8467096e1aac26d82c7210621248b1873d05aa144426b8fcd1cd23eb47db8eb50b52172c30b90410406472a16ac6ab1c7613ac7e78e6b1f723f2c7d78eb70c2e410410185d10ffa20cc2d78fd109f20b549ac8c5514e5135e9fe85ed0645134e26985190a460fa401c845f08ea25d46db853109fe137c26b89ab263114c622f8db70f7e13bc36490af020e438c526452389a6117c41d91630355146627684d308be00e42798db721ea524c275908322c61a8ca058f0f202e02ec9fe81ab189a20ea269d1630b8e00e4275851909e612042228849088625fc22084f9080e4d64a4990830d46502c91e8f0f27fa134c710451989d6420c351949322c6420c74a873b09d6502c628451182564d62244c1ab05f620ec98c936312e9083673b8fc11cce3ecc2448fbd005a0832275d08308d23c3403884251e210f7e234807084871ba4288422386760eaa07bc33b1639002607b883705e2090c6bf800904450d1e2db813e80a701640294297806e01040ad42078992111425540e1935603820fbc13b01d214720ddc15b07be00cc40e41ab81aa3e02085d10924a6056a038c10b213e008e0118e0f03763d2c2158f468047042c01c81ab1e9e13cc0dd8f4b0b8601c473e825125ce008c0fb41bb80e2420c0ad81d1021506ae3658f47021601140d58e0f037639742158f4a837701c4365810b02b606ae038908322c61cec0d5410b840e420c20c4071868e171c8e882850b0a08fc29885231d4e01c47a685191e9e042c70780411e8e34a427784f51e8a3d2435684eb19b2240c483883711d61054795842b1e9647e42eb8ef5027e246c31d858b0c221854309920f052e0bd43e581ba8a6314647a78f470e321c5477a91f91e95148e1a385c70a323d3c0388f4d1e8e4a0c77a871918d61cec8e880a305c63c244cf82991d86394427784f50a450d1e08582079c1e4f647a3410b9e8e420c7a5810b09f2054477a90831e9601c47a68f471e9e1c5410382e31e120d1c4cf92c71d86394454084ef08b6148e7a2894d1e91081e7a390831e963d3c38a8311040d01c62919083257e3c2428c8f4f0a4647e477a82e31c1617047a38e0f0592105423984ef1e563d24722845d1e8a175c79c85270c0a01c46d08bd08a473d1c28c8f4f1e961c5495f8f090a463bd439d8de08a4717047a392e70856383a28cc51909f2106228cc4f929960b22094c8b30251145e2e29376868f3c6c20f8f4685c34f44166c5bb0557175c09f41f784b63bd412f8f4b04a23a9c76f82f105ae07dc1559471173907de77a8edf05ae028c38d8f4680473d2477a85c5004635cc006834700a23c24170818d24ae028a085c41f1e35008e7a481170d7a42ec28b82e11e124b740dc828f1ca207dc7a68ec3005a213419f82d1059a042c0114517a1760a147a481170dd651c428b92dd03720a3c72881f71e9a3b0c01688d724c63c6c40684ed206e4a547a245179e92045c0da940d1e1206341338a791b1628bc74b8f4c89d71da43b28f091e9a0a6c8c744e188ba454a26ec1b709511356045896285b704e497c42d585aa0b6c7c182d71eed0b6e16d82e1270a3dc216ace751cee0b549c28e8e899f16d409f44cd87c62a1a25ecef91f163e5c2128f8c8977032488c449b85c60b84743444fa69a479c6d1444d83f64902225c5470a2d07de0fb8e50887f166c2ca813e887314c43ad87f6886f2ec48c6843714e607a45074437969a130c5e94435a49a433a1f8c7b3027d0c0e1d9866b037500be24d802e85d719d4a0c4185840a061211dc5cd1ab904fe30580610c0900fe22f803f08d616e465a823b107626ec88e813f135503be2dc80ef2236181211dccb50945077e0308d39024319dc3f0812100c217dc2fe82eb1a8a077c38287c10a16160c3159127125e268411d42eb9b0e04840309027024219dc2bd872b0a1625ec705826100c21f8417594a30c5625e484f90a3117d0bae09086770c7e420c91141df824217f42fb80610cee4db44a880c51f5609c40ef855b0bba293c15941218fc243fc181867707e2048429782eb01920ea423481e086071f8487f92690cee0fc421a8ba30c9e412c7d5865b0d6e26441818fbb0aa6456a21ac7e10c8643fa20ecc430c71101e0d28ef521063bf42128ef8841b03f410641a5834a3c04233846b08a639247798e7509da3bec016818b1dee03f4a3d820c834b1b2ca3d845308d611a47808e75034a398c7c8802d08ce101c7cd818b24ee203447990831f3a3e6493a8f7302261b1c84f8591059e094499841a588ce3c042d7846b1cea392477d8ef3005a062c0d2440b805a49da203c4071ded06963b281a4880f101c77f4409805a062c10644079cea51ec77d85af0d5a1d942038e5f204622f436c44078eca16bc07e802d0316294440f9017080e32e47bf828f1da5101e40392771de5100e2c9859b1601077e3f085fd0bee186c9b685090c56077a1fcd0951ee90fc63208996868718242eb87b30686) (ReplayFast.packedGroup 6 0x3d9a175c4ad0e6e0bac56e42bb8e76152a12ac297231d088e2eb84ce838b159432391e08387373c96d419d857600444be419b803a27b40ce8b39167e067c89c8941168a07a40e28b430f9a066c59388011646220c40b82550446070c09980e7162a019c0348127065e2aa212ad495167d088e00e89ed167e44e45a281c516861f340cf819b10022c9c591887f1186067459c8559288212dc4f38b30838b1d2459f419da02e00744f68b3f033e25040f4913908962d1459e81670a82066c59388010fa20b1c1e986cb022e47d20cdd309167d05b62238e2682d7126c5ee4169864a17bc2d183c70f4a36ba0abc01d0a7e204c89c94411b2e067c891854b0fce1484098853f22461f9c3d7819f03f6365c409801d02ae15044e18a41149229140fb84b706220ce4521415783f600744f08ad706de2bdc57484b703ee24ec57141318262055c0b48acf15da27641c084b716422b6a0b4c44b159a275c57384c5164236ec56c4157948a112c523413195de112c5744127a142443c0984123a3624cb48b040e38d5a16bc688904f0cda239c09188b50df6134203cc19f1762067c0b48ad102ae096c0cf816915a2055c03781270066038c610812b03de311460a85211df23e0403c8db282af04ac8b6819f03de05a4568812b13de2f8409380bb015202dc99d8b2512b6066c0ab8bfb17620dac8014169847e088c84d812681c7049c04a801d033e288c0b58c1f096a05a456880690be2038c40b88ff0176307c59292d10b0905a60b48127025607bc19d81c5033a09540b642238176049a0b6c01d033e288c0b58c1f096a01c20b5c261024d05a60938fe7001a05aa093c00d033e1e3460c913f062214441b0801d144604ac0f78c230e86049c5f08333065e30848028ad1274601a42f9816907262fec0cf833318420cbc56885f3003a288c0348bb1062204ac0f7824d107a210c437891720ce452c38e82b70de630547c48849248105a65688bb118460d841d1816f049a06b441f853f26d5049e0cf8511227e2ec4611878d1832049c1b081690b3e2fea0b4c311025607bc0cf91c523ba481c6108c1510ea04ec920944d265e21e42658223268a05a2093c567033e16140cf81ef025606b40b78bfb0b12308489f8bb10ebe47146cc8be1065e05b40f7812b035a05bc093850f03aa4d0c00e9073021a273c2e18fc482db067c89f81ef025606b40b78bfb0b1230842888bb1238a2f84197875f1b324d0c0b692010e4e3de42769097239916260cf913f06761cc415f8ad08b0b003461145838e6205e22b9d09f072e405a20dc2bf06e320542a542dd85ce39ca10ec2dd249d055e3978a7a816b04ac0f78157136e02d48d241a38a5e148a0a2d1ed0a45036e53b8c2906260c845fc40d99c423be204ec7652075020e877803d01e203640a2841b01b640940418471013a503c43283a906ba0dc40f040db81b243bc9348865281e4b3c00680f1083611640a2803b0d0a11bc2b9931d043a036c6ec80810566091451d83651e263c0c6fe862f0c6d036e2b9931d01e2051420d90ef007a12e410b85931182068c06d8e388ae700f40cb441ba1de375a1fccf1108363c0a1bbcf231cf23c9c75182ed1db50516877878481b343bc3c292cf0f72036433b9357028a28ec00691db21de03c401d826106ca39dc7888f1519fe3bb498e8fa6828b43bc078867525a619cc0a240d9a4d20ddc877809d281e02a40d1867726ae19d401e80f1007614bc99d819b01b20c9c88b8217259627bc8c84377813a14bc1d4409da1de503c35187db1f86027496e846f1b1d0db61bc8377128107d62dd942d07f106c61b681b080130b6400440eb81d607d22b8c7d31c6d14263d6850882ab04dc0aa449b8936247a2b7c6eb1c5d0c9e078832688070cbc201456b8a7e4e3a2b4c2051f09156e3608b288aaf0a2c5284553865e2c3a2a7c4b50e4915362c98e9888fb12b471a444185360f2a1f4c1ff096a4ff20bac4ad1872110480881750b260fa423d847d0cba15343dc915f0a6a4b4c5e7454d888252044f281d5225905d622081750cf225d4952916907d61d4c23d847d0172506a2a5caf326122bcc89c854a891f123c346454b8a9a2bcc0cf854a8a9b26e4579454b95f2292c579801d15ea2b541c089df096a2c845708547896e01c22a1c33d03f64c2a29bc4271c2d14c61d1800d07410c5e1c6923c832f02ec054881d03de065c74d8ab4813b11c450b408f811e2f8c5d983171849023e04e808e83d707ac0f689c88a47132461c80708a33189c315857a89d714bc44d44e78cbe044226fcb1d166a1802253c1d5094e3e02269c443095512663ec865909cd12565f68650816302c41d4440b81920ea401140e181c21322193c6770cea4ce2187c41f1ddd0b568808346858f1f4434f8326847316742cb8239061d06c60b2920482f351948474023a2c6007484181b10e7613cc4098179210606c401184eb099248fc959402382f2420c0d8873b09e613aca388023003a30e454692b28047420c0d8873b0b86008c8a441b1836213ac163801d14d200ec14f9016858f01bc71641b1836205e493e908317ea13b474a905f1d1506c6841839082f305e48418f1082f3134c23581b102f2392a0d8c4eb1e2505e626984531e0e16a426991631092121c2338f0f0bce0f6430b904111561ff44088ea10406)) (q (ReplayFast.packedGroup 6 0x131c2b6807082af171c276914909e6405c1cf92e709f20ad44df84090cbe12040f886e7072e01bc21f829f0f02055a0f8c94308862a2a0abc01d0b8e4b9c0f881570a4510262e38d730de21ae4204439f8b8e452421f84ed09e613e480b92e7210601148ec90bd289e0a6ca5092c70d4600740fc8beb1b0e258417d8445073e3d1c2b58f48887f13cc0af94710afa15fc2b0916b0f5a07249c2840987360c541ad43f195264a8a176ce811d563d9c1768ee4873b0e941338f9487370e94250434d8176159c04b43478022006400d806f221e3f4a19bc14d006a0544045849712910cae3ec839c854f1cec20d417582ea0fa211ccbe51f0220e20bcc25f02b5036630685b728ca10fc010817923b2154c89c80d8846f068442b82a683eb1d3c2aa41d18bf61ca439680210dc212320b6c6f900ad043637882670d720d6a03dc7e72245015e38f8ca7191d0086398825d23f2494c02b8543021a05b403d909d0f16008203dc10d0b6e09743988057067a04e4928801502da01ec8fc925322da0044a1685a10472043c33b8d7082db07442db91f90e624294086825d00ae0cf40b6870f050105b639885b7021a07448fc90a504ba494c8559251002a2cb43de816d2275043612e8bc080af47e412e925322da074439880570a5e0cac0fc87d526a60cdc8818ba7220a04320c4c0fd0811028639c8705046d005e32981890fb61a9433886730142005c1a340a183121f6c0504189831211840c4843f0fb60184087908303ea42242dd839b002a439c1f8834d1f8911860308d3883131a6434b87db00c21e640c4812112f6420c2ba878f046e119c02f43cb976a148a1cec9930e72031424c90e0858b11a43cb420d988a352a0ecc39d0be9019671880648347188c13f933f290901961e58465202e197c718849b08ca13e4162833b215611dc239806509da0a1414385bd0346118422e8d730de21ae40ec835b04ce11f410641d983b24e1a250c2670045126e0d1801d2556405c232c2c504b60b1412e93d508c30b1412d82c504ba11a42b1422d8b3a08b42a6443997c21bf460a42ab8b720aaa0aac12b03de05544d680731315101609590728113022404884aa83cb07bc3e181e50cf50f2e1e5865722c90796a4281e508c2119492643cb879607bc202852f001a195c0418567035a42c49ac43cb8ca60f2c34d806108710f2e03083cb0d2a10e62b993d487971a9c030852f079610e432b80c8887311a47d344058cae4af21e5c65707510e669f7931086ab519411192ac80a7014c0d1c1a327263c120d1c053066a4592066c2bf0a95014e18281a300a612e433a852880a707e41e58439073210140d183550b824d6c330862100a603348f78fb100e6126c0db894924f64c7c3e1449ba3a23e0221cc40503463ec421c9311003a14bc0fc8b1d166a41bc3d787b103ee10cc25384dc887310140d18fb10cae1a440fc906f0f5e1ec40fb843309ba07548878f81025a1f12219d27b21422242119d317097e2f541199038836f25d40db91e8880b0d54297941a878f007429141a3803a3ec40d1439986aa0e162e090b486ab0a6c91e42af803a44da143c061050e05e439685fb0e52187415785b71a8906ee09581ef21ba06ea143c061070a197c14342af80c21cc41c28582837f4bf442982af055a13243d8908a834f1e2c924938282af06ac8f4413188be11ac25140ff8952116425540e9837e20ba071caf12272038c29f944101d24c2456940e9803a27740718af70a7e0ef40cf8a490a8204c440981570a96489455e40e381d2156400e89dd292612b425b8adf0186067c524930915a6448c89c87cb01c626bc0cd40e98ab2510400e930915a6277455880c10ab212b44098d0d0a963d6c7b1871b0856157a071c28526122b4c57b83810fa20eb400e89dd03d2255c1cc8aed02ce1d0c07484a1264e065441188c722c24d3421989e915be030c07180ff034d03a62ac8095288212dc56f835515ce12dc2ac81fb2246491c3d787b128763c7c0748b19132a1fe483483eb09050d562838354873315642258dbb15ce2b7c1aac0d307de204c2a585211fbd0c9e0d088748507130403841bf85960c9c53d410f821e10fc03085bb004250ac8498fc4821f018498d942d1cba00848b38c9d002a1f9c3d982d1078e346a010ce5d002601848b384390b76427c8fc9083285a00842fb8e0b053e146414189790a1242ac414938c804301848b384391d2216ec84f91f921060e64a16843f263632742eb8355037e3f141e3810f0042463420241bf88720d542dd8061263625740df942c86ab32742ea843f1cba004c03091671d2216eca1686990d3a0a7c1f8828306aa14bc7c44439873250b403086770242126c34c869d087e39742dd8c9d22ce0054a1583f10baa0a7ca4c84391f89126e24d812104ad126ea1683c70e7e46dc09080612636018472e93471ba10f1e32b942c873350b486d806126361f6c32a8e5d0b7632748b38013002a25741f8942b0baa0a7c3a891c10fee0e64864436f8e56142a1b5c3c704b648f41b7828f05320f1c12d91d907a242f4841803703f2361c8bb806f0f5a126c262802526ce0dac268c45b09ea0bec0ac44c5803e43e224dd083088f3dac793841f1ec10f1e8418037213e01dc02c921885ff1ebc17f436fa0fe3dac7b0841f202e3c9a1b5cf6b09ae) (ReplayFast.packedGroup 6 0x7940aa81d11092078c0ce82850122084c38b80cd233e48fc44a820f025632f41d081d70d69084e0f281d101225222107d48919fe46220ffc1e503c602444d341d99092078c0488d8282ab00dca3d81e3050a055409591d303fe07820aac1d1050a07640aa820e83b307640f281ffa512078c14289b90122084c1c441e5850a4b920ecc28525ca51ec0e8884903c60674048868502060afc7818f111d42393478a85cd07ce1c5c0ec41d1850a020a0cec285010606720d1c5650bd1067604890ed03c6068c142819d133e4fea0d1c28520fe068a0e0d4b72565068e1428037208a04da0d0c30f1df9067604880831d3d066603981fb00de25220c9c03d1cb9060e01081df00c2494c2ed4175806e505a0b8c24f0339058e4298522826f0244351413381220c2a080c74302ce035606081710382216417985ce8123382c06a84ad0202024427094c8820303542569173020203547058065095a02448a981570579040606a80f11c160afc56e40dd825610d206ac657235e0f7c04882b900e102b603082628123195c032839900ca024493e80d5097202b206acbd501a902b6032809124fa382c32b8225034602b411690392086415c36385c10b4e1884a4281d5237e0b42048c0ad0cae03542f18bd5287649fc78b80d70c4612e4a4290c3012212e47058ced129642bc032864f0dbe232c271835b01be428206ace0b00ca195c6ed40ad815a0354a5a852900b201942e0829b23a2026c3838f81056a07941d440d580ca170414d90b4815b0354a5f80ac81ab035403286572621035603282971edd02b60328e0b04c60a6c8d7409b8f721eb4353406b80d60fac2df8216810b286425a8bf080d7525422e84ad0b7e019461c864b02ae01ac9a08a6b10762f543d8867d1a8a0d5413182bf0e6d01ae2568c3926821292023c3c51106205c023843b03fe28e41638a32808f29845c28123171d001602a81ef03f207240f3840910260f9400e81170086053c0a684f90e76264c06285e709de0494195944d0a72000c25684c908d2114c07083ed17aa0214a11804700d6463404d8005113a227c41288850326059c60c91b1189d001624380051446283c51c8a19146a10bc18980271f3646147c74005813202b460f8be1182a308c60c8b25087210bc1d881330f9e059c3a183b901ba06840028b70815b02b46298c4b188e10b421780dd079902b63eb84c307a6059c4298b848137273454e8a8715321934261894107722982035c3e503fe4ff403580dd092a4ffc9e383dd10f619ac9ff83ad12d6026c4298a608137060c04c8199168204cc1dc8b8080d74ff4217889f110a12547128e2b1c52388c49287650a4e3072023c40900aa053c27c873b008613bc0018469003a204c23584530992121ca268993024a03845ea84ad018a072429c832b03de07e43898e55008e39847328e631cbe1ab496d87f119b1011ea1185e7003a214c5f68436800701540a784f908121cec2dc84ef289a0074021832b024a264c0a6811703de07e40e6881300e2357c8c681751e1620ec80383ed08be2f540428047284608fc8e88285203e385400184271cdd000e0f3801d004e01ac402880b0136000c0b18193104e230c21390b880ab348405684091026007409b84c908a6015427c873b0b7213bc06a944d0562040202ac1370812204c00e845308d61324056815902b63e0421e80550a2a00e4286846512920bec37581d1076a42cc3f2840b07364e0c6fb4137826e010c01c815a826f10244098449003e04dc3df87b10ba60dd484189b2826f04dc220401f803e006c87c44498e7613e40ab815a815b3484056810700861024409801d09f213bc39d8993289a04dc07082b18bae10ca09bc043003a01c48418c3902ba04dc80340ad881211240568461056111960ad90830e75118605692488893112419d8f80889300740ea916d00721f12204cd2109ea1022220d08302b510fe23380708813056c84184f30e750fa61478946873f048498d810f193a16ec147891c870f427c02f437d8b3a176489e436da7120e1a1b2c36d06f90326064816f06c90e5e0328e6c861b4f0434542eb98fe024a15ec26328761d72106c5ed0be2152a0f8c5b9027d071e0ab8da483770bc438c82d9057a30fa0afc33b0555055e00e85c725ce057c77c908302ae1cec80b80452926212415f807105d60e5c61c81bb0f7e1ec495891771c4106ee0d5806f292612a48038551024a04d45f58e2082bf01c484185c725ce055c39d949302be21248f985511c42109477e415fa02e420c8bc81bb202e171c973804503f211040af83ab00b2513c8bb8961258e1ec400f84d1200e12041fe808b1889057e2e392e7202e07e422091d9217a00740af908302ae1cec0dd8045109248f418b92c72292134483789610902071c3d7801f088a022c224934923d630e410682cb1ab63a347c941bba02e0a3c2e392e7037648f40ab90830e76008c1499321102a122a0abc5c7229210fc27684f309f2405c9739083008a007403782b5137e055c85984e71b4e405c2e39149072e420c03883e91ec610947ad41578b8e452480b92e709f20ad44df839f19f213b427980450812197c0ab80ab258e0a4406f895923c23604186806c82af171c27c92e7073e0ad48a49017137e102432f8397003a10fc27981f1053e1ddc0ab41f1851e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc072840702ae171c229813d1c41039603b81fb003a148c01d82b5011607bc42480e501d60a3c0e580bd2106456409a85c524a6074c06f8307022a266c9d287770f02136438893ce826b205415380a301be48541838e21245503ae972901729360ea2072d08301d6405c07291f7083103ae3dc87b10f7e01dc0fd81cb011602f401d8f81006e212400e828f055a03ac28e805902ea47dc41a83ff093e082c24440eba106438c9e788490f7e225401d8e21080d01de05e908300763e0415a803702b21f0c03b90e301ca0a3c17d93cf08a6055a072d083202e4f3a03bc037003a00ec0ac82b51f02022c03b819f01ca0a3c89c83a881cb00ec0ac80bd006e0bec42482b51f02420c3e180e528de114c9e740778f8604d44ac80bd00ee148c10b828f22b1022e05e803b1f020ad401b801d0a5e0f440fc81590f8641bc09a89590f6201dc10b834f006e007401d8f81210614bc1e881f9056a1f0c0ac895920de1ec4424808b01cb071c20c408ba8de081a03bc5930866081c0a2403b80ee00ec88481a0807700ec27c81ba807701dc95f801d0076068404584f70909022e03b803703425284037814110920074072808b08aa06fa072d2bf00760392045c151029a022c07589488283420c0a8814124a613e40aa4141834201de841816102a248f40958147028213c427c910900de01dc13381d708324f3c01787ba82c3420c00e803b0282474c88484f9279e19240b04141857e05440a08815057506860a8801d00764afc84182bf102a1cec2a581bb0342058603784d502c106860d081512106205415f873b0a9606ec037812b006e0e9466887bb00de420c95f801d0076051c20c93cf005e135413c41a182a2420c40a8849057e1cec2a581bb00de028c00e803b0a5e0f448bb836b0a4610643d78337112a258c53482eb0696070c16c81a083873b6c773841f1dc506ee0a092bf04be054439d881500de08fc095801d007600dc4248157133e13bc23384530b8e405c87a813d038614bc8ec83d1062e0dac19192031d563bec7ad8f5303763b920e1c06f003a258c0928151007600dc4248141133e055c22992bf0b8e04f42778467202e097c39d814d0256051c0ec820f074a44e429984c9090e388476b8ef31dfe3bdc0e18efa841f33449d0835f210200bc8ef41d98e764afc11c834b240616748ac8395133a236c68480db03a2076420985c904063cd47968f371e520ba4798414184be054439d881500de04ac91e80770916050427a82c502ad05060a8806f00ee097c39d8815028206860d08ef88283028c171844680ef008c7818f0d006e01dc12f8140832f01c400e817504b648f412f8157032e04ac1074197803a05d412f807104b6016401b923d02ae0fe48c6819705f1083e8c683f883fb4e94276805925ca487c84185c521661ba496a84e909b2037c0fe808714d507fe2768059003a4b940ba80370b8a317c00484e909b21924626802503fa0fcc535874b010d07f600e84c908f6244424241f5a002136491092d5003a00dc9348cdd004a0ad47c0809314561c2c291406b803a01aa0f9c565012207cc82d8017281d07ce0f9809125ba31348b38fc283e701840488fc30122363c96e8c4c83cb02440308fc30ce648fca0780cc83c7024491f41dd8122157426e41d99d5e3ac43b28eaa83a33da47b587651ec502f605e8299202e3bbc82c8efd083e3be205ec2992132165c84d9017003a00f4460803b25ba074412881d9001a02f497f8c7b03ea077435a82cf26624eaa0eec30503b30a640e8909b04a242642cb859520b2007401e92dd03b2375429681f3065a200c98680bc83b3074414c909920b2007401d808325ba07641d4836b102a358c1bd41d98532405c52c41d18532405c82c801d00764b74282846f27a902a6054801d007a00ec99e41c1a52e4a9a0d2c68724b901f6243807d102249dc142825480fb01f444988ab05824bb20d1c07d01fa222c948419d83fa2362035c09100d505ae00e8cd282ab4f3c004c061001249f4089c4b9026d002609984b920aa002497b859d0b3644c4a5a807300de467c030803901223f0ca0792e302263bb41338cd125e609cc1ad810702d5002625c92f70b3a166c898905500c20704a5a807300de467c004803901222c5c1db940f01b64404089815514d205ae030943b296a0edc97b9131038205ac7c0902a82d744040308091281e177c09d807300de467c01c905d0a36417c1ad816b26b9055604881dd0101044e1d2828f19a20d7c63782cf02262552078cb4d06262d5a01cc03900eb02ec0414039807201bc0398987265500e62b38009007201d405d89bc80eb43a403a40398ace0244078819d02aa19d4a0c8033007212120aac07101e22cd400489b91af2055484189cf038d06760788b350256069425c893702ab024405d912109063dec22840cd8122068a004c091050a078c00480372176269a004c1d9033a0334039800902aa074442481e3050a26e404890bb126a3ab440a81031dce0bc45f940cd9092078c0ce89b9012248fc297889526c100260f181e503fe106c0ff819d00e601bc06681e502aa074442481e3050a26e40818a69102a3e0415a902b04fe0022081d133042d0026048940f026e002423382ed2656374c82d83228013040c726837707ce107c4448f611dc6002475440cd83fe) (ReplayFast.packedGroup 6 0x6ac04b8065036e0a6c39d8052836f019412a41ab83561e1c13a801c835716f40d580910de251940db8469003a12dc404910107f64f3a0dbd493003906ae74e801c812f00740328009024e019412a865f001201942e0809119ba025c14d81ab0b3a06dc16590a10c3d06de004810702b506ae004806517ca056a04bc09123de38f200ec009003a01941c2406b80d60f7a029c1cf24a900760048091003a01940ad80050ac601940ad8091003a0014164809108ae11b4032801d03760a1c0ad812b000a428432f865d0c96361c14084fb0b220a6c14983570511007604b8091003a183415f854b01220afc071805300ca17b4a4b8efc803b1974032801d041e088c0489465078e024403281ab036d007604b80910cbe014c3f681d5046200740e39351270201bc3ae41c78122197c02987ed012e075403281ab038d0756325943b17aa018c2f18a8b01a21afc4cc40d18d024e0204bc213012e075432e80d083ab085c20c40d180ca192c234934904664f3a04bc213012201941078bd90412100c32e822b013e11b422b847108d2192c32f8053072e025c87280d1274207541ce422b8cba0194109820f0456100c5ec821700ca454c20081d52085084e04884cf080618320eac2131f8d06ee2da809100ca31cc2bb83c7036e07547c081bb221d08c604883c6845b0b6c1be421780d601c2109c64b1195083e0048262803b1a0406b801c840f1c0c3cd41d983b23a0a0ffc4b1050507f635c8ef083eb002411841e7853e079c8e041eb802e265a082c12b1b920094082938683cf004c72e41dd8cd212bc4f841d9a4ce01c20ebc1ed0179007600e81dc83a7007450441cb803a349a0b1c01d02c5071e00e84dc838b00741e541b7803a06da0e1c01d03d506fe00e8a1a8377007426f4085803a0212070c01d01c106e600e84cc834f007486541a1803a15b20ccc01d1d11065e00e8d5e82eb007456e4173803a0f8a0b0c01d13e9055e00e8a1482ab00745034153803a282a0a6c01d141d052e00e89d0828f00744ea4145803a278a0a0c01d13f504d600e89c6822b00744f9410d803a280a085c01d13ed040e00e89fc820300744fc40f7803a2872079c01d146d03c600e8a2481d7007450840e5803a280206fc01d1391033600e89ca817b00744e64093803a27fa045c01d143d021e00e8a2280fb00745134077803a28a202ac01d1419011e00e8a20807711ac0ab4037851e040a004c0090076007484180471f02015403b86e90e7617146f780870a46024ca578037032e12a201bc01d0076011c7c0805500de420c03b86e90e76171404592e51bde00240438523017a024ca578037233a212415990b3284648f406684ab24f6167407280df08d20a4c2368e4d25e6131c1338f071e0601f472540df80760024023923d109201dca11908321663e0437482b30e764b9401b919d00aa37bc00e80870a46171404994af00de022c05e80cd095649ec2ce80df01cb420c122846b25e6099c0f040df803a00ec0238f8100aa01bc045908300ee1ba439d92e51bde0024043852310920acc2e28093295e02f40668037233a48f406f84f3231a078206fc077008e420c01d8f810dd2015439d92e51bde007400480870a46171404994af006e467491e8483231a008a066d0b308b2115c2228493053e037c1218172817b166c20084d28127196ca5b84d2810f420c374873b25ca17148598f81006e07ec0cc86a92972056432d808704ee49a4079408ba106011c03b873b00aa01bc004803b0276317c800944d0ede07d40fe40778076011c01b800900ee4b948ce85c500aa01bc91e82b52106022c6cc9101270a0d14200810d0721022e01d804700ee0ad4841808b012607ec62f82750fba1dd44af93ce8127022c01d8047006e002403b92e5233a171491e82b5210621249e78551012607fc85781c51515024e8418419279e47dc0f0927b0bbe0da47da90cd1bc9022e01d8047001201dc91e8849080e055c23484f32272478444a8e2080ef0024023803b2106471a02ac04721060afc90f80e4808f002401d8037003a096ca4e92e722c6054c0458175163a165c3e2804705fe0f3a023c07706790026004908301161cec37280370012420c045873b0372528490f806f017a42cc01d8f81056a361c4249423003a011c0e5895900aa067c0d3881280ab1ba436281cb00aa04ec049915907f9011e00480372106022c39d81b90dd2487c85d86c5050a5284424803b1f020acc03790b3056a361ca11801d02b225b40f381fb008e101c0ab8453081213b426489190a7a121c1d2833f092a4bba023c03721061cec0dc86e9243e42ec362828529421b2c05e90b306c2212400e8093260252bc39e83a5062a1f2c19f8ff7256e3ed41fe853f090e1064256920d108e4184066801d008e308c5118b7108722a1c5f08c19076619ac0804047803a019c02380f1122a130c20f8ebe819b314c60f82c71895024e37486c50e761714859824322a6169ca5384c8811700ec01b801d04b65274973916302a6052c07b81750b2e1f14997922e80130074004825b2106458c1a04077a40248ba004c03b1f020ad44249083017a0afc0458077012200e4a078137247e039400481552372171c80b8453019a0a3c04983a521fa462c06f40e582160dc203bc03b011601dc0f781fb109203ac14d828f017a)) (q (ReplayFast.packedGroup 6 0x8542c981370972427c0aa40139aa604dc25c8001213e002c928801306a615940ea40398a5e1f8401c803f035d007e00f80dc807f19c433987bf00721f845fb4039807200040058091007e19c434b909f2112004c23f403f80ea0184841803f00bd0186041908306de15ec4bd812100c2002c04881e68107420c000942d262101d6000909e80c31c841d2403f8fc200040ef8183014100e63f081ba80170024005402388c63b02005c00b032604dc2358562801709840058023007a02ac00580230072024477f8e050a5e07cc3428959137206ac01f8eef08ea117c0ae846b1df607240e68071026e026c0b79485037e072c0d385e7055614ec8f587651ab61c8a01fc2850b6200ac95c83e719aa3bcc4468ebb08c623ac14a8efb1a663bb201cd1bd014e3fa2011c52f03e602a425d400b8106008c235805f097250ec71c8001004611ac00540238a5e00040388137004600fc4dc8175037e0c940d3402380be05bc05c80ab27a22f5458c80b28003000469b8009026600042358001026611bc0008075000209840f9806102d6020c14c82911f4e467c0f5401f804600e2000c0090002024470c8d2b0225000605680090002044c2e6824f1bfe10ac7544001842e002405681a90426000400f83ed0186009c0308265022616a40b5813301221a142e39017053e12e423381e5209a047c473817f20363f5419f83a50fd20f243e381d709b605f2061c6190516044c2d48133095a018411f868518c238341ec904f0ad2239c47486ab049e171c80d82210fea075c6ff90a904d234742fa87cb05461d1c8d086f50251007e132828b022616a403081e302d61a1406183d7003d030e132828b022616a403081e302d61a1479483d9003f15a4355824f0b8e46e400f4001801201843ae8217022616a410981a9015a002409984ad047e1a141f6821b1c1a380412790171bfe0a141478467209e381c70a88e70ed626240c78837201e030c7ed81ff0001086e10b81130b52084c0d481330d0a10ac0138ec71e76405c142828f08ce2a6c7ed42178012044c6fc842b1ca5084e0998453035102b600480ad02660184a5f875c82e304442158ef881bb008c0b8933b01b901e603c8a86842301e452f41ff8cde4684a0282a482e3008c8de411380c2044c0b88061041e50ec00480610eb905c603081a90f0a018472b817100c2096c70b417183fe06a4030813708a605c427c84ed1e7e3d8c74180bf1ea905c603081710422019c3ae421180c207fc7b181a900c204dc2298f3f00c206a409b84c1202e0794342845309720a140f1816b004e07fc1088535063a3f6c0bf8f5d134642bc6ad421189de0c7401391451fb507fe0d4806108ce04da0f5c26706b24e1428241a980c20686004856282e301840488f6882ab4f3c97b856282770e9c0d5411180123812073c3491a2a3fec8998211065214c205fd47b031101ee409807b0c1a3f9204bc0970ab22ec204bcbb1012e44e45db4097809e29b405f8541175e112c04b40bf8222025e0738097017e2ecc2898bac8223025c05f8bb302aa013c536844b175e059c923912302760fb43d7851b1b46132c46488ae81cf204c0514097817e025c5d58547176102fe5d88155248607fc5d540b18cee09b48c38009125e0a7c64c827b02e20e7c0b583e8813306a40068085150e1f6408880650dd625143ec808504260034088833b0666019418886eb18322b445f080690132179c2f8851f207e307a04ccbb10356076c1b086eb0fb202fc0588b250a7e02648358845049902fe1b0839517f6481c43988751082205c12589390432086c607885316e1021600681ab02220cec19980650622076c1b086eb0fb21c4c1df887b10de15bc0f5856521c21e3c6c787350e821d442f380bf18b212d40d080850362301a05fc1ab06c20efc43d886f10fe210410b8231017e2c8426180e703622b145f4822b16ad039e5648b630456300205fc361077e220c40b887f1082038c034824b0876039c10c80bf05662e2a118cbd306c20efc43f88411642130c55d8bbd169a08ae0348f330495085e0d58361077e21ec437821684471e941ee421794e629f454b9207150507ae088806503d5044602981108427069c25a9143183d082670d82e71bf5076e3758053264101b6004815a803f024487e4015802a007a028c05100d900be0ed802e83af02444c641d581221e520e3c09121fd06ee0489030835f024435041ad80ca33ea0b7c0911b3d05ae048940e825f0e041354107820e3e7a08fc28b083903a616f811e80bb03a424e402f80ba00ba064c18d1a0d02de12e8023033e0f1c006812b0c1a3f9c3999083272e16ec8b68342809f002439040339e8639ec16f8edc8047159c095819f006606cc0f9804f0666043c011404f825600cc0d982610a5e0cf4019812b036607cc0cf8061004750340114033806602ec0048404806700cc2978530806704ac0f7816f035e06b41c98082804714bc011836101921dea011c023026e04ac29783a303de05bc0d680b708d612e400e933b0fde48fc9e7804f025e19ea011c12b0366376486881bb006625b4011816a837704ac0d98f111c0e108c2149008837300140f841b787660bd417b8236835705cc0eb81b8812f055425a8bb280a700740d5806500a648dc37f8701133206da029c0532106088c0358e0880a7) (ReplayFast.packedGroup 6 0x1e00084cb00d6004c3c98eab0406013420a80f91e62121c00382aa812b020c05f8f3b012a0aac20a8f28812b3cec2158f3e8107002470a8df9017e3832028c4f9008a00244d9925080573d8c7418f5503123cfa013c00906a2025402d803700ca405c2d580130aae3804738802b004e004c028809b051e020c7648eab1dca470c07d86af232606142298f3c8137004c0288039010610ac7ad4083804e062c2ab842b1d8d014608b81b3098e1e5c53c842b235500de041805b00ca004c18e8f6b1cae385c013804500a23a0c04d8f630316155c0748ecb1dce00dc0d9879701923c4204dce170106395c04d846710c1026e02d9017050a020c72b802700ca004c18e845b03823cfa028c0511eb9020e00b901680b70024041807100b6024621484251c25020e02d809108d6394c7b084690026119c041803c81230024028815a80eb121c011405f9c361d9470a405b9eba002470b805b08d601d202dc0091c2e3d7402d846700e9016e7b580090e76205472b805b1e7e01ac0098f6300be3d54041c00909de056a02dc45308b62184a2080f2807b3d6c3b28f510d5a0024709842900e2114c01e8f3b1fea185c6bb40519a6e0024020805b00d6004c27a84ef001201447b18e171eaa017c79f845300eb109c038405f8c2e149c94888a711a6517a028c05b00d6004c27a84ef001210ac70a80511c21016e27c80091c3610ac7b540518e2a13e418e87650d5a1b5c48388eb120a1fd40049017057e0a140d2902300e2114c2158e0c8083394c6fc842b1cad00f62d7842b02e23d6c7a8845319c21ab479d823b1d5100c6009836100163efc2d7876705ce390c01e828d1d06007c004820900620d442148071008218f44778453101e3a92020c61708a639ea018c00b098e0824173803d00623a0a01ec25d0077427c00f4031884610a421f8e78803f0684841815b000216ec12e801f0c11002e0058031088d00e614780e68063420c70d800b1e4e10847b0400b9d0e00c48418e1b0052011484f90171cba08fc1298285002e3efc7808eb11cb60a6c147800b05ae01347678eeb0072114c0388cf3033900e62dc90831c36002c76786191d6201341018e5b005204f47a1905f07b23d6407e81a318263d9c2338cf28063002470d8f6b005710ac7b040258002183200bc01705320a7401e801b0aca49443cb401b8002082c14c801703b60a4401e829d1a6e4c842b286e7189a01d400d803b08be11ac020802301de04c4276885f00a20cbc131401b807a34dc00d80251cba1102012c001053a0a6401e80170aca01d40558025189a082c1488d37005600241078c990166016a015c0010aca478462693210dce093c015803100be389a015c0390bc9006e00b80752376005c14c803d0522006c76a82850ebe0a740098d370056020c0068de481073af47818619013501d689c801680c3000404f40318e96424200bc031002e00f469b806108de106472e817880c300c400b829900c2078412f80a480c302ec0558031002e082c148803d053234dc030845926fa06d4a38918c80c3141427e820b0d764e940da8267257601842c884e50036330a030d4ab040e00940a183f503fa0cc49794031806200ec69b8017136642ac8b68299016a513c1058291292a12b422f802310761ee44ba835d08ea14ec393939f272a3c32011c001078d005e0008517004634dc14e829922ce0afc071801700e2427c1b34023a13e008a018c46b00e1008e28b8075053a004c1488d37050a008c7438767005739c430c8e79012200ac0048dfa8047145c0308075053a004c1488299050a020c0118ecf1e4e16c40188cd511fa2224446901b044223ac05d846f08c615640388f43250a12cc94f80bc812316c4048402380020a1414e82990522145c03080750106004c3b380231d7e186423784630ab240640388f1911ce05ec4364023853a004c28b806100ea1d9c14282990522020c07686190c2e008a041c0130106163c30c8ebf1d9e3b240188b32810734dc28180810026020c793809b8b6200c4048d04911f9020e00985af01da3c840c6863d11e221dc6cd838a80eb0a6403a91671e2101d614c85e70012381c7d3846b085201c2030c29d0a2e0a4414c8d37050a427c8b38ce7018e018420f919680c3493c10e82dd1dd5017e22183c680b703fc1e340418002117c23584ed07e20f1a01cc00107ee0f1a00fc5d71c11005e00984ad0d0e3fc490d81d88027002c0048e188017000400580131e4a3d7c21584151ed23cd42eb81b8802710847af400b801606b47b480091a5d002e7af8e85001238642158f6908423c94213807108ce3d9423584531cb23d042dc8eff008a02fc7ab84ed1eda0b946b4811a8003000401c801704ae0102000c52f0072000469c80090002002c00b9317213e38e2005c00b0072000469c81c68017004c00f8017001602443d687b10fb60ea41d2805f04da461c058805b019e04b4082405f8012017a00fc567003d017e0008017262e00e484f8d391c71005e000801700120e1a00bc52f0082000401c82d3016e04e40098017074a3f2402f807500120b8202fc0390d3a1ecc64e4041800200fe0048478802700e40008013021e34e2009c0090002427c71c803f0082004400981370972000484f8009007226e41ff9101000203d415f89731f4e0b9c55d403f8002))) (q (q (ReplayFast.packedGroup 6 0x20ac43f88c300ce02a4050852122f6105c99940a9806a44e4035819f01860e040fd92410896045c2cc8038813b01540f68035013a444c18c80a90fae354405480350d2601544da8b9a815300d434980be813b0154054809d020a17c403480c0813b00d46a8809c815300d404e8d5100aa041403480a90183015401a913900d6469c05c40a980aa01a40f6893f0fae249433f83dd169634b41dd914c813b08fc037405580aa02163a4803480ab00d489c81570152028c042853f013a067c0fd80df0a820154891943d08961eb404b819902a646d409086f70a4217b44b083112629027601a80850a7e365c01a80970242274c04b9113014602a42f7808501d200d489c8157013a1d944804085806a4c2405480e9006a44e40ab8097010a051431a837f0242123a04ec097015200d489c81570f9e03a40b489d2810b021404b81c3006a44e40cc80df014602a4074809d0622444c4e983d5223e2b1c2f684c30229027601a80a92272055c487887f025e244c02a844b0862054a042c19f006901be01282be80b30e34a2740358252053404e80e9006a0c4402c806f010a38840778b4d018219ac09c80a3012e07b408c8c9f0bda206447a84c300ce41e41b08de5231a42848d6408580de053402c809703da02743eb80e900ea0f1443d886f16422ef4042809917ae221c2f384c3169a214c5da8a1304b22e9413280b7235229ca042c14d013a016403a809716422ef40428097029a07b404e87d7078a220447d80e90bce130c3478b4d0cc6214c4288a12810b002401a831102b600142b1406f957601bc2f8809c80eb0d840ed918d1fce0d8a037c03500b2025c55d9113029a0c645ce9423043201bc539806901322f5c8d8887f10820922037c14d013a03a401a8059012e444c18c8b9d284608640378b4d062207d2037c7d70cd6032c2e782470d6101666c3809d029a01bc55d805900ea2ef401a831101d2028c0428b4d0cd603042b888ff11ea205c83c8240810b284c147923c80df027401a831123b22f5c3e781f9010a29cc02c8075177a05346c39177247a028c1c68ba50e8a05940798b9d01aa2d344298a1300de089c13291a910ea21e44b18ffd188a2f2c069932922c103ce8bb87af013a03a40a6832925622d3410c80c1163d021655f803480b305340f491cf14e500d601a80851576016404b84eb057d016604e8085157617c40a680590fae07b449f8d2d01e62d32042c059006a0274074814d010a025c3eb85e1229a2ef40608b4d049e214a042c3350069016601a809d01d20534033806915760cec19a80a300b2025c2f681ed0a9e0f745e2866b22da1c9c5a68129041608a201ac0fb006a056a037c0f722ee2b1c584403581f638140a68069157600d405180591df241dc5e24059814605340958a7303d2045c04e80e9012e1f5c4928883110220ac47d89f1193e198c5a6812d024a0ee4584836500de06444d74035800a04ac0a68d87012e0264042814d013a025c492887d12120ce45de8bd714e64fec859873b097a1b2c24985871796158c01a805909e214f2042c14d013a03a42f383bd010a2f5c3268b09025629cc0f483dd0cd62d34004918d1c3a03e41d2412981ee2c22074d49501d104860cf81c2823f08043f592b4823709740124111802e0a7a06ac66b01820ecc0db80d4821f0c5466883a481eb03dc07a40b7816e0e9a07bc28501ee41c414280f720fe50b40ad40f780120a1480b856280df2ff40a640199b2e12dc07b401180220064037897681f7019c08840f3843203ea077c225004500de0e88036818f01c400180910a6e043a001c07100060b24063815f01e5000ea498002818f103479784111c25000e16485b900e2031c0ad910f000603ba08cc1ef02560562089c20d01c5043e03880911eb9000600081b8800b000400240038002000a082c00103a503fe000819681f700040b140d98002036207cc0010389038e00080e281eb00040cd40e180020382047c001011d03ce00092cc81e300043aa40ef800251fa076c00128c903ae00087a081d3000415740e7800215da06ec00123fd033e00088e4819300049a840c7800208d2061c00114e902fe0008b9e817b00045b940bb80022d3a05cc001177d02d60008c10816700045bd40b180022fc2056c001170502ae00080f08153000407540a780022a22050c001178d027e0008c24813b00045e9409b8002307a04ac0011835024e0008b9081070004049407f80022d92035c00117b501460008b8a809b0004531404b80022d62024c001182d01160008c26808300045c9403980022f32019c001170d00a669b8151005213e47044029a3a64424278812b00ca00a40a4814f065e0cd419d8ff9213a13e46cc86b909ee00cc01c923b22164c4a01cc12b0052442419a84f902a2099c1d280a480672a140bb94a28053019401984f709f200a2019c4f709f2019489c8001013e1212014c3af2625003e0048040800f001c72a8e4f0106132c02281170066131c0c08187031a13fc2938c85005203f41ed90bb29420a14723820500fe49e445588a7109e003c45d90a90092012c36c83270d6500ce293802901fa046440d88d10a89001e041802900d6004c00380bf0066014404a40338316045c7a185af0eca33a404e85571e0e00cc01c8ec0800f3cf4041802901fa3d6c003842b1ec5) (ReplayFast.packedGroup 6 0x24226402d9fca000406c85048033003405e80150216005c024890d08961eb45b685211b764d9c5b583d509220cbc5aa40158032005c024800d16e2016402a400d801a00e41de913906da00b402091390022005409a803314cd010600a800d077a00e489c836d002200b41908041021a1564a2084b706722dfa020c00d077a00e489c836d002200b400a87d706420f0443e89090da6161c44088fb0082012c0ee8100809700cc00a4041802a36ec0198140805b44e4016801501ca29945ca804116fa36ec5c4854100dd01063eb8b23110223ec44188b3102e07b42598da31272105c02b4039805a2e34008800d06420ef40d5801501ee17b453083790206259c4b284b513620c3401c86650cce1b54367803320a100360cf8041001a2e3a020c19f002200b400a8b8d020600ce0f684b500d100b601980f715fa01940164033833e00b63a4804b00c20ef401980112712010400a8b2116f229840f6915110fa2424441882b005a005c024912b170a15042c3838f0d96045c1b9404b94c2005402081ed077a00cc008938922a221ec437802d0e8a06c41848f8716ad01063a48102805b0ef40168033a2720264081402d8e922e3a00ac015008244e40284015802e012400a804b065e019c0284015810607b400a809300a20c6c37c819f009a243c43e890900221b4c37185870a4200cc22580ac802b1d7c00b8049067601ac02887e303f61aa400a806105de0ef400883a500ba1e9a00ac1fb0fc6005c024833b05de03d418083d5002a00b40bb406b833e0142034c5ed0da60c8401c4065802e012419d834c80ab361c07b805526122bf202ac017009201848bb87af002246548e78055171e01445c68a61229e1b4c0de82b7124648cc85788731702244c4a9406196c601940b0807f00d22da40358b5b070201845b1806f16c236ec5908b5c80df46c443e8909110621e44158381071e161c9a681170d96132c280949280d72d8c00b9195009101860348b690a822d840308b6716c6112c5af8dbb16ba144c03f4069a2722d8a030cb632272047c5b4806100cb067c52e406196b601fc0b08381164235445ae40558fbe005c8bb8048809f03dc57d4017847e005a00cc0f715f9005e02482bf002e361c0124017803201240308017020617c40379139021a067c3548d51026a12b402a8100802f013c03084b5009200642f8806901ee019457e8a61002e2e3c8d8887f1082004418f824c802f01a400c80990aca005c0129113246a385c0a88efc80cb01c402485591a1a0afa030c0190092020c02891390082067c02691b11106205c49e8ed1016501265578049033e28f2024caaf00c200643f58201009214fc2c0404980c20064557811f004a044c0244061829607a40718aaf22722acc3e791b100c201c425b867f155901860a584b501c5015e33488a8800712b400140558cd20e042f54001800202ba023cf51000e39fa021c5d50459000602391f9000216e48418005004a07c407680c90086100c5f24043802213d402184f9039e015489c8d97068e0e9c89187ad021d01560218023024a0152000c5d70001015607091ec808f176400040459c0e10ac78840398446015a01ac06100e1006600480190072021c04c8c23008a05fc6aa803502e6026c3e789b5181e4c145b8868101ae01a407b8b2526f2381a022c01900f100e601280548033019429f88132882067c0238039227200d4034804500fa112c0458513003101963a4802501d601262ac8f62808f1d24004802501d6385a022c077008e15040664039807202542a4881301d6009404f8dbb016a02ac01a80690896012429083ef1c7e44c47f040398e9203ac012809f227201140cf80a70a8207ec29280ab006a01a488f855929261ebc03d8e41096e14844d28049007207dc1d592f70ec601942cd91cc80ab0afc01ac03515ae44e4568403595a200d40a380e300aa1484566819f0072447c225949314820fb43d78acf096e42bc56584cb089d01565688055159a051c07184b5006a1c4c07580251fc612dc2898aca80ab038c5688147096a00d438980eb004a3f8c25b8acb00720fb46d188ad11ea077201cc559248d00d62a5874915a100b67fb8cc0802300d40089309012d004601a80110e92028a008c06b007200b404e83bd00aa00d40cf8073002228fc55c4073877a015401a913900e60ce4590831b04f901ce04280730bda015407481ed006a2e6c4b8896f14de0c6c0b68381236224041ee86cd0da21d9444186330cce112c419906b17761ff48208122810b015429085130a9e0c6c5cd4011806a067c01680e900d601542f6864d00721c4c0f6832f002203c4039851314de0e0426185eb1696198c29583d480e701545dc8a7107022c82035c0390e260154016809d077a00d489c8ac117860ce428980db00222f22016c085013a038c01a802d065e019e004812680733b4401a4011865e07ec81c92eb1b523fcc00883e100e63344645402d806a44e4035819f01860e0405187d100aa07b41de80bf011e0f0c441887d105621e448480670152028422580390e8645842a08167269a4824490838f032a50a407e904f005a0472054c05503da00d489c806b07020f0c441881710fe219c461852122f60bf48bf9333081e086405c843b10a602ea033c035227201ac0cf80c300aa07b41c083c31106)) (q (ReplayFast.packedGroup 5 0xe80b800180060004012803e8003000c002800100120b347044005801644e400e8005000e13e4014820f002e044400680230036003c6268483011218b4713822f12c500360059139003a005c0888005000e00a4107812d17aa50ec03185e3002a410c068823d0212082c013400b80060034008800b02360b540e780030416002c09f811b01da00340298111000a04b4021821f17c9002e00680530222082c002812d0006001c27c802909e23664107800b279d001e006801b000a007c12781a109de13d4029811104ca0024142875d018e004c040801907da12b4229802f0b520084003842b125237e48078e0c803f002400f4027825a0a84019800a803f016c2b1400d8012003400b80011c11005e004875d001b007c002812d000600a400b820f09e20a8400681250081007e002800300a6004c004801b051e0b3418e801f0ac613bc00c809100e2114c010842b050a380402f8e111c1a0e0c70a40219ec200f4729401f80060b34007c009000a13d42b1400b85422f540168954800b003c00584ed09e6006c00080090009003e005800900da00842b1400b80160044029801b001200c47df91ab04ba0112005c0090022056c127825d0036007c06380530012119c00c85010026002c14780030056003c16f803512460e541c9802708561c5470a805f03162a7a013cd3f1eb6062c01340359dc610ac701402b9bf610ac73f400780724f2401b4003800e000c015800101ce03742db85a70bae420c704402b800600fa003c003000e0234003812d0006422439d40078076000e19d8002800b0a140638453008e0014215802b1cad00166fd80071c21000e0018035000a3be40048e0508423bba01ac0091365000e001804904a600e407f87490069012602481a08007012400187490012361c03a80a48007012c12994230bf601241058011003600246c3828f016e26cc85080030dd63fe484083a480070024a1190a11b0e02dc4c980c5000644e40fd87e30ab60c52001c0c51326002405b8003051e179c029804d0af2529c011404d9b0e002409d80c521420a3c1b0942300a60e9418a833f20be041ca2687cb0026211c8a0804d1846026c21c87610605013618984c30161012e0248009041e221c71c89b309e20a82024c00500d9003678f800c80830aa4006403990a6003201bc2b3001900ce138800c805b09bc0064019800200da00bc0cf05a9005667e82c31ff1003600b8049002a465400a8559005a003489c8b770216204c1088b7503d2004400c882d16dd00b608b800d002a00b43a48b74805b003400a821122722ddc00c8b6f0a8202f42f68713009e1564016852116da) (ReplayFast.packedGroup 0 0x80090006158a000c0012891))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28000 : (runProg 6 (evenMask 217) (s28000,get4 s28000 0) p28000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h88 h90 h100 h102 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z4811,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),(R Z5683 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,(R (R Z6779 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u81 81),Z5127,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z1974 102),Z6039,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2852 127),(R (R Z7091 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5328 u90 90),Z1371,Z1371⟩,⟨(R (R u106 Z2186 106) u108 108),Z6335,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z678,Z4428,Z678,Z678⟩,⟨Z1516,(R Z5495 u48 48),Z1516,Z1516⟩,⟨(R Z2503 u108 108),Z6543,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3216,(R Z7638 u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z4854,Z940,Z940⟩,⟨(R u36 Z1833 36),(R Z5748 u48 48),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2732 113),Z6820,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3661,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,(R Z5194 u90 90),Z1129,Z1129⟩,⟨Z2016,(R Z6083 u108 108),Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R (R Z7309 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3874,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1407,Z5367,Z1407,Z1407⟩,⟨(R u36 Z2250 36),(R (R Z6368 u24 24) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3094,(R (R Z7527 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z709,Z4548,Z709,Z709⟩,⟨(R Z1547 u90 90),(R Z5520 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2534 113),Z6576,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),Z7690,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3510,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,Z5062,Z978,Z978⟩,⟨(R u102 Z1899 102),(R Z5853 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,Z6878,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3716,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,(R Z5234 u90 90),Z1260,Z1260⟩,⟨(R u102 Z2070 102),Z6143,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2953 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4125,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z5414 u48 48),Z1452,Z1452⟩,⟨Z2358,(R (R Z6390 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3124,(R (R Z7544 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z734 15),Z4732,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z5564 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6615,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3258 127),Z7714,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,(R Z5098 u48 48),Z1016,Z1016⟩,⟨(R u102 Z1958 102),(R (R Z5973 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2801,Z6976,Z2801,Z2801⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨Z1300,Z5290,Z1300,Z1300⟩,⟨Z2121,Z6280,Z2121,Z2121⟩,⟨(R Z2991 u42 42),(R (R Z7495 u24 24) u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u102 Z2389 102),Z6450,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3182,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z754 79),Z4783,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5604 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R Z7788 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z902 82),(R Z4818 u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1821 36),(R Z5704 u48 48),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2696 u100 100),(R (R Z6796 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1085,Z5145,Z1085,Z1085⟩,⟨Z1978,(R (R Z6047 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2880,Z7095,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5336 u48 48) u90 90),Z1389,Z1389⟩,⟨Z2191,Z6348,Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,Z4484,Z688,Z688⟩,⟨Z1520,Z5501,Z1520,Z1520⟩,⟨(R u49 Z2511 49),(R Z6551 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,Z7643,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z4858,Z950,Z950⟩,⟨(R u36 Z1837 36),Z5752,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2743 113),Z6827,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3668,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1168,Z5205,Z1168,Z1168⟩,⟨Z2028,Z6091,Z2028,Z2028⟩,⟨(R Z2911 u88 88),(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u76 Z496 76),Z3878,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1425,Z5371,Z1425,Z1425⟩,⟨Z2318,(R (R Z6373 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3099,(R (R Z7531 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨(R Z1552 u90 90),(R Z5531 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6584 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3244 63),Z7697,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z993 u18 18) u24 24),Z5070,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u102 Z1906 102),(R Z5859 u48 48),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2788,(R (R Z6947 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R Z5254 u48 48),Z1280,Z1280⟩,⟨(R Z2081 u100 100),(R Z6152 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2961,(R (R Z7407 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z594 76),Z4144,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,(R Z5420 u90 90),Z1478,Z1478⟩,⟨(R u102 Z2376 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3140 63),(R (R Z7548 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4754 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R Z5576 u90 90),Z1644,Z1644⟩,⟨Z2594,Z6631,Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z7726 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3578,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1046,(R Z5102 u90 90),Z1046,Z1046⟩,⟨(R u102 Z1962 102),Z5991,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2814 63),Z6988,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3811,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1310 u18 18),Z5302,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2168 106),Z6300,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3002,(R (R Z7499 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z634 15),(R Z4356 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z5453,Z1504,Z1504⟩,⟨(R u106 Z2393 106),(R Z6476 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3196,(R (R Z7564 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z760 15),Z4794,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5628 u48 48),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u36 Z2655 36),(R Z6680 u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z4823 u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z1825 36),Z5729,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2700,(R (R Z6800 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1108 82),(R Z5168 u48 48),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2002,Z6059,Z2002,Z2002⟩,⟨(R Z2885 u24 24),Z7107,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5340,Z1394,Z1394⟩,⟨Z2204,(R (R Z6356 u24 24) u88 88),Z2204,Z2204⟩,⟨Z3068,(R (R Z7519 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z692,Z4504,Z692,Z692⟩,⟨Z1530,Z5506,Z1530,Z1530⟩,⟨(R u49 Z2524 49),Z6559,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,Z7665,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z4890 u48 48),Z960,Z960⟩,⟨(R u36 Z1843 36),Z5826,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2753,Z6832,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z288 102),Z3683,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),Z5219,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2037 36),(R (R Z6114 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2927 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨Z1429,Z5394,Z1429,Z1429⟩,⟨Z2338,(R (R Z6378 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3112,(R (R Z7535 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z721,Z4692,Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5538 u48 48) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),Z7703,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z999 82),Z5080,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1923,(R Z5869 u48 48),Z1923,Z1923⟩,⟨Z2792,(R (R Z6952 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z341 79),Z3745,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5264 u48 48),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2107 u42 42),Z6168,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,Z7423,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z605 76),Z4188,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1483,(R Z5429 u90 90),Z1483,Z1483⟩,⟨(R u106 Z2380 106),(R (R Z6400 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3154 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4769,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),(R Z5580 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6639,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3268 63),Z7731,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3591,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1053,(R Z5109 u90 90),Z1053,Z1053⟩,⟨(R u102 Z1966 102),Z6004,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2834 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3817,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R Z5307 u48 48),Z1343,Z1343⟩,⟨(R u106 Z2172 106),Z6312,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3013 u90 90),(R (R Z7503 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4391 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,(R Z5460 u48 48),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6508,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z7575,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z786 79),Z4798,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,(R Z5647 u48 48),Z1791,Z1791⟩,⟨(R u36 Z2666 36),Z6691,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4834 u48 48),Z917,Z917⟩,⟨(R u36 Z1829 36),(R Z5743 u48 48),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2707 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3645,Z261,Z261⟩,⟨(R u82 Z1119 82),(R Z5187 u48 48),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2009,Z6068,Z2009,Z2009⟩,⟨Z2897,Z7127,Z2897,Z2897⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3864,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1399,Z5352,Z1399,Z1399⟩,⟨(R Z2237 u108 108),(R (R Z6363 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R (R Z7523 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z703,Z4532,Z703,Z703⟩,⟨Z1540,(R Z5510 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2528 113),Z6566,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3229,(R Z7680 u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u81 81),(R Z4900 u48 48),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1893 u38 38),(R Z5832 u48 48),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6851 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3701,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1236,(R Z5227 u90 90),Z1236,Z1236⟩,⟨(R u102 Z2059 102),Z6132,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2943 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3886,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1439 76),Z5405,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2344,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2344,Z2344⟩,⟨(R Z3120 u108 108),(R (R Z7539 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4716 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5560 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6607,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),Z7709,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5087,Z1006,Z1006⟩,⟨(R u102 Z1954 102),Z5954,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2796 102),(R (R Z6957 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨Z1292,Z5286,Z1292,Z1292⟩,⟨(R u106 Z2113 106),Z6256,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,(R (R Z7490 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4272,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1495,Z5440,Z1495,Z1495⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6420,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3165 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4779,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6652,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),Z7767,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z194,Z3613,Z194,Z194⟩,⟨Z1063,(R Z5114 u90 90),Z1063,Z1063⟩,⟨(R u102 Z1970 102),Z6015,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3828,Z406,Z406⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨(R u106 Z2182 106),Z6324,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4412 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1512,(R Z5484 u48 48),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6535,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,Z7587,Z3212,Z3212⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4805,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1811,Z5652,Z1811,Z1811⟩,⟨Z2680,(R (R Z6717 u24 24) u88 88),Z2680,Z2680⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4812,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨Z2691,(R (R Z6793 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),(R Z5134 u48 48),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1975 102),Z6043,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2855,(R (R Z7092 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5329 u90 90),Z1375,Z1375⟩,⟨(R u106 Z2187 106),Z6336,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3050 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z680,(R Z4456 u48 48),Z680,Z680⟩,⟨Z1517,Z5496,Z1517,Z1517⟩,⟨Z2504,Z6544,Z2504,Z2504⟩,⟨Z3218,Z7640,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z4855 u48 48),Z941,Z941⟩,⟨(R u36 Z1834 36),(R Z5749 u48 48),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2733 113),Z6821,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3663,Z275,Z275⟩,⟨Z1142,Z5195,Z1142,Z1142⟩,⟨Z2024,(R Z6084 u108 108),Z2024,Z2024⟩,⟨(R Z2908 u88 88),(R (R Z7310 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 Z486 76),Z3875,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R Z6370 u24 24) u88 88),(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48)⟩,⟨Z3095,(R (R Z7528 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z711,Z4552,Z711,Z711⟩,⟨(R Z1548 u90 90),(R Z5521 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2535 113),Z6580,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),Z7691,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5065,Z979,Z979⟩,⟨(R u102 Z1900 102),Z5855,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),(R (R Z6887 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3719,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,Z5236,Z1273,Z1273⟩,⟨(R u102 Z2071 102),Z6144,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2955 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4127,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,Z5415,Z1465,Z1465⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R Z6391 u24 24) u88 88),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3127 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4751,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R Z5565 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6616,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),Z7716,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),Z5099,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1959 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,Z6980,Z2806,Z2806⟩⟩,⟨⟨(R Z376 u24 24),Z3774,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1301,Z5291,Z1301,Z1301⟩,⟨Z2125,(R (R Z6294 u24 24) u88 88),Z2125,Z2125⟩,⟨Z2992,(R (R (R Z7496 u24 24) u88 88) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z620 15),Z4328,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1501,(R Z5450 u48 48),Z1501,Z1501⟩,⟨Z2390,Z6456,Z2390,Z2390⟩,⟨Z3191,(R (R Z7561 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z755 79),(R Z4785 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5605,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6675 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),(R Z7824 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z903 82),(R Z4820 u90 90),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1822 36),Z5726,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2697 u100 100),(R (R Z6797 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,Z5146,Z1086,Z1086⟩,⟨Z1989,(R (R Z6048 u24 24) u88 88),Z1989,Z1989⟩,⟨(R Z2882 u24 24),Z7096,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z5337 u90 90),Z1390,Z1390⟩,⟨Z2192,(R (R Z6350 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u127 Z3061 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,Z4492,Z689,Z689⟩,⟨Z1525,(R Z5503 u48 48),Z1525,Z1525⟩,⟨(R u49 Z2514 49),(R Z6552 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3222,Z7645,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z951,Z4877,Z951,Z951⟩,⟨(R u36 Z1838 36),Z5823,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2744 113),Z6828,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3670,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1174,Z5206,Z1174,Z1174⟩,⟨Z2029,Z6095,Z2029,Z2029⟩,⟨Z2912,(R (R Z7316 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3879,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u76 Z1426 76),Z5372,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2319,(R (R Z6374 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3106,(R (R Z7532 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z718,Z4648,Z718,Z718⟩,⟨Z1553,(R Z5534 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6587,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),Z7698,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z995 u24 24),Z5071,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1907 102),(R Z5863 u48 48),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2789 102),(R (R Z6948 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3739,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5260,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2083,Z6155,Z2083,Z2083⟩,⟨Z2965,(R (R Z7408 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),Z4148,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1479,(R Z5423 u90 90),Z1479,Z1479⟩,⟨Z2377,(R (R Z6396 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4757,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1653 u88 88),(R (R Z5577 u48 48) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2597 49),Z6632,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,Z7727,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3582,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1048,(R Z5103 u90 90),Z1048,Z1048⟩,⟨(R u102 Z1963 102),Z5992,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2815 63),Z6989,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z386,Z3813,Z386,Z386⟩,⟨Z1311,(R Z5303 u48 48),Z1311,Z1311⟩,⟨(R u106 Z2169 106),Z6306,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3003 106),(R (R Z7500 u24 24) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4376 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,Z5456,Z1505,Z1505⟩,⟨(R u102 Z2394 102),Z6483,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3197,(R (R Z7565 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z761 15),(R Z4795 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5638,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u36 Z2661 36),(R Z6683 u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z4824 u90 90),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u36 Z1826 36),Z5738,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2701 49),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u82 Z1109 82),Z5178,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2004,Z6062,Z2004,Z2004⟩,⟨Z2886,Z7117,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z5341,Z1395,Z1395⟩,⟨Z2214,(R (R Z6358 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3071,(R (R Z7520 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z694,Z4508,Z694,Z694⟩,⟨Z1534,Z5507,Z1534,Z1534⟩,⟨(R u113 Z2525 113),Z6562,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3226,Z7669,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z4894 u48 48),Z961,Z961⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,⟨Z2755,(R Z6834 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z289 102),Z3686,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1180 u88 88),Z5221,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2040,(R (R Z6115 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u49 Z2929 49),Z7332,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3883,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),Z5395,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,(R (R Z6380 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3115,(R (R Z7536 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z722,(R Z4696 u48 48),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6596,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),Z7705,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1000 82),(R Z5084 u48 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1951 102),(R Z5870 u48 48),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2793 102),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1287 u81 81),Z5265,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2108 u42 42),(R (R Z6238 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z7426,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z608 76),Z4192,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1490,(R Z5430 u90 90),Z1490,Z1490⟩,⟨(R u106 Z2381 106),Z6410,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3162 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R (R Z5581 u48 48) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6643,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),(R Z7736 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3593,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1057,(R (R Z5111 u48 48) u90 90),Z1057,Z1057⟩,⟨(R u102 Z1967 102),Z6008,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2837 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3823,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1349,(R Z5308 u48 48),Z1349,Z1349⟩,⟨(R u106 Z2179 106),Z6316,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3018,(R (R Z7504 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),(R Z4392 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z7576,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z787 79),(R Z4799 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R Z5648 u48 48),Z1808,Z1808⟩,⟨(R u36 Z2667 36),Z6695,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z4836,Z922,Z922⟩,⟨(R u36 Z1830 36),Z5744,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2719 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3652,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1120 82),(R Z5188 u48 48),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2010,Z6071,Z2010,Z2010⟩,⟨Z2899,Z7154,Z2899,Z2899⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3866,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1401,(R Z5359 u48 48),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R (R Z6364 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R (R Z7524 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z705,Z4536,Z705,Z705⟩,⟨Z1541,(R Z5513 u90 90),Z1541,Z1541⟩,⟨(R u113 Z2530 113),Z6568,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),Z7683,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u81 81),Z4901,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1894 u38 38),(R Z5833 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2777 u38 38),Z6852,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3703,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1241,(R (R Z5231 u48 48) u90 90),Z1241,Z1241⟩,⟨(R u102 Z2060 102),Z6135,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2946 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z3996 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5408 u48 48),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2345,(R (R Z6386 u24 24) u88 88),Z2345,Z2345⟩,⟨(R Z3121 u108 108),(R (R (R Z7541 u24 24) u88 88) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4720 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5561 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6608,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3255 127),Z7710,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1010 82),(R Z5088 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1955 102),Z5955,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2797,(R (R Z6958 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1294,Z5287,Z1294,Z1294⟩,⟨(R u106 Z2115 106),(R Z6275 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2988 u42 42),(R (R Z7491 u24 24) u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4284,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨(R u106 Z2386 106),(R Z6432 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3166 127),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4780 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5585 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6656 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),Z7768,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u81 81),Z5116,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z1971 102),Z6019,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2847 127),(R (R Z7087 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z5316,Z1364,Z1364⟩,⟨(R (R u106 Z2183 106) u108 108),Z6326,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3035 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4416 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,Z5485,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3213,Z7617,Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4808,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1812 u100 100),(R Z5659 u48 48),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R (R Z6734 u24 24) u88 88),Z2682,Z2682⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4813 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5694 u48 48),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2694 u100 100),(R (R Z6794 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,Z5137,Z1076,Z1076⟩,⟨(R u102 Z1976 102),(R (R Z6045 u24 24) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2859,(R (R Z7093 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3843,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R Z5332 u90 90),Z1376,Z1376⟩,⟨(R (R u106 Z2188 106) u108 108),Z6343,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z682,Z4460,Z682,Z682⟩,⟨Z1518,(R Z5499 u48 48),Z1518,Z1518⟩,⟨(R Z2505 u108 108),Z6547,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3219,Z7641,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3452,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z948,Z4856,Z948,Z948⟩,⟨(R u36 Z1835 36),Z5750,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2738 113),Z6823,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3665,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1153 u24 24),Z5197,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2025,Z6087,Z2025,Z2025⟩,⟨(R Z2909 u88 88),(R (R Z7311 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3876,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1412,(R Z5369 u48 48),Z1412,Z1412⟩,⟨Z2295,(R (R Z6371 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3096,(R (R Z7529 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z714,Z4628,Z714,Z714⟩,⟨(R Z1549 u90 90),(R (R Z5528 u48 48) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6581 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R Z7692 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3514,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,Z5067,Z980,Z980⟩,⟨(R u102 Z1901 102),Z5856,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2783,Z6894,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z320 15),Z3726,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z5243 u48 48),Z1274,Z1274⟩,⟨(R u102 Z2072 102),Z6147,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2956 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4136 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5416,Z1470,Z1470⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z6392 u24 24) u88 88),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3128 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4752,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),(R (R Z5573 u48 48) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6619,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3260 127),(R Z7724 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨(R u102 Z1960 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2808 63),Z6981,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3794,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1304,(R Z5299 u48 48),Z1304,Z1304⟩,⟨Z2135,(R (R Z6295 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u106 Z2994 106),(R (R Z7497 u24 24) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4353 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,Z5451,Z1502,Z1502⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6463,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3194,(R (R Z7562 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z757 79),Z4791,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨Z2645,(R Z6676 u108 108),Z2645,Z2645⟩,⟨(R u127 Z3297 127),(R Z7843 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z906 82),(R Z4821 u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z1823 36),Z5727,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2698 u100 100),(R (R Z6798 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,Z5147,Z1096,Z1096⟩,⟨Z1990,Z6051,Z1990,Z1990⟩,⟨(R Z2883 u24 24),Z7100,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R Z5338 u90 90),Z1392,Z1392⟩,⟨Z2193,(R (R Z6352 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3062 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,Z4496,Z690,Z690⟩,⟨Z1528,(R Z5504 u48 48),Z1528,Z1528⟩,⟨(R u49 Z2515 49),Z6555,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3223,Z7649,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R Z4879 u48 48),Z952,Z952⟩,⟨(R u36 Z1839 36),(R Z5824 u48 48),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2745 113),Z6829,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3680,Z284,Z284⟩,⟨(R Z1176 u88 88),Z5214,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2030,Z6098,Z2030,Z2030⟩,⟨(R u49 Z2920 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3880,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1427,Z5391,Z1427,Z1427⟩,⟨Z2328,(R (R Z6375 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3108,(R (R Z7533 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z719,(R Z4680 u48 48),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5536 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6588,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),Z7701,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5074 u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1911,(R Z5864 u48 48),Z1911,Z1911⟩,⟨Z2790,(R (R Z6949 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3742,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5262,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2104 u42 42),Z6159,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,(R (R Z7409 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z602 76),(R Z4176 u48 48),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1480,(R (R Z5427 u48 48) u90 90),Z1480,Z1480⟩,⟨Z2378,(R (R Z6398 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4764 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1654 u88 88),(R Z5578 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2598 49),(R Z6635 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),Z7728,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3587,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1051,(R Z5104 u90 90),Z1051,Z1051⟩,⟨(R u102 Z1964 102),Z5999,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2823 63),Z7018,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z397,Z3814,Z397,Z397⟩,⟨(R Z1314 u18 18),Z5304,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2170 106),Z6310,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3005 106),(R (R Z7501 u24 24) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4380 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3199,(R (R Z7566 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),Z4796,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R Z5643 u48 48),Z1765,Z1765⟩,⟨(R u36 Z2664 36),(R Z6684 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4825 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1827 36),(R Z5739 u48 48),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2705 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨Z1110,(R Z5179 u48 48),Z1110,Z1110⟩,⟨Z2006,Z6063,Z2006,Z2006⟩,⟨Z2888,Z7121,Z2888,Z2888⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1396,Z5349,Z1396,Z1396⟩,⟨Z2235,(R (R Z6360 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3085,(R (R Z7521 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z695,Z4512,Z695,Z695⟩,⟨Z1535,Z5508,Z1535,Z1535⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3227,Z7670,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u81 81),(R Z4898 u48 48),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1885,(R Z5828 u48 48),Z1885,Z1885⟩,⟨Z2768,Z6836,Z2768,Z2768⟩⟩,⟨⟨Z290,Z3697,Z290,Z290⟩,⟨Z1181,(R Z5222 u90 90),Z1181,Z1181⟩,⟨(R u36 Z2049 36),(R (R Z6116 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2932 49),Z7349,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3884,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1437 76),Z5396,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2342,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2342,Z2342⟩,⟨(R Z3118 u108 108),(R (R Z7537 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z723,Z4704,Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z6600,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3252 127),(R Z7707 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5085,Z1004,Z1004⟩,⟨(R u102 Z1952 102),(R Z5871 u48 48),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2794,(R (R Z6955 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z344 79),Z3747,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,Z5266,Z1289,Z1289⟩,⟨(R u106 Z2110 106),(R (R Z6240 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2980,Z7436,Z2980,Z2980⟩⟩,⟨⟨(R u76 Z612 76),(R Z4240 u48 48),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1491,Z5432,Z1491,Z1491⟩,⟨(R u102 Z2382 102),Z6412,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3163 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4773,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5582 u48 48) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6647,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3271 63),(R Z7760 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3595,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1058,(R Z5112 u90 90),Z1058,Z1058⟩,⟨(R u102 Z1968 102),(R Z6011 u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2840 127),(R (R Z7083 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3826,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1350,Z5310,Z1350,Z1350⟩,⟨(R u106 Z2180 106),Z6319,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3019 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4400 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6519,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3209,Z7577,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z788 79),Z4801,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1809,(R Z5649 u48 48),Z1809,Z1809⟩,⟨Z2669,Z6703,Z2669,Z2669⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4851,Z935,Z935⟩,⟨(R u36 Z1831 36),Z5746,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2727 113),Z6818,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3653,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1121 82),(R Z5189 u48 48),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2013,Z6075,Z2013,Z2013⟩,⟨Z2902,Z7157,Z2902,Z2902⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3868,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1403,Z5362,Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R (R Z6366 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,(R (R Z7525 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z706,(R Z4540 u48 48),Z706,Z706⟩,⟨Z1542,(R (R Z5517 u48 48) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6571,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z7685,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3508,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),Z5058,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1896 u38 38),(R Z5834 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),Z6865,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z294,Z3704,Z294,Z294⟩,⟨Z1248,(R Z5232 u90 90),Z1248,Z1248⟩,⟨Z2064,Z6136,Z2064,Z2064⟩,⟨(R u113 Z2947 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4008,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),Z5409,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2347,(R (R Z6387 u24 24) u88 88),Z2347,Z2347⟩,⟨(R Z3122 u108 108),(R (R Z7542 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4724,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R (R Z5562 u48 48) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z6611 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),Z7712,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1011 82),Z5090,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1956 102),Z5959,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2798 102),Z6971,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨Z1295,(R Z5288 u48 48),Z1295,Z1295⟩,⟨(R u106 Z2116 106),(R Z6276 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2989 u42 42),(R (R Z7493 u24 24) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4300 u48 48),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1497,Z5446,Z1497,Z1497⟩,⟨(R u106 Z2387 106),Z6436,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3175,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z752 79),Z4781,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5586 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6659,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),Z7778,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u81 81),(R Z5123 u48 48),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1972 102),Z6023,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2849 127),(R (R Z7088 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R Z5323 u48 48),Z1366,Z1366⟩,⟨(R (R u106 Z2184 106) u108 108),Z6328,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,(R Z4419 u90 90),Z669,Z669⟩,⟨Z1514,Z5486,Z1514,Z1514⟩,⟨(R Z2501 u108 108),Z6539,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3214,Z7633,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z792 79),(R Z4809 u48 48),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5662,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,Z6737,Z2684,Z2684⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4815 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1820 36),(R Z5702 u48 48),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2695,(R (R Z6795 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,(R Z5144 u48 48),Z1084,Z1084⟩,⟨Z1977,(R (R Z6046 u24 24) u88 88),Z1977,Z1977⟩,⟨Z2871,(R (R Z7094 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5334 u90 90),Z1388,Z1388⟩,⟨Z2189,Z6344,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z684,Z4472,Z684,Z684⟩,⟨Z1519,Z5500,Z1519,Z1519⟩,⟨(R u49 Z2510 49),Z6548,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,Z7642,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z4857,Z949,Z949⟩,⟨(R u36 Z1836 36),Z5751,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2739 113),Z6826,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z281,Z3666,Z281,Z281⟩,⟨(R Z1154 u24 24),(R Z5204 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2027,Z6090,Z2027,Z2027⟩,⟨(R Z2910 u88 88),(R (R Z7313 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u106 Z492 106),Z3877,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1418 u12 12),Z5370,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2300,(R (R Z6372 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3097,(R (R Z7530 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z715,(R Z4636 u48 48),Z715,Z715⟩,⟨(R Z1551 u90 90),(R Z5530 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6583 u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3242 63),Z7694,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨Z990,Z5068,Z990,Z990⟩,⟨(R u102 Z1905 102),(R Z5857 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R (R Z6932 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,Z5245,Z1277,Z1277⟩,⟨Z2076,(R Z6151 u108 108),Z2076,Z2076⟩,⟨(R u113 Z2958 113),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4140,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1471,(R Z5418 u90 90),Z1471,Z1471⟩,⟨(R u106 Z2375 106),(R (R Z6394 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3137 63),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4753,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5574 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6623,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3261 127),(R Z7725 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1025,Z5101,Z1025,Z1025⟩,⟨(R u102 Z1961 102),Z5986,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2811 63),Z6985,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3810,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1307,Z5300,Z1307,Z1307⟩,⟨(R u106 Z2167 106),(R (R Z6296 u24 24) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2997 106),(R (R Z7498 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4355 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5452,Z1503,Z1503⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6475 u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3195,(R (R Z7563 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z758,Z4793,Z758,Z758⟩,⟨(R (R Z1737 u38 38) u42 42),Z5607,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,(R Z6679 u108 108),Z2647,Z2647⟩,⟨(R u127 Z3298 127),Z7852,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z4822 u48 48) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u36 Z1824 36),(R Z5728 u48 48),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2699 u100 100),(R (R Z6799 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1107 82),Z5166,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2001,Z6054,Z2001,Z2001⟩,⟨(R Z2884 u24 24),Z7104,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z5339 u90 90),Z1393,Z1393⟩,⟨Z2203,(R (R Z6354 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,(R Z4500 u48 48),Z691,Z691⟩,⟨Z1529,(R Z5505 u48 48),Z1529,Z1529⟩,⟨(R u49 Z2518 49),Z6556,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,Z7663,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z953,Z4881,Z953,Z953⟩,⟨(R u36 Z1841 36),Z5825,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2750,Z6830,Z2750,Z2750⟩⟩,⟨⟨Z287,Z3682,Z287,Z287⟩,⟨(R Z1177 u88 88),(R Z5218 u48 48),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2036 36),Z6100,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3881,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u76 Z1428 76),(R Z5393 u48 48),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2329,(R (R Z6376 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3110,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z720,Z4688,Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5537 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6591,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z7702,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z998 82),Z5077,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1913,(R Z5865 u48 48),Z1913,Z1913⟩,⟨(R u102 Z2791 102),(R (R Z6951 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3743,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5263,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2105 u42 42),Z6163,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2969,(R (R Z7410 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z603 76),Z4184,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1481,(R Z5428 u90 90),Z1481,Z1481⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6399 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3153 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4767,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R Z5579 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2609 49),(R Z6636 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3266 63),Z7730,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3589,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1052,(R Z5107 u90 90),Z1052,Z1052⟩,⟨(R u102 Z1965 102),Z6000,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2826 63),(R Z7027 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3816,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨(R u106 Z2171 106),Z6311,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),(R (R Z7502 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4389 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6503,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z7567,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4797,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1770 36),Z5645,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2665,(R Z6688 u108 108),Z2665,Z2665⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4827,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u36 Z1828 36),Z5740,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2706 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3644,Z258,Z258⟩,⟨Z1111,(R Z5183 u48 48),Z1111,Z1111⟩,⟨Z2007,Z6067,Z2007,Z2007⟩,⟨Z2891,Z7125,Z2891,Z2891⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨Z1398,Z5350,Z1398,Z1398⟩,⟨(R Z2236 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R (R Z7522 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z702,Z4524,Z702,Z702⟩,⟨Z1536,(R Z5509 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z6564,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3228,(R Z7679 u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3498,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z965 u81 81),(R Z4899 u48 48),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1892 u38 38),Z5829,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6843 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3699,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,(R Z5224 u90 90),Z1235,Z1235⟩,⟨(R u102 Z2058 102),Z6131,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2940 113),Z7350,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3885,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1438,(R Z5404 u48 48),Z1438,Z1438⟩,⟨Z2343,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2343,Z2343⟩,⟨Z3119,(R (R Z7538 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z727 15),(R Z4712 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6603,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),Z7708,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z5086,Z1005,Z1005⟩,⟨(R u102 Z1953 102),(R (R Z5899 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2795 102),(R (R Z6956 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3756,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,Z5267,Z1291,Z1291⟩,⟨(R u106 Z2112 106),Z6255,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),(R (R Z7489 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4241,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1494,(R Z5439 u48 48),Z1494,Z1494⟩,⟨(R u102 Z2383 102),Z6419,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3164 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4778,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5583 u48 48) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6648,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),Z7766,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3604,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1059,(R Z5113 u90 90),Z1059,Z1059⟩,⟨(R u102 Z1969 102),(R Z6012 u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2841 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3827,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1351,Z5311,Z1351,Z1351⟩,⟨(R u106 Z2181 106),Z6320,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3024 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4408 u48 48) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1511,Z5463,Z1511,Z1511⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6522,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3210,Z7585,Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4802,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1810,Z5650,Z1810,Z1810⟩,⟨Z2678,Z6710,Z2678,Z2678⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z4853,Z938,Z938⟩,⟨(R u36 Z1832 36),(R Z5747 u48 48),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2731 113),Z6819,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3660,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1126 u88 88),Z5192,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2015,Z6076,Z2015,Z2015⟩,⟨Z2906,(R (R Z7308 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z484 u42 42),Z3873,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1405,Z5365,Z1405,Z1405⟩,⟨Z2241,(R (R Z6367 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3093,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z708,Z4544,Z708,Z708⟩,⟨Z1546,(R Z5518 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z6572,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),Z7688,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R Z5059 u90 90),Z970,Z970⟩,⟨Z1897,Z5835,Z1897,Z1897⟩,⟨(R Z2779 u38 38),(R Z6875 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,Z3706,Z300,Z300⟩,⟨Z1259,(R Z5233 u90 90),Z1259,Z1259⟩,⟨Z2065,Z6139,Z2065,Z2065⟩,⟨(R u113 Z2952 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4036 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5412 u48 48),Z1447,Z1447⟩,⟨Z2348,(R (R Z6388 u24 24) u88 88),Z2348,Z2348⟩,⟨(R Z3123 u108 108),(R (R Z7543 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4728,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5563 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6612 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),(R Z7713 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1012 82),Z5091,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1957 102),Z5960,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2799 102),Z6974,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z364,Z3771,Z364,Z364⟩,⟨Z1298,Z5289,Z1298,Z1298⟩,⟨(R u106 Z2119 106),Z6279,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2990 u42 42),(R (R Z7494 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4304,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1499,Z5448,Z1499,Z1499⟩,⟨(R u102 Z2388 102),Z6448,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3177,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z753 79),Z4782,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6660,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R Z7787 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3616,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u81 81),Z5126,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z1973 102),Z6028,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3831,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1369,(R Z5327 u90 90),Z1369,Z1369⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6332 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,(R Z4420 u90 90),Z671,Z671⟩,⟨Z1515,Z5487,Z1515,Z1515⟩,⟨(R Z2502 u108 108),Z6540,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3215,Z7635,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z793 79),Z4810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),Z5681,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,(R (R Z6765 u24 24) u88 88),Z2686,Z2686⟩,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28000 ok28000)
