import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s32715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 1098969576328790054) (lf 57349)) (node (lf 131403384938639) (lf 119858981978166) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 1135024762163740756) (lf 6510223377) (lf 6510223377)) (node (lf 62129722695761) (lf 828737101985054728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 900799099506311300) (lf 734172510832263184) (lf 882806689282687032) (lf 900799099506311300)) (node (lf 9076653868811560468630) (lf 7084333436405832597532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 122605478772748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 7748524298456525225992) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981059645553156100) (lf 113259361976336) (lf 945864780378947654) (lf 10182981059645553156100)) (node (lf 2105537) (lf 1117002666804314152) (lf 2105537) (lf 2105537)) (node (lf 6241820701) (lf 105014501179430) (lf 6241820701) (lf 6241820701)) (node (lf 974943) (lf 107757508788236) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 1116971880478834704) (lf 1564827) (lf 1564827)) (node (lf 972888033719779464) (lf 927841584434233398) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693637) (lf 972886377539240006) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 828743702544842772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3514795) (lf 115454224498730) (lf 1335435)) (node (lf 133602945179827) (lf 136352327729216) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 8855446081551400173658) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 7453151213295266594824) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 14362632278) (lf 9002956965054864048184) (lf 5301739535)) (node (lf 11511308769138242388008) (lf 9150449837458353291292) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12691900407449987481672) (lf 122609103093772) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905641107641) (lf 945830695786921992) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870385950048390) (lf 927820693310341136) (lf 990902975944425546) (lf 963870385950048390)) (node (lf 109964384813188) (lf 1135030259721961512) (lf 109964384813188) (lf 109964384813188)) (node (lf 778327) (lf 882803389875388466) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 990902974870536204) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 105563585773596) (lf 15100813469) (lf 15100813469)) (node (lf 5436432453) (lf 9298086860234290741312) (lf 5436432453) (lf 5436432453)) (node (lf 16577781959) (lf 111063493083210) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 945837291111841812) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 9002893911361545863218) (lf 13221666949)) (node (lf 3825639445) (lf 138552290541646) (lf 3825639445) (lf 3825639445)) (node (lf 46734814781461) (lf 105012487356424) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 801715503818424328) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9346855575561) (lf 102265520603176) (lf 8117477227315245695044) (lf 9346855575561)) (node (lf 16845856923) (lf 8265105201110486532124) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139091) (lf 12818677772) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 81369229328396) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 8855247882485865283600) (lf 7248609360) (lf 1286173)) (node (lf 7896134315035445444742) (lf 7084387492795500675124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345441441) (lf 1004418177973239864) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249018049) (lf 118754235842572) (lf 17249018049) (lf 17249018049))) (node (node (lf 56628540137479) (lf 13825065000) (lf 56628540137479) (lf 56628540137479)) (node (lf 7315628101) (lf 8265069196502723313736) (lf 7315628101) (lf 7315628101)) (node (lf 108807751456828358694338600) (lf 134148203995216) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 9003001981259928535060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 7969939293626715226162) (lf 13355901063)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1004413776705437704) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 7305739390291907379208) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1135017068199903304) (lf 972885278631592004) (lf 12013707411)) (node (lf 532543) (lf 1080962874132037672) (lf 532543) (lf 532543)) (node (lf 6510321755) (lf 945837291984273428) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025498824900700) (lf 882803388063301644) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 990879889489084564) (lf 900799095949033488) (lf 1098999263142936668) (lf 990879889489084564)) (node (lf 57729796874309) (lf 927840484922605620) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1004421477313478724) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 747678909252026388) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241161) (lf 136351119769646) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 9298276015816687157320) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 122610042896472) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 7969876236634862157862) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 972868786225610790) (lf 155655)) (node (lf 1974447) (lf 105565599039546) (lf 1974447) (lf 1974447)) (node (lf 62127843385361) (lf 1117015860944044116) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132323209296) (lf 74772159496200) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 891813888269008952) (lf 1138699)) (node (lf 66524279136309) (lf 810733700471226396) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 105015306240012) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 9002902895471056437256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 98966516703378) (lf 123154966773776) (lf 108858899759174) (lf 98966516703378)) (node (lf 581699) (lf 1080977167783411752) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 122606687420454) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 107759119400972) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 9298122862643030704144) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 8855446061760190873654) (lf 6107553867) (lf 6107553867)) (node (lf 827461) (lf 108858631249990) (lf 827461) (lf 827461)) (node (lf 3195173) (lf 7748515297854340235284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3260771) (lf 134148203872298) (lf 872488965)) (node (lf 6863008549520194945170) (lf 117661166649416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 9150666047623862812768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 666607518621007880) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 16107462768) (lf 990893080339775544) (lf 5301985295)) (node (lf 105565532897460) (lf 8855337961075482624028) (lf 105565532897460) (lf 105565532897460)) (node (lf 136904298930377) (lf 115461539381260) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812229816) (lf 972852293551194120) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959644179) (lf 1080943082922639376) (lf 972892974139195472) (lf 3959644179)) (node (lf 1630279) (lf 819750795330633774) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 972875382422962226) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 115454224498700) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 1116998268757901376) (lf 6241738821) (lf 6241738821)) (node (lf 66528037642343) (lf 115455096930384) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 81371108868116) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 891810589734125618) (lf 2617319431)) (node (lf 12416622771) (lf 16107044948) (lf 12416622771) (lf 12416622771)) (node (lf 51133264076821) (lf 1004393985495842824) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676543674628493180980) (lf 74773770354696) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035389081661512728584) (lf 123156241842216) (lf 945863679390908484) (lf 10035389081661512728584)) (node (lf 1532085) (lf 9298140883638609985564) (lf 1532085) (lf 1532085)) (node (lf 138003542139035) (lf 134148203995148) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 81370839941132) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 837748701165731856) (lf 9002984000946279481426) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 7600923348458071916596) (lf 1646665) (lf 1646665)) (node (lf 1153045214564941984) (lf 891820491177246788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482761497348356702400) (lf 120953527566348) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 100617059360903) (lf 15033172008) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285802479684) (lf 1008916274136907848) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742795) (lf 990907373118521426) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 91266444771366) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 9002983983354093436978) (lf 22541129293829)) (node (lf 93696104730989123407757334) (lf 138555109113976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 945830694914506760) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 828737105206640648) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1008923977362178134) (lf 990899677409542212) (lf 12013756563)) (node (lf 1581247) (lf 900822184887795752) (lf 1581247) (lf 1581247)) (node (lf 68725718605909) (lf 105013293416468) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050869) (lf 97863783038988) (lf 17249050869) (lf 17249050869))) (node (node (lf 221207) (lf 9150485859658302554128) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 1008905279020630068) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 122608700686404) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 1098959680723828756) (lf 3293453) (lf 3293453))) (node (node (lf 57728185999369) (lf 105565196386356) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 1080977167783460942) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 120953527591004) (lf 16175194343) (lf 16175194343)) (node (lf 3457357) (lf 9002893904764476096550) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1098969576329019430) (lf 1106053)) (node (lf 131954281660560) (lf 136351925076026) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618231379) (lf 1135043453861691476) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 74773770108936) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 12080930868) (lf 909828287046959160) (lf 13624369291)) (node (lf 35737953542185) (lf 819740899725983772) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 107764957872140) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643491687329514818043960) (lf 909801898767892488) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237015) (lf 6641530507245635469328) (lf 972888576092667978) (lf 1237015)) (node (lf 1630403) (lf 123151745450024) (lf 1630403) (lf 1630403)) (node (lf 123160135155868) (lf 107764957872170) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056431) (lf 972886377069330444) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 9150593946049359642640) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 9298086856935755857978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944167) (lf 1099000917913403462) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 882786898073387028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 828760193340211250) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 136352864600136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 122606687084582) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306159701) (lf 6789149491433807593480) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892722831) (lf 85766403588124) (lf 891820483728162884) (lf 13892722831)) (node (lf 1531963) (lf 8265069172313467502620) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 118753631862796) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056315) (lf 74774039298056) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 8264925050528321617936) (lf 1098993765584617552) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095537232) (lf 122607492759602) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969249) (lf 7248412684) (lf 8657969249) (lf 8657969249))) (node (node (lf 160535408967720) (lf 136349911810076) (lf 160535408967720) (lf 160535408967720)) (node (lf 6241738765) (lf 8855419045659984740416) (lf 6241738765) (lf 6241738765)) (node (lf 62129454227497) (lf 120952655151184) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359031) (lf 945837292588253204) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79187223900077411688054791) (lf 3309941) (lf 909824988243640370) (lf 79187223900077411688054791)) (node (lf 16443154611) (lf 123159664394326) (lf 16443154611) (lf 16443154611)) (node (lf 64327672045637) (lf 1004403881100640264) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 7453286321284087955464) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170760) (lf 819754099167117364) (lf 107759387934788) (lf 87970662170760)) (node (lf 1581213) (lf 95663149137960) (lf 1581213) (lf 1581213)) (node (lf 138003407790235) (lf 1004400583371014164) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 828753594659684364) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164982626875768844) (lf 864770298930003984) (lf 1098993765584797778) (lf 10478164982626875768844)) (node (lf 40136939708425) (lf 8855301945472603127860) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 1004413780731969604) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 747678904822841364) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 98967723868206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465358) (lf 8265105225299742343240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 115461539594322) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 9002812839971183280166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 1098976173398786098) (lf 79791760605864921497911300)) (node (lf 101717107859607) (lf 85767544438812) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1004423672310235144) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 882780299124572168) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 85771570872336) (lf 1098986069003436100) (lf 46731190509587)) (node (lf 1581121) (lf 105558753935400) (lf 1581121) (lf 1581121)) (node (lf 68725718605853) (lf 1099000914557960212) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 101160438923276) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 8043708236831480463376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 8855446060660679245876) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 801722102901522452) (lf 3522833) (lf 3522833))) (node (node (lf 1342130966965346314) (lf 117659824472116) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 44535523123217) (lf 8855446074954330406990) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943791) (lf 7248609375) (lf 16040943791) (lf 16040943791)) (node (lf 3293521) (lf 7748542329347709157414) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 107757508788266) (lf 1138823)) (node (lf 11289920813158069854226) (lf 117660629778496) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102158438020456222141603906) (lf 9298140915524447191126) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 666607514460258312) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 12885450816) (lf 990893079265935416) (lf 9887580933094851559428)) (node (lf 11511056563710617616424) (lf 864776895999770652) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 103972048137830297584173128) (lf 108858027065356) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554745) (lf 74773770665992) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 8855139796094808195088) (lf 1098989367538090058) (lf 14429642899)) (node (lf 5704851525) (lf 1008923970718318632) (lf 5704851525) (lf 5704851525)) (node (lf 138553499295900) (lf 122609103093802) (lf 138553499295900) (lf 138553499295900)) (node (lf 2023615) (lf 1098987168514752524) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 10469310492) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 927847081992372288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798631) (lf 1004421477716131914) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 891794097328144404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 882803388868755506) (lf 4630683653)) (node (lf 64325255864371) (lf 119860592590926) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 122608834625599) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 8117315064743311228936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 891820485607211076) (lf 13892706439)) (node (lf 11585104751532957843482) (lf 981870486714220572) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104575551798932480008470554) (lf 122610311200780) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 828743699054886924) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 7600869285471334072336) (lf 1098997064119550032) (lf 12550627467)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471083827036192) (lf 1004411580903374904) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050865) (lf 115455700910092) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 12214255656) (lf 1368103) (lf 1368103)) (node (lf 5436383245) (lf 9150666030031676768320) (lf 5436383245) (lf 5436383245)) (node (lf 66527500509225) (lf 12818677840) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277113) (lf 972858890352525332) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 990889780731052082) (lf 13355786375)) (node (lf 134702591025301) (lf 123159932829786) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 891817738707189768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135043461982863540) (lf 801715507442368520) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422740499) (lf 1116994973108994106) (lf 945863680867319876) (lf 3422740499)) (node (lf 16980025501) (lf 864790088797028392) (lf 16980025501) (lf 16980025501)) (node (lf 9224371956933029609626) (lf 1004413777510744084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 91266444738572) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813397) (lf 8855301925681393827856) (lf 118754504409176) (lf 10805813397)) (node (lf 57730333745223) (lf 8043681235024925491252) (lf 57730333745223) (lf 57730333745223)) (node (lf 942147) (lf 945863686705791044) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 7748380189865518874644) (lf 3350935) (lf 3350935))) (node (node (lf 2751782921) (lf 11677630510) (lf 2751782921) (lf 2751782921)) (node (lf 131405532684431) (lf 8855446071655795523656) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 990910671653404760) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 828753598149492774) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 7748515317645549535288) (lf 110510650499207)) (node (lf 7010591510958326464662) (lf 1116978477548240924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 122604674187272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 882780300735184904) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 100065222246416) (lf 990900775847329862) (lf 10182981046450943836164)) (node (lf 1441222253865320480) (lf 927851479636181032) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8389402717) (lf 882796792805621798) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 101162317971468) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 963849490866536464) (lf 1564833) (lf 1564833)) (node (lf 119310502125705) (lf 864791189650931766) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 108864469598278) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 7231952420594004721684) (lf 3326229) (lf 3326229))) (node (node (lf 11142328850567594819598) (lf 138550545711156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223433) (lf 9298239990318203011150) (lf 6510223433) (lf 6510223433)) (node (lf 8855513644349823500462) (lf 134155384815724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293523) (lf 972868784883367974) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 945847188461338662) (lf 155653)) (node (lf 1071961176664227982) (lf 123157516910646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 1008926169741606996) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323242088) (lf 882780298318807048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 109960357789828) (lf 819744752043212816) (lf 9002893914660080746552) (lf 109960357789828)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 105014500835340) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 7969885227341442498568) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339626117) (lf 9664364560) (lf 972886378143219782) (lf 99516339626117)) (node (lf 12953526433) (lf 1135017065582231592) (lf 12953526433) (lf 12953526433)) (node (lf 68725718556701) (lf 122606687223846) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 945863679390810124) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 1134986279256752144) (lf 1826971) (lf 1826971)) (node (lf 118760746303624) (lf 1008906378532257846) (lf 118760746303624) (lf 118760746303624)) (node (lf 893029) (lf 1004421477447696454) (lf 893029) (lf 893029)) (node (lf 3359007) (lf 9002839851673342902292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3539297) (lf 118753162035242) (lf 1335443)) (node (lf 133603213615283) (lf 138551351017536) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 666607517010395144) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 14362894422) (lf 972878681561825336) (lf 5301723147)) (node (lf 136901614297269) (lf 9298023790048298139676) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509769) (lf 12818448396) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956054201) (lf 9002956938666584981512) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 79170474672144) (lf 111057923014730) (lf 1269787)) (node (lf 1026930679425286276) (lf 1117024657037197352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 111057654333452) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 109961632350236) (lf 15100813457) (lf 15100813457)) (node (lf 6241787979) (lf 981890277923520576) (lf 6241787979) (lf 6241787979)) (node (lf 16577781927) (lf 111057922941002) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 972858889278717972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3457393) (lf 7453376416366379712562) (lf 1105927)) (node (lf 7852204085) (lf 14362001492) (lf 7852204085) (lf 7852204085)) (node (lf 64327135158293) (lf 74773166129160) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389300) (lf 882780298319052808) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361882121) (lf 105564055535656) (lf 909834883848290372) (lf 44531361882121)) (node (lf 138001260109979) (lf 8855401011470265925660) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 7248535564) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 945837291111350284) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 9297969740255699828752) (lf 134148204068944) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 837768492375031860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564942040) (lf 972882535221231672) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 118754504278028) (lf 17248952545) (lf 17248952545))) (node (node (lf 10847144912193109426215) (lf 688168) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6241689613) (lf 8855365006862502707272) (lf 6241689613) (lf 6241689613)) (node (lf 108807751488355205487591464) (lf 134155384815696) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408193) (lf 81371109064724) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 945853785262669874) (lf 13356032135)) (node (lf 31339772796951) (lf 136354475212896) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151174) (lf 74773166686216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147507) (lf 828737103596027912) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 119857706909780) (lf 972885278900027460) (lf 14161191059)) (node (lf 516155) (lf 1135006070465789992) (lf 516155) (lf 516155)) (node (lf 68725987057755) (lf 1004418175557320724) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599029) (lf 97861903990796) (lf 16980599029) (lf 16980599029))) (node (node (lf 270363) (lf 8043681215233716191248) (lf 1098999263142969436) (lf 270363)) (node (lf 44535120437257) (lf 8265069185507607035956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 990899676537126980) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 9002758786880050085908) (lf 3326217) (lf 3326217))) (node (node (lf 3825541129) (lf 138550143057966) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092016033906830) (lf 963883575726997582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 1099000919121363032) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 8117450189224807006246) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3293529) (lf 990883184466690086) (lf 155659)) (node (lf 1581201) (lf 109963645616186) (lf 1581201) (lf 1581201)) (node (lf 62128917192721) (lf 1135030259721961556) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132188991568) (lf 945830694041518088) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 2885787659) (lf 10940022812) (lf 891813888537444408) (lf 2885787659)) (node (lf 35737953558569) (lf 8264952078723155656732) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 97862910623756) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943320) (lf 909801896888844296) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 98966046916740) (lf 131951059927056) (lf 1098987168515031110) (lf 98966046916740)) (node (lf 614467) (lf 1117005965339246632) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 105014501408806) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 107759387836428) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 8265123208911926280208) (lf 1564815) (lf 1564815)) (node (lf 7181295691) (lf 864793388674187322) (lf 7181295691) (lf 7181295691)) (node (lf 16443547845) (lf 108864469827654) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 115455969345578) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 119860189937736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 9298240000213807661152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 666607518889443336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 16644333688) (lf 101162318364728) (lf 9731956875)) (node (lf 1116998273120780468) (lf 9150485866255372320796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570696) (lf 115455096930316) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521802424) (lf 9002983960264349253640) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6107389979) (lf 6862972500923845558288) (lf 990907372917112912) (lf 6107389979)) (node (lf 56630687883271) (lf 7084387489496965791790) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 118753162035212) (lf 8658034801) (lf 8658034801))) (node (node (lf 1466531) (lf 119857237147676) (lf 1466531) (lf 1466531)) (node (lf 7315480645) (lf 8265105220901695832128) (lf 7315480645) (lf 7315480645)) (node (lf 66527500755017) (lf 122609640030288) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277107) (lf 1098959680724140052) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 9002902918560800620594) (lf 4764803079)) (node (lf 101716973740181) (lf 16643981396) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 105012487602184) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187076642734132) (lf 1098953083654062088) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035389081661512712200) (lf 131952334995496) (lf 972885277557784644) (lf 10035389081661512712200)) (node (lf 1532061) (lf 8855446047466539712540) (lf 1532061) (lf 1532061)) (node (lf 138003407855819) (lf 134155384815628) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 81371108376588) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875818004) (lf 8855274904083629555728) (lf 990907373990936658) (lf 10478164982626875818004)) (node (lf 44535120453701) (lf 864790090139303988) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564909216) (lf 891820484734795844) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 7248609292) (lf 3162371) (lf 3162371))) (node (node (lf 127005875364007) (lf 16107044904) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285802479628) (lf 1080973869248577608) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315742763) (lf 1004423677276291154) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 801731998506172454) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 990889781804892210) (lf 40134926016521)) (node (lf 101717107957927) (lf 810733698323644444) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 1004418174752014344) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 828737105475076104) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 1008926174237950042) (lf 9003002007648207601732) (lf 14161240211)) (node (lf 1564859) (lf 102260219002920) (lf 1564859) (lf 1564859)) (node (lf 51133398294557) (lf 81370840555540) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 1098976173398310924) (lf 17249050845) (lf 17249050845))) (node (node (lf 221199) (lf 9298059812248247402512) (lf 221199) (lf 221199)) (node (lf 57730333810761) (lf 1080962874132299828) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 107764958199876) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 6789203541226405904404) (lf 3375377) (lf 3375377))) (node (node (lf 10920940896786378440712) (lf 109963242962996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436465169) (lf 1117005965339295822) (lf 5436465169) (lf 5436465169)) (node (lf 16175194319) (lf 122610311331932) (lf 16175194319) (lf 16175194319)) (node (lf 3359055) (lf 891803991053746214) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1098976173398310954) (lf 1138821)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 63227757764691) (lf 8265123247394833252438) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679219) (lf 74774038544392) (lf 7852679219) (lf 7852679219))) (node (node (lf 111061010333835) (lf 12215148598) (lf 9002920936257845018680) (lf 111061010333835)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 107758515421196) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 945830694042075144) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659591) (lf 6862891436130552741904) (lf 990902974870585418) (lf 5838659591)) (node (lf 1663171) (lf 131948912214056) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520860) (lf 107758515421226) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 990900775847247884) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 9298167898639304491024) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 900825484228100160) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986815079) (lf 111057050402890) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 9002893894868871446548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3260777) (lf 828760194950823986) (lf 106501)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 105015306608690) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 810737553593761820) (lf 7969885260326791331908) (lf 11745222795)) (node (lf 32439015923739) (lf 8855364982673246896156) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007624) (lf 122610042732556) (lf 136354476007624) (lf 136354476007624)) (node (lf 8389615731) (lf 1098953083654569992) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 6862999522521609830416) (lf 990910671452045392) (lf 14698127515)) (node (lf 118211393167559) (lf 8265069182209072152622) (lf 118211393167559) (lf 118211393167559)) (node (lf 106389051217826615441096736) (lf 1099000916571226162) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969217) (lf 134148203872268) (lf 8657969217) (lf 8657969217))) (node (node (lf 160535408869380) (lf 138548935098396) (lf 160535408869380) (lf 160535408869380)) (node (lf 7315480589) (lf 9150566950839874437184) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642313) (lf 122610311200848) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 945837292856688660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9002920932959310135346) (lf 9597689991)) (node (lf 134702322573461) (lf 131955757547606) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 882810539452432392) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028021) (lf 801715505831755784) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 864790095440904244) (lf 1098986069003206724) (lf 1204243)) (node (lf 2072769) (lf 1008901980485435432) (lf 2072769) (lf 2072769)) (node (lf 9224371956933029675210) (lf 882810540257738772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 882796790993436684) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361557) (lf 7896071233846752313360) (lf 1098993765584830546) (lf 10537361557)) (node (lf 48933703852103) (lf 9298023803242437673012) (lf 48933703852103) (lf 48933703852103)) (node (lf 942183) (lf 107757508788287) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 6567788569145960087572) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 105564793733166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 8265123239698251857992) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930667) (lf 115455969452114) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 7231952430489609371686) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 7305793459875714990136) (lf 9740205152082650513412)) (node (lf 135802102669479) (lf 963856087935942684) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 74773770788872) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 7748515291257270468616) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801122323) (lf 9664004112) (lf 909835981749305414) (lf 46732801122323)) (node (lf 1441187619047669792) (lf 963875879145439272) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6510321749) (lf 122606686912550) (lf 6510321749) (lf 6510321749)) (node (lf 1056887) (lf 972878680487821324) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 8265069165716397735952) (lf 1319067) (lf 1319067)) (node (lf 99135754527527676485861384) (lf 9298167918430513791028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 1099000917779185732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 7969795161945964691476) (lf 3178773) (lf 3178773))) (node (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 9150593980134220103758) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 14966161512) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 909818391173873702) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 107759119401002) (lf 1204359)) (node (lf 11289920815357093109778) (lf 119859653066816) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102157552558725185994768402) (lf 8855446079352376918102) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 6567707497755597504520) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 13423108168) (lf 101162049732664) (lf 1140973579)) (node (lf 94300641436780481776877608) (lf 8043645193033766928412) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 12691792317210438565960) (lf 122608834625548) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775325369) (lf 74774039101448) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159239) (lf 810727101253877776) (lf 945866979670638666) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 1117010363385823272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 14966161450) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 111056043720716) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 95667980976156) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 8265069192104676802624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 9002902902068126203924) (lf 3424553) (lf 3424553)))) (node (node (node (lf 565253) (lf 3285391) (lf 7748515314347014651954) (lf 565253)) (node (lf 3557187605) (lf 123159127523406) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045651) (lf 115461539487826) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 747672311913824264) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892968591) (lf 1008895937198424092) (lf 9002902928456405270596) (lf 13892968591)) (node (lf 94905178124557991190806554) (lf 1008892084881096732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 12818645004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 882786895388639244) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 810727103401459728) (lf 120953259130960) (lf 14698111115)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345474265) (lf 1004413779926663224) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050849) (lf 115455969345548) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239724216359) (lf 12482723880) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628113) (lf 9298239982621621616704) (lf 7315628113) (lf 7315628113)) (node (lf 108807751488355205487820872) (lf 7248535632) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 972858890620960788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 97863514849330) (lf 11208351879)) (node (lf 16443154581) (lf 131956025983066) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 891787499385962504) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498612) (lf 801715507710803976) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570453523) (lf 109962102210632) (lf 945863681135755332) (lf 5570453523)) (node (lf 2072733) (lf 900818886352863272) (lf 2072733) (lf 2072733)) (node (lf 9224371956382669815962) (lf 105013293219860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 91266713174028) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506840682645) (lf 9150449830861283524624) (lf 1098997064119681112) (lf 121506840682645)) (node (lf 48933166964745) (lf 8265042163909842763828) (lf 48933166964745) (lf 48933166964745)) (node (lf 13060808272824844976194) (lf 945863680263340100) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408135) (lf 7969741118750436147220) (lf 3408135) (lf 3408135))) (node (node (lf 7046766631) (lf 117659421818926) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 9150593976835685220424) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1957999) (lf 1004423677678944344) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 9002839861568947552294) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 7969876246530466807864) (lf 110510650499205)) (node (lf 9076653869361651925158) (lf 1134992876326158364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1099000913752653832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 882780301003620360) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645553156114) (lf 102264245534736) (lf 108858631127110) (lf 10182981059645553156114)) (node (lf 1581241) (lf 109956800512040) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 1004410480183771174) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 1098979471933243404) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 981863889644453904) (lf 1826977) (lf 1826977)) (node (lf 119310502109321) (lf 9298023804341949300790) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258181) (lf 108858027147334) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 828743700665794580) (lf 3391773) (lf 3391773))) (node (node (lf 11745419407) (lf 105565330604086) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 981902372551442516) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 666607512983797768) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 990883183661285414) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 9002956955159259398182) (lf 548869)) (node (lf 1581231) (lf 131953610063926) (lf 1581231) (lf 1581231)) (node (lf 62128917192777) (lf 1135026961187029076) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 891787497707765768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 109960827576454) (lf 89619862028304) (lf 891813886658396216) (lf 109960827576454)) (node (lf 35737953558581) (lf 7084360458003596869660) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 122606686879756) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077753) (lf 891787499989942280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810733704834072708) (lf 117657408552976) (lf 9002983994349209714758) (lf 810733704834072708)) (node (lf 17248559265) (lf 113255335444520) (lf 17248559265) (lf 17248559265)) (node (lf 8389369885) (lf 1004418176765280294) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 972885277557686284) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 8265105194513416765456) (lf 1237135) (lf 1237135)) (node (lf 118760746287240) (lf 1116992771199762486) (lf 118760746287240) (lf 118760746287240)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 7453367392674450538516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 120952453726250) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 113263120072776) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 9298167939321234718810) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 7748299118475156291592) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 14630469699) (lf 972878681830260792) (lf 3154239495)) (node (lf 136902151184567) (lf 900805693018800156) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 6375997452) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315284696) (lf 8117540244724680163336) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959660571) (lf 963849490866176016) (lf 1098989367538286666) (lf 3959660571)) (node (lf 1026930679425286276) (lf 1135043453861691432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1843423) (lf 891817741525762098) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 111057922768908) (lf 8658067569) (lf 8658067569))) (node (node (lf 15101075617) (lf 113260167282716) (lf 15101075617) (lf 15101075617)) (node (lf 7315529803) (lf 1008911876090396736) (lf 7315529803) (lf 7315529803)) (node (lf 15503777959) (lf 122609103372362) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 990873288056635412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 891810588123512882) (lf 1006706695)) (node (lf 64325255864341) (lf 14630469716) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076869) (lf 122604673400840) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187077582258228) (lf 74772159741960) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10035389073414974177288) (lf 105557613084712) (lf 909834884116725828) (lf 10035389073414974177288)) (node (lf 1126004372998078618) (lf 9298122869240100470812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003542139083) (lf 14966161420) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 972858889278226444) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 7084369458605781860368) (lf 134148204101712) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 8264979113515059462196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764448) (lf 1004421476508172344) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 1098997064119549964) (lf 17248952513) (lf 17248952513))) (node (node (lf 10847144907794660253702) (lf 14362001448) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315431437) (lf 9150512912042392404040) (lf 7315431437) (lf 7315431437)) (node (lf 108807751488355205353373736) (lf 972892974609006674) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440961) (lf 1098959680724336660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3219847) (lf 8117540267814424346674) (lf 1122313)) (node (lf 65424633258023) (lf 138553498501216) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 122604673957896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 7969822176946659196936) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 123156241842260) (lf 9002983993249698086980) (lf 12013723795)) (node (lf 516151) (lf 100061195714600) (lf 516151) (lf 516151)) (node (lf 53332555816989) (lf 972858889748545556) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599005) (lf 990889780730806284) (lf 16980599005) (lf 16980599005))) (node (node (lf 270351) (lf 8265042144118633463824) (lf 134148204101736) (lf 270351)) (node (lf 57730333745221) (lf 8855364995867386429492) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 107764958167108) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 801722100888190996) (lf 3178765) (lf 3178765))) (node (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 5436465225) (lf 981897974504915022) (lf 5436465225) (lf 5436465225)) (node (lf 7449731119) (lf 120953259155548) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 882796793409601574) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 91266713714726) (lf 548883)) (node (lf 1974465) (lf 12482936890) (lf 1974465) (lf 1974465)) (node (lf 101553901350691461298454544) (lf 1117024657037197396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17181843694) (lf 972852292208394248) (lf 17181843694) (lf 17181843694))) (node (node (lf 5033271307) (lf 1335336) (lf 9002902921859335503928) (lf 5033271307)) (node (lf 66524816023607) (lf 9297969746852769595420) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 105015708942348) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 7748542312855034740744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810733704834072708) (lf 136349106503696) (lf 1098987168515063878) (lf 810733704834072708)) (node (lf 680003) (lf 117653516222504) (lf 680003) (lf 680003)) (node (lf 139103322218653) (lf 122606687453222) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 1098986069003108364) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 8855419019271705673744) (lf 1826959) (lf 1826959)) (node (lf 58829174300683) (lf 8855301948771138011194) (lf 58829174300683) (lf 58829174300683)) (node (lf 16376438980) (lf 108858899685446) (lf 16376438980) (lf 16376438980)) (node (lf 3260709) (lf 8117450179329202356244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 73733) (lf 3342691) (lf 134148204068906) (lf 73733)) (node (lf 8929043885775664726162) (lf 123158724870216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 9298276037806919712880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 9002677715489687502856) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 16912769148) (lf 1098979471933636664) (lf 9731956871)) (node (lf 136352328261814) (lf 9298059818845317169180) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866687688) (lf 122609640030220) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153058410315055288) (lf 990866691792273416) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361555) (lf 7084333429808762830864) (lf 115455700910160) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 8855301942174068244526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843297) (lf 105015306682418) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 120952453726220) (lf 8658034785) (lf 8658034785))) (node (node (lf 3557105669) (lf 123155772080156) (lf 3557105669) (lf 3557105669)) (node (lf 5033730061) (lf 8855401031261475225664) (lf 5033730061) (lf 5033730061)) (node (lf 66527500754985) (lf 118753631862864) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309875) (lf 7969939277134040809492) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 909824986633027634) (lf 2617434119)) (node (lf 134702591025331) (lf 16912449620) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 860285394489851912) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028083) (lf 7231925392399170682888) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 138549404860456) (lf 990899676335702084) (lf 9731956873)) (node (lf 2072763) (lf 9150666010240467468316) (lf 2072763) (lf 2072763)) (node (lf 120410684874907) (lf 1004393986301149204) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1098959680723648524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875817996) (lf 7379562399781945344016) (lf 9003002015344788996178) (lf 10478164982626875817996)) (node (lf 48933166964805) (lf 8043645206227906461748) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 134148204068876) (lf 3187075) (lf 3187075))) (node (node (lf 819750800901554310) (lf 16643981352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1117002666804412488) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 115461539561554) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 8117369124431514189862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 97863783481394) (lf 9740061023700435124228)) (node (lf 101717107957911) (lf 864776894657396764) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 972852292678778888) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 7305793433487435923464) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 1080983768276009050) (lf 107759388131396) (lf 14161436819)) (node (lf 1564855) (lf 1008908577555300392) (lf 1564855) (lf 1564855)) (node (lf 8389369947) (lf 81371108990996) (lf 8389369947) (lf 8389369947)) (node (lf 16980549853) (lf 882806686598234124) (lf 16980549853) (lf 16980549853))) (node (node (lf 778267) (lf 927820693713305616) (lf 778267) (lf 778267)) (node (lf 48933703852041) (lf 1135006070466052148) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 107759388057668) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 7231925398996240449556) (lf 3457297) (lf 3457297))) (node (node (lf 32438747488267) (lf 113261777895476) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412361) (lf 8265123242996786741326) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194287) (lf 1099000919389798492) (lf 16175194287) (lf 16175194287)) (node (lf 3408207) (lf 891803992664358950) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 882806686598234154) (lf 1204357)) (node (lf 32439284441139) (lf 113262583201856) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 8855419057754612645974) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 1098953083653816328) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957195) (lf 12483584058) (lf 945857082321141816) (lf 1140957195)) (node (lf 66524279119913) (lf 7379562406379015110684) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 122608700391436) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955257345633878072) (lf 972852292208951304) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838921751) (lf 7084252365015470014480) (lf 111057654382666) (lf 5838921751)) (node (lf 1728707) (lf 136347495596072) (lf 1728707) (lf 1728707)) (node (lf 1135030266232520860) (lf 122608700391466) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 108858631045132) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 9150666003643397701648) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 8043681241621995257920) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 122609103142986) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 891794095449096212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 828760195219259442) (lf 4630618117)) (node (lf 3825639475) (lf 13825114190) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610195) (lf 105015709261880) (lf 64327403610195) (lf 64327403610195)) (node (lf 64329148440629) (lf 747672310303211528) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 8117459212916736180292) (lf 13892706443)) (node (lf 67623924949035) (lf 9298086840443081441308) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 120959097602060) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1098953083654602760) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 7084360451406527102992) (lf 118754235842640) (lf 12550627475)) (node (lf 127007486189767) (lf 9298086850338686091310) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194929471084095537184) (lf 882810542673657912) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 972892974139195404) (lf 8657838145) (lf 8657838145))) (node (node (lf 1315106070263562244) (lf 11677319208) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 6241787973) (lf 8855446067257749012544) (lf 6241787973) (lf 6241787973)) (node (lf 66528037642281) (lf 12818645072) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 9002956945263654748180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 945853783786258482) (lf 10134560903)) (node (lf 12416622741) (lf 136353804124246) (lf 12416622741) (lf 12416622741)) (node (lf 64327672045589) (lf 882780300131205128) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205941) (lf 7748434226463977652232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 1080963977066709046) (lf 7969939303522319876164) (lf 3422724115)) (node (lf 1482909) (lf 819754091852234792) (lf 1482909) (lf 1482909)) (node (lf 8191345281055680184474) (lf 1004410478975811604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 91264834125836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 8043645186436697161744) (lf 990910672257384536) (lf 121506572230805)) (node (lf 57729796874311) (lf 7600959377255090946100) (lf 57729796874311) (lf 57729796874311)) (node (lf 843843) (lf 107758515519556) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707295297670) (lf 109962840309806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 8855419050058031251528) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194667) (lf 122609640243282) (lf 7584194667) (lf 7584194667)) (node (lf 3293509) (lf 828753596270444582) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152083120300038) (lf 3359103) (lf 7453367412465659838520) (lf 9740205152083120300038)) (node (lf 100617327796375) (lf 1008892084880736284) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 105012488142856) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 7969876220142187741192) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 95667175669776) (lf 945864778902536262) (lf 46732801187861)) (node (lf 1441222253865320504) (lf 1008911876090232872) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68725987057749) (lf 1004400584578973734) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 990893079265738764) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 8855364976076177129488) (lf 1319063) (lf 1319063)) (node (lf 119310502125765) (lf 9298239976024551850036) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 801722104512135188) (lf 3277077) (lf 3277077))) (node (node (lf 25841409253391) (lf 131953475846196) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 9298167932724164952142) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 134153237332072) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 9002920926362240368678) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 108857020432426) (lf 1335431)) (node (lf 102816619602099) (lf 123158187999296) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 9298167937122211463254) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 6789068426640514777096) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 13825761358) (lf 101162318168120) (lf 1140973575)) (node (lf 11511308769138242404404) (lf 8265006121918684200988) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12691900407449987498068) (lf 111063492804620) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956283609) (lf 1098953083654373384) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642887) (lf 864770297587630096) (lf 8117540281008563880010) (lf 14429642887)) (node (lf 125907571875973) (lf 1080987063388209192) (lf 125907571875973) (lf 125907571875973)) (node (lf 794719) (lf 1004403883919212594) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 945866977925742604) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 98966515908636) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 8855365002464456196160) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 111057654505546) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 909808493958610964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 882803390479368242) (lf 10000343173)) (node (lf 7852171315) (lf 131955220676686) (lf 7852171315) (lf 7852171315)) (node (lf 51132995624981) (lf 12818645087) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 747672312182259720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842263877932630150) (lf 1116982328255512604) (lf 909834882237677636) (lf 7600842263877932630150)) (node (lf 12550824091) (lf 1080949679992766492) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825608357357895706) (lf 6980100108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 891794094777597964) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 8043591143241168617488) (lf 120953527566416) (lf 14698373275)) (node (lf 118211393151111) (lf 9150666020136072118318) (lf 118211393151111) (lf 118211393151111)) (node (lf 123709890961569) (lf 101161445752888) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018097) (lf 1098993765584617484) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724199943) (lf 12885426216) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241787917) (lf 9298276011418640646208) (lf 6241787917) (lf 6241787917)) (node (lf 108807751488355205487820840) (lf 14966161488) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391803) (lf 9002983966861419020308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 97863783284786) (lf 13355835527)) (node (lf 1098979476296319124) (lf 136354072559706) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726248130400518164) (lf 1004411577682149384) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 9002812823478508863496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 981894680869027912) (lf 9002956971651933814852) (lf 10134659219)) (node (lf 1135012671697354908) (lf 98961684070440) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1810525) (lf 81370236452884) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 1098969576328445964) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14832378013) (lf 9298023783451228373008) (lf 1098997064119713880) (lf 14832378013)) (node (lf 57729259986953) (lf 8855337974269622157364) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1004418178778546244) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 8117315071340380995604) (lf 3178761) (lf 3178761))) (node (node (lf 31338833174537) (lf 123156980039726) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 9298167929425630068808) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211051) (lf 118754235899992) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 882796791798988838) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 8117450199120411656248) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 6641611578635998052380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 105013292728332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 9002893888271801679880) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645083369476) (lf 105562780467216) (lf 108858899562566) (lf 10182981059645083369476)) (node (lf 17248559289) (lf 1008916274136809512) (lf 17248559289) (lf 17248559289)) (node (lf 68725987057693) (lf 1004411579695415334) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 891820483057057804) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 1008885487811330064) (lf 1269911) (lf 1269911)) (node (lf 118760746303684) (lf 900819986669961270) (lf 118760746303684) (lf 118760746303684)) (node (lf 860261) (lf 122608834707526) (lf 860261) (lf 860261)) (node (lf 3473693) (lf 7748461254658811691028) (lf 3473693) (lf 3473693))) (node (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 1008923970718318676) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946281) (lf 747672307484426248) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424597) (lf 91266445082662) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 972868785957175334) (lf 90119)) (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (node (lf 53331750363153) (lf 1080987063388209236) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323242064) (lf 909801896485683208) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 109960827576452) (lf 107212048072720) (lf 7969885253729721565240) (lf 109960827576452)) (node (lf 31339772813353) (lf 7379508363183486566428) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 12818137100) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 891787500258377736) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85771907383428) (lf 119856431841296) (lf 990900776921169990) (lf 85771907383428)) (node (lf 565315) (lf 1008919572671741992) (lf 565315) (lf 565315)) (node (lf 139103322218715) (lf 1004421475300212774) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 990899676335603724) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 8855401004873196158992) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1135007169977679926) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 108864469794886) (lf 958565) (lf 958565)) (node (lf 3178789) (lf 882786896194338836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3195235) (lf 6979977258) (lf 1089541)) (node (lf 133603213631667) (lf 13422461000) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 9150666044325327929434) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 7969660047360073564168) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 15033720928) (lf 990893080071340088) (lf 5301723143)) (node (lf 136902151184565) (lf 8265042150715703230492) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043081) (lf 14965932044) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284664) (lf 972852293282758664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107144219) (lf 1008885487810969616) (lf 1098989367538319434) (lf 6107144219)) (node (lf 125357547602052) (lf 810743596075876398) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827035) (lf 1004411580500721714) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 1098989367538040844) (lf 8658067553) (lf 8658067553))) (node (node (lf 1008911880453062800) (lf 10469670940) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436432397) (lf 1080969471202066496) (lf 5436432397) (lf 5436432397)) (node (lf 1108016365720617126) (lf 1099000918181838922) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162419) (lf 81370840432660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 8117459203021131530290) (lf 1543577607)) (node (lf 7852171285) (lf 15033172052) (lf 7852171285) (lf 7852171285)) (node (lf 64327672078421) (lf 1004384089891045384) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434528969722038816768052) (lf 972852292208640008) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035389081661512728588) (lf 10939433000) (lf 9002920942854914785348) (lf 10035389081661512728588)) (node (lf 1581243) (lf 8265123215508996046876) (lf 1581243) (lf 1581243)) (node (lf 121510733373595) (lf 134153237331980) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 990873288056143884) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 7084387473004291375120) (lf 972892975481421906) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 7379562419573154644020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005191840) (lf 122607895412792) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 120953259130892) (lf 17248821441) (lf 17248821441))) (node (node (lf 10847144912192706764806) (lf 14630469672) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7315628045) (lf 963880277192114248) (lf 7315628045) (lf 7315628045)) (node (lf 1925227) (lf 1004421478253002834) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 1098959680724369428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293831) (lf 3375485) (lf 972875383295377458) (lf 22541129293831)) (node (lf 93696104730989123407855638) (lf 136355548954736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 945860934235734024) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 8117396129536604045320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1008923975214694486) (lf 990899677141106756) (lf 14161207443)) (node (lf 516143) (lf 864793387331960872) (lf 516143) (lf 516143)) (node (lf 6241869909) (lf 990873288258060308) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719069) (lf 97863514603532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 8855337954478412857360) (lf 778273) (lf 778273)) (node (lf 48933166948361) (lf 981883680853753908) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 107759119622212) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 81369229508628) (lf 3244301) (lf 3244301))) (node (node (lf 7046766601) (lf 102266661453876) (lf 7046766601) (lf 7046766601)) (node (lf 6510223439) (lf 1008919572671791182) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 120959097733212) (lf 16175194347) (lf 16175194347)) (node (lf 3391821) (lf 882796793678037030) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359067) (lf 1098969576328986662) (lf 9518817189505810874372)) (node (lf 1974417) (lf 123157785346106) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 1135039055815114836) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 990866690986311688) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 11678277678) (lf 909828285167910968) (lf 13624270987)) (node (lf 66524279136297) (lf 7084369465202851627036) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 122607894986764) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 909801898499457032) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 98966516703364) (lf 138548129792016) (lf 945866977925791818) (lf 98966516703364)) (node (lf 1614019) (lf 119852807913512) (lf 1614019) (lf 1614019)) (node (lf 138553499295962) (lf 1099000915765919782) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 108857020432396) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 8855446040869469945872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979607051) (lf 9150449853951027707962) (lf 58829979607051) (lf 58829979607051)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 882786897804951572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 134148204101674) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 131954818023496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 12818571276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 747672307753074696) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745239183) (lf 89620666974236) (lf 1098979471933669432) (lf 11745239183)) (node (lf 136352328261812) (lf 927827290783072284) (lf 136352328261812) (lf 136352328261812)) (node (lf 136354476007638) (lf 118760074313740) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410180837560) (lf 990866692060708872) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10537361547) (lf 7600842263873569800208) (lf 115455969345616) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 9150449847353957941294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800657) (lf 97863783407666) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034753) (lf 6979977228) (lf 8658034753) (lf 8658034753))) (node (node (lf 160532187643908) (lf 131951865233436) (lf 160532187643908) (lf 160532187643908)) (node (lf 7315628107) (lf 9150548936441364922432) (lf 7315628107) (lf 7315628107)) (node (lf 57731273269289) (lf 122610042732624) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326259) (lf 8117513229723985657876) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 7969903264829696196658) (lf 4765048839)) (node (lf 12148170901) (lf 119861129461846) (lf 12148170901) (lf 12148170901)) (node (lf 64327403610133) (lf 1004400582565707784) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320629) (lf 7305712368694143107080) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805715081) (lf 138546787147816) (lf 107759119499332) (lf 10805715081)) (node (lf 1581237) (lf 900815587817930792) (lf 1581237) (lf 1581237)) (node (lf 138003407855771) (lf 122605478952980) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 801731996492808204) (lf 2072701) (lf 2072701))) (node (node (lf 10478164980977407000588) (lf 7600923328666862616592) (lf 115455969525842) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 909834883244310596) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 134148204101644) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981531652258) (lf 16912449576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523139655) (lf 1135017065582329928) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 115455701016658) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 801732000385220646) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 1098976173398753330) (lf 9740205138888510980100)) (node (lf 135802102669491) (lf 900805692213231644) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 990896930509520904) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 7453367386077380771848) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1080987066810892384) (lf 1098986069003403332) (lf 1220629)) (node (lf 1564847) (lf 900825483422728232) (lf 1564847) (lf 1564847)) (node (lf 6241869853) (lf 122605479493652) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 909828284765110284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 7896134284241535614992) (lf 188431) (lf 188431)) (node (lf 57729796874249) (lf 8265123228703135580212) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 122608700719172) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 7305712375291212873748) (lf 3490065) (lf 3490065))) (node (node (lf 1342130966160039946) (lf 12080283700) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62127843434569) (lf 8855419053356566134862) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 12818677864) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 9002902911963730853926) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 101162049536042) (lf 1335429)) (node (lf 11289668611578937106450) (lf 12885590080) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 63227757748243) (lf 9150566962934502342742) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 6124985639985762959368) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946296333) (lf 12886237248) (lf 972878680488017976) (lf 1946296333)) (node (lf 66524816023593) (lf 7600923335263932383260) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769417) (lf 108864469516300) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554777) (lf 990866690986868744) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159251) (lf 702640712344371216) (lf 111057922818122) (lf 12282159251)) (node (lf 1613893) (lf 138546787287080) (lf 1613893) (lf 1613893)) (node (lf 138553297944732) (lf 122608834625578) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 108858899480588) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 9298239956233342550032) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 8265042170506912530496) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 7969885233938512265236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3342697) (lf 7305793456577180106802) (lf 172037)) (node (lf 31339638579221) (lf 117661569302606) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 107764958093380) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 7969741112153366380552) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 89620667334684) (lf 891820485338775620) (lf 11745222791)) (node (lf 11585104751532957909018) (lf 963856087936303132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398278219) (lf 120952655151116) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 747678904554258444) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 7379508356586416799760) (lf 118754504278096) (lf 14698111123)) (node (lf 113812943986823) (lf 1008901980485746734) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194929471084095471648) (lf 1004410481391730744) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 990907372917112844) (lf 17249050873) (lf 17249050873))) (node (node (lf 160535408967684) (lf 12080021544) (lf 160535408967684) (lf 160535408967684)) (node (lf 7315529797) (lf 9150593972437638709312) (lf 7315529797) (lf 7315529797)) (node (lf 62129453998121) (lf 6980100176) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211577) (lf 8117540251321749930004) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 972875381953134642) (lf 11208302727)) (node (lf 16443187381) (lf 138552827412566) (lf 16443187381) (lf 16443187381)) (node (lf 64327135043605) (lf 1004410478170505224) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 8117369107938839773192) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 8117513256112264724548) (lf 5570207763)) (node (lf 2072757) (lf 837768490630152232) (lf 2072757) (lf 2072757)) (node (lf 9224371956933029675162) (lf 1004411578487455764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 972868784883023884) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345243) (lf 8265006115321614434320) (lf 990910672525819992) (lf 14832345243)) (node (lf 44535120453641) (lf 900818887158333492) (lf 44535120453641) (lf 44535120453641)) (node (lf 942187) (lf 122608700489796) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 747678907372978196) (lf 3326211) (lf 3326211))) (node (node (lf 3825541159) (lf 113261375242286) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717199) (lf 9150566955237920948296) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 1099000918718709842) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 828753597881057318) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083120300036) (lf 3383707) (lf 882806687403638840) (lf 9740205152083120300036)) (node (lf 135801968418983) (lf 1080949679992406044) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 74774039224328) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 8117450172732132589576) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 98965710602256) (lf 972886377069412422) (lf 10182836931262867980292)) (node (lf 11806492703664705568800) (lf 1135012667535654952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 53332555767837) (lf 1004403883113906214) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 101162049536012) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 837769591886659638) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 801722104780570644) (lf 3293461) (lf 3293461))) (node (node (lf 61026049810471) (lf 136351522422836) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 9150666037728258162766) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 134148204101727) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 945847186716491814) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1098987168514752554) (lf 1204363)) (node (lf 100617462112403) (lf 131954281152576) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 9298239994716249522262) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 7231790284410349322248) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 1335380) (lf 1098979471933440056) (lf 3154255887)) (node (lf 11511308765289750364200) (lf 8855301932278463594524) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900403601495457864) (lf 111057050353676) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956283577) (lf 945830695518486536) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 900799095143464976) (lf 972888577434910794) (lf 14429905047)) (node (lf 125357748953282) (lf 1117015860944044072) (lf 125357748953282) (lf 125357748953282)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 972888576092618764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 100066027552796) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 9150512907644345892928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 122609103339594) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 909808495837659156) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 882803390747803698) (lf 13221568645)) (node (lf 64324987412501) (lf 136353267253326) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 12818677855) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 9002758780282980319240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 98966985670696) (lf 7969903274725300846660) (lf 1187857)) (node (lf 16845856947) (lf 1134992876326518812) (lf 16845856947) (lf 16845856947)) (node (lf 121510733439179) (lf 14966128652) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 909808493555515404) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 8264952072126085890064) (lf 1098999263142838352) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 819754093865517108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 141302345474209) (lf 122607895183416) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249018081) (lf 990910671452045324) (lf 17249018081) (lf 17249018081))) (node (node (lf 56628003266567) (lf 13422362664) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315529741) (lf 927851480038883400) (lf 7315529741) (lf 7315529741)) (node (lf 108807456308923179341512744) (lf 134153237332048) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 990873289130475540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 1098976173398556722) (lf 11208417415)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 909832137216704520) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 7231952413996934955016) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10403094675) (lf 1008916278633300040) (lf 8117540277710028996676) (lf 10403094675)) (node (lf 1564735) (lf 1008905279020367912) (lf 1564735) (lf 1564735)) (node (lf 53332555817045) (lf 122605479264276) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675347548) (lf 5369053196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832345237) (lf 7600959357463881646096) (lf 120953527664732) (lf 14832345237)) (node (lf 48933703852101) (lf 9298059832039456702516) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 972885278027612228) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 747678908983590932) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999399) (lf 131953073193006) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 9150666034429723279432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211047) (lf 118754504335448) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 7748515307749944885286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900799099506311300) (lf 10939924496) (lf 882806689014251576) (lf 900799099506311300)) (node (lf 9076653869361651826838) (lf 6862972507520915324956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 81370235961356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 891787498379329544) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371454885892) (lf 109960827043856) (lf 1098987168514834502) (lf 83418980840616371454885892)) (node (lf 1581217) (lf 1080973869248479272) (lf 1581217) (lf 1581217)) (node (lf 8389369941) (lf 1004413778718703654) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 909834881834975244) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 1080943082922999824) (lf 1269903) (lf 1269903)) (node (lf 110514207752328) (lf 8265042165009354391606) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 828743702276407316) (lf 3490077) (lf 3490077))) (node (node (lf 16040452239) (lf 12214501430) (lf 16040452239) (lf 16040452239)) (node (lf 7584096337) (lf 1080981565829988436) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186217) (lf 801715503818178568) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490133) (lf 91266713518118) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p32715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8be0d5822e868f0c441a3434386220d0a19fc311067d0d06188834087370c4c1cd439d86260e72216c315085911e6294847888f714a423d45478a4a151a26dc52709b5135e29384d689ab149c26a44d98a4e13622a2c5250a89150e29285428a9314942a4524986224922928c31524a146be29491aea3af06ac8eb51b785da46da949c041231d4a460af808683a316940e8480380720c6a3cdc85d0f351ed63da882110051ece42e87b2a51f191c428c31b0faa21427f4cf591fd14a363bb8850a517168c353528980ae018c1c042018e3e08040c7524980c616941a340b7816e02cc012431b860e0c6a86ac51d0e6a14d27d6cfad086a113c2258f889f5b3eb4221843f1f153eb67d6845721a93f8692489be88570c542154fdf9eaa3f8422b8f5a9eab113c2258f549eb34a247ac84571fbd4a26221843f1ea94a1e27b9260a50b0654941c12502954a0622190d6a4ff04ec055818ea4fb065c411814b0f031f343c05261833a498293dc12b0d72104425d45398a3a14e258cc49309122c62192c03f064949e62948525095549de249848914a149d62f485e70ae549ce40d885b90ba216a938c51d032e13dc29a526fa4de26f414689b8a4df0a3c14b89faa4db015c935c03d00f949a61d583c51e4d499e7c990e5086e4372932cfc121d611048a65229860e00e407e9229063510ae314842a9fd33d8c80284411fd1498e6788dd7088235ca215c0ed0855498628e87350a6a477c17c44b9824e104425c479f8f7e1e7a92fca07139a0a2c510525d81c610b292dd24f24a5496601e810724af006c03e52558a521494257525380ae074a928c5270a52109a927c5a30b3e1c7a926c31501c610aa925c315085549264fe828b1425491e2ca804b0b8201cc922c8350ec320543b0519f807a020a3d0d19f0f41490e04f81f88b33166430a82650ab6071c3ac882ca4831c8c31c86daa47f15ec2e0523d8bea17c42b95239811607c22a5c7430a9548de91b90e106ba42ca91bc36906a2440a1d4d23707523c1c1d58f48875348dc91c83a91e1548ee1b4857b063548e61d792379e4a3c841e08efea2ff45fc4fb89e5051a27a291ac70f0e0a1ab2919c2eb0c36187c162523187620eb487447d5902a1f52917c0d7006e091c22191b1245b043c07e4777902a1dda915c6ed0cb148a63eb87798f7e1de2913c3c10786384a366c5650ace1b328c0c5a52301489607a814aa4471c4c388870f03960a040c2820287bf149405883dea4431d1c2a4521f90d221ac41f521d8e520bda90dc51d0e62102c29b52198b06172c04591b903de1e743c35217862214ac2948346a4271d1c9095215889e03f23d3c8630f4d484e29281a50a95484605880d0a41f161c2c190f0a41b03b4217426785ca099a8b3c2e122cd482e188805d01760d1a0e8c1a900c607f40e8520984d64602903d0cb078a3caa902c7c1240721dc3d0520182f2062c06841498a3a14dc0a491ff903247f6435877a82df199c0b746bda33e1faa35dc6bd0d7615ca8fdc5cf0bf147e60d481d0a30306a48c051f7a22e43448f690bca22f445c1d683ab1e61445e88b83c51e3547d62e8839b072e00843618572a3e739c474d83ab1d1547c60b580c6a3df049c25e51ed87660eac78051eb8bc618228d1c52b0176468a8f4ce7123cf3a6c1e28e08a3cb479486883c31e6147961e083c71e01478e796913d078a43328f0c51d033a459c29b91df8f92207e410881e82df0b940dd85e303f205bc13451dd8d7204ac15b51db85d61b242f3871ea3b3149c17586cb0e3d0c8e0208322a3af18a4076822ca3ab18642b9866d0cb5474e2be81b4a3a3166c0278330a39f07648e6c1b3239701c48e4c7890ebf21943af51bda37a41ea8e3c141238b12d436785168d5f1e1c3e7882f036a0c6c31e85c08d571abc38386aaa3871ce437751c183ce06ca8dfcef3214a0efc84b51bd9de60ee484b51bb8daa115432451b9806606da41cc855107146de33d811f04f946d631386cb045d46ce22180d701fd46c62c38247036d46be33d811f08f946b60cb81710a6a1e0c43b88168eeb03fc087c78d021320ec3ba4087821e00540844085810e004404251ab8a4a152a8d4d1a50209469e00191a0a34b037c06e818ea34717dc1ef43e38a5617dc1f14321861e0c828bdc1ab04a645ea8d0c61304311e6629583de8eb31d643cc47df902a1f7a8cfc87710791f9643187e48fb30c3c193474d8e9a1f628cec0e102151fa642287e8a31f0c3c8c7479d90c61e728cdc2550fed466600f810c8fef0bec15747538ea61fda002c0050002465e2ca832e906317043a8c751106146562e085530c811eae3a987aa8fb71d443ed5193861e0c923cac79510ca1ea28c8c8650f29463e2c58326a31b0384086479390c61e4a8c5c0cb231320743b6c8450ed9461e08c811d0049461608d81170049460e04f80c8a303018c0e942f985c20be232fc24b01c208b232cc65f0ac219628bfd17f23020a244fd5181944245fe1498285140d45f6249848514a945ee070861f045941d68bd9091078a41d28bdc3b3075a42028bcc34f06d20d94741517784d60aaa8bacbd90802259a8b9c3f907fa0f944b9517187f60ffc1f48bc0a2df016c02f818ea2db10cc2228faea2d700b401b80331bf545a68b48f430786455a8b4c3c507823cfa8b3c19d05ed) (ReplayFast.packedGroup 6 0x4ab60ce92aca5931ae4964535587ce10041fc895ea6a74d4c4c883ff13294d4e200840318514d4609384eb2449478628285d70e4a065c1ff92f323c2491a988c1930e4a025c98851f183261dbc3bf91f0a69f025c0c9840125e646268c480c6a69b01240e351b5845e46d431484d6a6971c3c33a867b249a135a9a4c03d00fd4d1e08b8278a68b03841145343823e11fa923c727248d4d0618a831309a9099e3348266a67f04dc0c7533d82fe1e6299dc78102994b2e09286b7259605328f0c81d0df6478299cc7810db51dee27e877aa66f0b8c3dd8757056e0444109827ca66b05fc26c5333837207aa998c1a125dd4cbe01e810aa65b00f490e8024a487487403e4535a48614d2995c03f06414ca68c08382a64f469408553258abe15ac32d53239002206a990c33306f94c7e74c81db1c694c764088818a6370be40a693198efe1f2298bc0a1018d4c562fd8210a6274b7c18d53118bae4bda286c73b0a194c3e1c391a2825b04b40978024a61b187492647ed90221fb2933c5b700d6499a985c58b0cb54c263f583d0a60f19cc38f530587124c0e2f283d0a603188c38f52ff8b824bf63a88788a5f7184c3c2481f8f92207c29c52f980b201fa97bc09f0bc6485297ac71504054bce27e872706614bc640e88430eda205c901809f0bc647ac43181e101910ae609286b705714bbe3a18548a5db162c8c952eb8e520be4974c6dd25cf20ec3e152ab833a4aaa950d2a10c0d4b960b592d0a5c7084c15b52e1836a4b7e3c887d6a5bb462429c52db8d720e2425e52d9a30a09fa96bc771018d4b5636584da88cf19a408a8466a5a7102c95552a98bc24aa2968c2f9253e031a967c5e325664b364248606a5971b743c0c78110e5496e0a6925b018d4b2609584bca58f0cd42b952c580ae47e2923d247066147c68f8814ca58717b430652c18e520be295fc5a506894af60bf80d0a577049c27892b98d6a12f295bc1e71d354ad609e86cb09b1182e19983e10e2a11fa302c60b0dea1812959c19525631ccc17c52af8a12152294fc76f0f911436286929ea55b1cd417c52ab8e6a0be48ef8330a55302841e852a790861822952c14d23fe0cc2424c7cb10914a8e0d18548a5434a6429c529f8342152294ec5e10c114a6e1989299903e211a93fc7eb0ed549ee1058084a4df17940fc525f8326497a933c0c90ee2182292fc097029a032c92dc76d0ef912ee35a84baa48f1b74921c83b103148ee90d9189019148c60d091aaa443172c91c879f0f0548760298055031d462e205918b2435485606386070ee31dc442451f58bd60f828f7c585251d47b62f5860ca3cb0ccc23f51e38d6a21128f0c8430c0d473e0768629045d46ee008801b02191abe2c286ae84030bbc10051ad8a3a46b28cac579232946c61ae9246a32f06a492d4149832e05220b7c28f02dd460e01691ce90fb3eb493344b98a3e12e243dc02b242921e62bf91ba85c30b848f04877a3ca478a43ac52724fd21ae28f927a90d30ecc9184865805e48ea193c313064d218e173924290bb49bc92f48558a4a4882427c2e12439211628f91ee90430c248cb4815806e46c2409c3a523d91f3618991f487230c2c1c845378332460a198c51d0a6d0cb6184832c85cb0c24198426985ca09a20fcc2e703f10bde17082f685eb0b8417a42f385c20bca20ec30d08390cbe184832e88330c3420c4421861a108220dc30d083512f628f84bc87a3148c1e847cb8f9a1f2a3d2c7cd0f491dc63e6877082e320840b847ff90421ffa3bfc8210efd1fbe41087ee8f7f2084409476f90421dba007c7bf001d1e463df87908ec71efc3b147af8f7e1eba3aac8150ea9202e40a880a8fe320543f84769902a1da23fcc8150ff1210e42288428ffb21743fe480190ba20023f1c85d0fc520ee4358868902321ac40847e790d61f9a3dec86b0f79209e43b88268eaf21dc3ab480f90ee203a3f5c8770fd51eee43b87ba8f6321dc3d8482d9076213a404c83b10111ee641d87b88ecf21543b3480790ca201a3dbc8650f6d1e1643187848e97218c3a547f390c61fca381c87d0e0520ae43d8702905321e4381482790ea1c0a2adc8290ab52096413855a8f0b20942ad4783905a156a3adc82b0ab505c63c281708eaf1e0c0b840518eb60142007c757001d1d563aa800e8e9f1d3c007474b8e96003a3bdc1970a3a14dc40c886b0ef604940a588690d6e1b6c40b88770f7608fc15b529780821f6215dc2e305750ade17182b685730b8c15c44bb8a3e12ea231c52108c51196290846488cf1484233441f861a107a29ac51d0a6914c628e85308a671474299516d889a45b286ac19d21a90c9618783248a9714942a552538352494a92ec31524b948262d29208a437066c90d51678e6a459a906c62924194a562c191b8a36b06ac8da51dd85c647728e8c30923a10c8e187832284070bbc10144d38a4e134a18fc30f063d0e7e189839e87330c4c1cc439786260e5a32fc1ab0cbd0f7629583dc87b714ac1ed43e18a560f8213dc2ed04f509fe176827e85030bb41404427862a109a162c2eb0589074e0d481d2839f06a40e741d583520752114c1ab045108b60d5822c885f0c542174429862a10a20e6c1a903990d161888344890314a4240447f8a5211fa23ec52908f909e6176827884fb0bb413e4231835608c2115c1ab0455)) (q (ReplayFast.packedGroup 6 0x7b40218049009e310464b837908d20d0421383cd096a12fc1c88c9ca83f065498d5319829a4c64427541d8076205406a922ca7fb07b42c4803b060e06ec0de93fca837036c30b841ea8331a8432c48618f962182a0bc72f282b1a3c43087cb05ed504e39782f6a817157c2b58656a7db11a41a24ca3876e328a9e9c3692451320e64193ed18fa502c64886af0076075c12081b50f1e1ddc9e98ca901ae110407e540b99224fb463e803b27a632a46469413198e091ca058814a8270bac176861f049a08aaa05c44301ae48b29f6c2eb05da4fb290ac5d724294fb61279344a7d30bbc1748210a74f1e1c3c787890e9a1d843a8935586de165402585bf00e20fdc19753158b2a18041aa85bea4030e0c8c94df58b2a16fa6f3c2ef05d2480430682109ba3073c2ae94030399373617782e9240208426d0c61d2495362e0458d109acb090c0da475b8fbe1d6a357d3550d5e320e2be85891ac91abe9aa86af190535e641b87910361352606d874a970b0a2c5c24d2d897e109a692d3a715a9316601d8c59036931d634289f698cf00dc0f1938c98bf19f48bf82ab1a69314e0459172989b004400d810a8d5f317c35782331b16314c626823d1a5931361198d8b27da0bb4177823d1899314e11e8d1e8d5f4fb417782e90d5e35246b285952746314c025835d03ce00b40da878f0f121d843a88071262a16fa625d2fd0b791abe62f93ed1a4a35e463a86af1896319a62cc7890ea248fa625c03b069e165430983070096079ca0594130e9a1e1418d832f08a210fc1e6838b1bce37446d084bf27d11abe63a86130d5e079c9d18c590b96312a692cd251b9a34b2692cdcd1a4937be98981b49b9b0bac17682ef1bde0732357c03b069e165418381b50d5e1e3c3c487d50ea20c6c91f85bf0c6232ee2ea878498bf4fb417582ed05de317c65d8d251b9a37be00d82310ace073a6e6c2ed05de07326dac04b00e534969f682ed05de347c626cd25039a00ec02b8c4d03ce503a6c5c2eb05da0bbc6c3c22b0452159c00d81d499d30bac1768d712792347a65dc2eb05da35946c38df51a5a00ec9e9861f0456094c6e6823319d211040db878f0faa0c6c1a58db498bf317c6b28c759bde0f1465d4c6f85b6197262fcd8b18be4e8c6294c5f98be319e9d18c7498bf317c2e5941498bf0eac62f8c590c2e319a62fd3a318bd319e17682ef039a073c9d180190aca319c1ce84bf078231ba62cc3ab060e505c41287db27da0bb417781cd039e4e8c02180190aca316462f839b069e0f344105417a7da0bb4177858f0b2a075402b8c58a82b4e8c6254d8b83ce4fb4a088d491af3362c9f683b71af1504e01692dea82300b4a07c1b3281b0d74025878f0ec201caa05c02d06ba012c3ae8072a6ab320c17682ef26aa15740e75409805a08f48e95407a5fa16faa02c5cb0f09500e0089192a8030bb4174885ca7ff00543ec53fd8e961e1c0da53fb8aca0e6a9aad35519054fc62bc823f27e14fe63a987dca7ef15f497f91d2a7eb47240d953f391f20a3447e53f18c264f629f7c7f90f1d4d5617682ef0fb200440e651738eaa1e3a5e0d35522e62f041f58964a7db0bb417793eb8b4a018c0ea53c5806e09049e253e985da0bbc1cb83990aca00640ea53e786ee0c92196c59506594f960618070a7c711a49f0c05906894f7e2c593dd807e1f629edc30900961d529ecc683089e191a9ebc78d105a190a9eac61d0cad4f4e17582ed27a303b43148230a79f20e42ec53cd897e145a9e5c77701f94a3607e928d0c8d4f2630f822aa78f172c91c47678ece1e2a685cd0b03691ed63da8268a78b03f408791d2a78719f415553c1828e2a229dfc35d0b2a012c17253bd8b160c929ddc037277303f408781b4a47f0d3c2ca923ea76f185c06d841ca76b038c08553b38b164ec61bd83249a17191c680c82d0f19320e6418d0b077e34029d7c6130c8d4eb6323885327571e440db5315817e4c529d4cadd05162d2a9d3c9b7051627a29d2c2ed05d20aa29d1c2ed05de4e8602b81cca73f178c303539d85c61adc413539b8e664b460cc92d092cf259c9cd8bc107ee25929cdc40b07e6257a4b3c96717860fd45ec52dfa5be06ca980c62726014e6635b86dca72f3dec123909ea72b025c0c9814ca7271994247868aa72305f426d530381524c0a963c79907c20e4c963538f805a078c2c38243271b01cc9c5d1c903694e2639f9382a53f4a7c17b5387824a1adc15b4855834a21529c2c67905014e0e0d08546a703068c8d5537f8e6a066c203853884d319a408a8268a5971414965537d8f221e0a9bdc4fd162d4de62c4831a843f4614012821f04f94dde2f08606a6eb4dd4855868722c94dd63418689215d4dbe5318a2d091e29429b2d36514961244518536da6da4dba94ec5b525394dce08f8480a6e3138c4d9536f94521234518536d892e122c52a536b8cca1a3a860c3a910d243041e2912081cf03ac073818ea6d3447c7a183ad21c54d9e27c84fb09c22b228b4d16921bd4d9624b8493144d4d8e27c84fb09e62afa9b0d36113220f9c4bb536188020fac5f94bc5a6c24d8c5ef83f717894d8e1f8840917ed4d864ca897707de25a29afd35f185226541fa8bf6a6bf4d7c20583f717e54d7e4c883f312ed4d762fb80bb07c1099e08a8266a6b705648d253598082042a9abc7bd0f85) (q (ReplayFast.packedGroup 6 0x1e1c3a68443086e10f42af855d002600441ce839b079a423464e80c301ae025c07b824118f932762af801307360e7429380d7088610dc21e855d004e00441df8c9d01ee01b40a080490d5e44fc89c90ff098e13141a283d507a611c4237818f0e3e14f4375851898fb149c89f8dbf227243fc84f84c7098a0d141ea83d308e211bc0c7871f0a7a31f264ec0f500da001c04c4c5381ae15842ba855d061a45947a68eb318a64a543c380d7004e0c3464e900f00921d2c045902c993b00448fc81f3243240b2005c00b19392086259850b0e7a1c7a005c00b1c561d3e6fd838b877e388a005c55f0aea15741c5874f1042002c64bc3bf1f55002e2af85750aba002a63ec6a30965002e0058ea490f3143c0998518860b143c28c813309b5002e0f381b30f0e1fcc3a68611073a0e6c25a83cd211a002c00483bf0842117c1a28f948017079c0d987870e9a0f3484684b50f1e1d843f986110016108422f83451f2a0dbc9f2400b83ce06cc3c3874d079a423421d843500160efc1828f948a1712cc33784ac860b079c0d9878f0ed20efc293834507aa0f4c66d8fa51f46131c262847108de063c38f853d10f202fc182850b02ba1462285c53d0a16069a43cc0990282146439b84b290433f1c7cf861103ce47041ce839b0f0e1e3c25a83cd0e9a1fcc3b0908d1f320d1422f8fa908420dbc061800900e11d3e1d98f9c8717157c2ba855d1d963b340f38435104210ec76287891d8e1d441c5940d1d790e2e0f38c8118fa0d0c1a2847121263afc1ce84c707aa063c760853d06de18042e2867d096502362af855d004e00540098011192e02343a7838b1d963b3430888210f0e1d343f988791d7e424e1d28ec090f30e741cd84b5079a1064846845f068a3af2410c1e70aea06ca1c5c55f0aea157418688211f8e18440f388791f320e2c3c381b2871716543a68785211a0e2c1e6839b1f3d21e60f38611068a117c0d98f9d0f0e3e7c3f9887907393e761d38fa89043157c2ba855d077e3eac41083b31d4b0efc7ce48218c22079c0d987870fe61d341df839d073612d41e6841f0832002422f834510423e52710c23d1ee138762ea85be90f312d420c474f8ac2157c2ba830d1c5638b46fd86110e9e4a543c3878d0f3a1fcc41686470d0a387443c8e1b283612d41ce83b31c4121e6124822f05624f1c70c474f8ac215d4119823d0486386c70e822d045e09ac1588e171c32165c910408d8abe15d42ae802700260044046874f0c22035c186824710f2384c646841d083e117c25a8345073a381470385950b9212dc2ad8e0f105a042432491b310f71b3c0a0851690f3323443c861101ae107c25a839d1d220e9c74d4879848e184406b93ef252a1e1c3c7878d0fe61ddc416841f236619249ec8879096a050436785171d491d3e30880d70abe15d42ae874f048e079c0da87870f1e1e343f98777105a107420f887b23661924323845f096a05040a386cf0cfa12c41ce851722ae0ecc88e508d8b2a0d74025832ea0a709ac0e9502f8b2e4d323a7c24703ce184406b8afb06ba0dbc3a7841d08be0d14787474f8ff61e448e9408d811a1d3c70a501f8b2a0d742e04ff586de18042df474f83ce2bec1b78f32811b035c2b085750aba009c00a830d011a3ad40f393c5215e3fd483893b9046608b412f826b202240bc2cb80490116071c8c8874e9feb079c06b80270022185c11d81b50f0e1e3c3c4874d0fe61d843a8841d08be0d148869355228902360468fef877e3a72046c5610abe15d42ae80d7004e0054009801103ce06cc9e287870f1e1fcc3b0922d046608ec046804900963fbc1a2845f083612d41ce83b31fe93fbe846904b19523fba7fad09320a63fd4654c26b045902363f987930e9a009c00a801300220c343a5808b011a32a4116825f27fa0d7480f834508be107420d8553096a071c1ce8ff504d6424a9fec09500e132a6009801120a60e741cd84b5079a106c22f8345209620861ae8820992f15842ae8027002a004464e8c9727fa4594a0e8f4c98a7009c00a823b048232a483790ad04d6403c0ec8049205a314c0d9541d877e450a9fec0d70aea009c30893fd22b2091c6468815083e1e3c3c684b50eee20b48d9864910f20504367851722a94ff62ba93ef8c22035c12388150f0e1e343f9882d26e710743238cc788be32d633e84b0993b3f0c76483bf1f4d325e241840f192e0d1422f91af198e32d464e9164998f32747a64cb581ae32746548cafa45a4a52654c233047608b48374c9d81ae184420e87fb0ef2091c07e4c97992e48bc8854c9781ae1184513835b1d66184420e8c8da7de2052644c67b26e5321e19f834700b20e12620c033005a380a617c589007606ca5c3c61d16ef12fc92e4b438b1200ec0db41c383863242594c5870c2606d4593c21915231e9c3c341c3838631f22abc6a103db095c32c41c39906322464380d5047630bc2c4803b060e070c2ab81ed191a095ca0e8cc683db1abc17582df05da0bbc174826103ae2ddc5948b79036a0acc0fa81ed05aa0b5c3c7875515222e1c026819525821f963ab87c08aaf1abc17582ed05de2cfc5a193fd164d070e06a823b0b1200ec2208453089a115c6548cb5195e331c30e81c3191a0e4612b82178d4248aa0e1c6af04c2075c0da87870f261e9c3f28219042e155c2a981c3038e) (ReplayFast.packedGroup 6 0x1a0c24187170e161a9464d8a4aa403015c82947ad8b2a165c3d68defa45a33323d6cdef19361eb42cb859528a60dc42c58c9b090615342c7802d03ce06d43c787770ec201cca2a800927a6320402092008f5b098c2ca85970aa6163ca128cfd24a6015c829825f1a4e036c10c87ad0eee48e49e9c03701f949e638d870b0c1937be6a68365193616542cb944f0a9a035c9144c9b8b2a165c64d8def2865326e2ca8597086a113c64d8ccc9bdf16542cb922d199a10dca274d7f80760d946f74c9ba44232023f2cd27249233d2131c2630b2a165c6c18d390e2e1c2c35686890a4a298c2948a55090a292a131c5970b2a34e42a685250a52098ca0e87e528a607a462e8ccd095a35fc6a683751afa0dd41a485970b2a514c015854d036a326c3c780c30ec201da6bfc0d708824f4a666c5290a5634149248d7e98bb514464047e584c650742ca93ef1afe514466687e5006e165c69c854d0a4a14a462e8d4d24f21e3c3ea943d063549e601b854d03ca06d262ec37b0e161c5c9d986a724f11f962ca85970882110c6a693b32865098e2cb85950b1e062438b827d28a233343f28cfd04c600ac9298c5c8fcb165c2a6858f0a52149c2959249067e485c67a834906ea006c06a8d4d245211042148d0484c7165c2ca8d390a9a163c294852b03ca06d43c7876104c649249f794551891098e2cb85951a7207942a681b50f121d443c687b90f1e1d843bb87870f4e514466681890e2e09f42a985250a52146c61c8d2701aa086c10c826328ae514c07b9255095a049433e83490b8a0a8403b8c670e66065404e87e505f1515e2cb859519fa163c92954558a5214ac19f92170692010c03954538a5214ac62e9249189151462cb859501de513e1d89092a89b1c2c29285290e2e1a9c257544b84d6512617d82a89a7314a42958d39249233da849c5290a56424a9fad3f500e5510601d8deea87f1a8492a54058ec61f829c6c049271948e69498c81876232028c5c82f0b7534c60cd918a9a3715dca024cef8ba616ea667c6d50c811d96308864687630ec465f8ccf1a3633bc698876524423752698c5290a56165c2ca943e8ecb149c295857d0eca34c42e383968ecb022c019857d0a4e14ac3b28787036650b48e081db046631e4686803d24da02fc04c814123320e62698c30d0f3a1e1491c86170c220ac4698942b1bf1460e02491829a370ec41df83c52846355a68cc2fb0421333e1d88ccf1a36149c29583970abe4a5c1e28d1499b30e946e143b187623364a2083b31a3135de01e92570215346601994411ad248846cb8da70c220c3465f8d770aee511c69d81e503663464a028786a88f057ca22c255010d47062be91c0a88351046d254438afa06caa20c3a71b7950fe6c792491a1935a60af85250a4e35a2a1ec349095943560ce873505ee477c86a54298a4a149ca14543ba8060d0266cccd9076633ba666c5290a56165c2ca8ccd2492335aa17c5250a5212b21d8d42f07620ef46ca4d778a5214ac2cb859519fe49246bb53ef8a5214ac9f754398af60da40f385c09a9b14a429585970b2a33ec9248d4c9b0714a42958d072492360aa1bc03d286b015c04154338a5214ac68792491b2150c6070822ea85f366c1d98deaa85b15f48dc542b8c3e0384129822e90531a2c42d882892df030c1e7896f12d950a6376850e92e3013c2cd832e92df14a4293852b12de10444b8542780b2485aa12c5290a5601641bb8340a7cb05ec0c1852701de051c0b084b7087a2ae26f9c0150851367e30f822e9ad31bb42894cbf9be64f946b494231b3e0ecc65f54238a4e14ac1cc83970026157c3ec542187fe28f2053ca47146a0fcc52440a38146029c3a5541d8a52149c88e4f9d85b6021a52fcf9d283a296427e8a5ea83b13942788a64a7fb187c32e53ef86f240b29f2ccbf078a37ca953d2a705ed4f6694c8608a6e31ccc17a52a7a54e1f1a9aad2e70db54c6e9fa8076a5cb0bec8bb52bf84d60aa2910c5290a4e488295ec67d24a948b630e9250a443038c21451c78cfa12ba88ec3152419446612381b4a127326c9248c84a05b01641a04ff58a0a100c04b81930e4a4b9498d4fef80c64afa7cec9ab26e226b270dc73d0d591ef61b2857b06571a240ef85c0838b05cc95e41bf8af24f62089c04f038901463c2808b0f3a48e40f7830d0fe61d2c20f841d022602940df832b23ba1ef402847f9847a091c70d47758eea4a523b9c7f30ee50e2e3fc87ac821300fc020810907153c6639e86a51d4b1c54306438b871638aa6dfc4a90a9531f63418498821300fc013810918f9336e3208c9d8bae16ea084c587048e110c30880d7193a042475788150f0e1e3c3c687f30eee20b420f91b3238e1922084c247028e46cc084878d10293276123844301ae32ba63ec03f1fde3ad2629c577262a0c7697e81b2801700fc0208027002600442c5831d011a002c2218c531d6a3fbc70a4c538022004c013800b0886314c63e8f4f088615d40f3855f03661e243a8855d193a154c7fa8f32993b079c0d987870e9a1e3c3b087890ea2327478c834508be1fcc06b8421096a0e7479383a51e6532769aa8f3298fb004400980270016110c629857503ce31f40d9878f0ec245141b780c300ed31f60088013004e002c2218c5318fa0ecc1df911898fb079c013857503661e3c3b487610eee)))) (q (q (ReplayFast.packedGroup 6 0x351a3afd2df06351d76350838e8b8f09040da44ab849a4b921c7c2570fed085e5f48c0707ea25fa08ac75d022a343c07980a3071e33ec1a7803b0af60c6c3e88751042e341c92a867d0d4248fc0f28cf6882b4ea459f411581e6028c1c78cfb069e00ec2bd831b0fa620b408a8d05042e341c308824718b90e3e08a8d05095603cc10b8d070146171c9d98c491a0600aca118cff071e15dc686438f80960c2402385290a4e14ac1e78be317ca423420a87e10fb6003c1c788248b8f045468280f3042e341c0518309008e14ac68785790c22340c1aa942319fe0f3c5df837b18921d7c84685c70eb51d7e01580a30096045468286110af212ac0798309008e149c295908d17ca1f843ed800f104a02241c7839f19fd045607982171a0e028c0c485290e2e149c2958315081e48341408d03245a4944214944d0ad6007c141839f19fe0f3c5f18b810cd204543da8464842f028c1ac82170eba03cc513475d87623212255c5290a4e035c06a8d05223a33d210bcc851a1a0ec407984ab19fe028c2948217245a341493c84611a0618045ff42178146120c38587170a561a9410b8beb079e340a255c0a309060ca4a11837c871b14bc55d42179a1e1a0c68340f381e60e3491684ab0466090410b8d5d1a6e10dca1f8d60842f48b422684530882371c6e582171a8112ae1c6922d0afa028c2928529095611342208dc7287e35040f291c718b117361f48b0689570e3491680370afa03cc0518d5d086e3584a1f8d3703ca06d43c487510b9a19f425545cd8f121d442be80470b820d546ab44ab808e149429484ab069216fc6ab86011add0e3601b857d01e6028c18480470a52149c295875d19f635cc12384431aba0c54906842924a2348c069801f0ace183c2b5839f1aa20e3462b925304be08643d5855b0b9a34523aec57d01e603bc0518309008e14a4293852b08ae498c6878315241a10a49288d3301a6007c00d85670c1e15ac11d839f1b4e1d7410c825f03a50e362be8309009616b43c3874d0e961e141c6908c8ebb1eac2ad85c91bf103ce079856124a2162ca11875f08861d72079c0f32762508c3d6844f086e1d7c916875c8f5b36646d783a51bc11d7e6cb8dab074a37523aecda719b237e2079c0a30a52149c3d680f327fe10a2079c0f318d6110ca148c7a81e703bc8b59423062e012c1ae84dd0612011c2be81e71b6a46c43ae87630ebe19f43a688370f12423417285bf0b5a1224332872b0466091c12080f30d1e1d2c42f87ff08b2104c3c2838d2456369a3d6cc9b0f5a10f46358dab03ce00b41ae804b00e61d743a6908d079e508c6cb47ad808e31c46d9857d03ce0d743d6875d0ec61d3441b908d07d216fa64dc30f0a52149c295920d245a10a4928801f0ad60e7c666845518f634cc6d38dc30afa079c016823b079e326c0da4ccd9bda31c46d98d9b1a56079c1e794091937423461cc7df0f1d1eb6638802b1b6916be00f839e8147028ca27442f86ea50ba051c5af28a600b40f385290a561eb46c18c39014633342218441087a50cc217924919f60dd42c5943a885f50a46c240a3885e14a42938315241a48b42149251014650cc00d8567047a2ca490b825f19fa075484981f31b1e486468b4c39885e16bca29802d03ce15f461c93b898bb4af4323442f81ae03542178ccd0c52028a61cc7ad1b06091c1209433287e34e251ac02d23811f960f3857d04824f140048c668f5b16bca2981e70a4a14a43bcc9c9138a12144e145af8b5e35f484985af077e363a217c5290a4e034c06b842f199916be29585292492340ca128cfb076e34322aac0d7086e03f2131c4430c8d011e2c785970b2a011ca299427289e165c2ca804728a6098c2c78cfd0476090405192011a71011e0f385970b2a011c05182630476513a023c0471936120c2ca85970e161c5c2aa8d390d5a1a245254555808e120c2ca85970e161c5c2aa94330d4a1a0c4e645558c3e165c2ca941d199a317406b802b04c608cc2aa858f0a5214ac2d79249242e5154021875d21261d2c0458cf28b5f33f42d5c26b045a006c82940478b2a165ca2785950b2e011c2d59432814714a429587e4808f16542cb8d83287e31742ca85971a7216542cb8c39286607a46c187ad1a9a0da401785af0a9a155429285270a5648b492a8ccd0cfa110406b831b148e28d452287cf0fae1f4405187790ec61d4407c80730b8a049c27280470e6246b23d6c2630b2a165c3d68d390482317261cc24304c51eb662e858f1bde098c11985950b2e16aca1986a10b16196c30f823b1a4d16ae12382638b2a165c2c787ad1b0616ac6a68def19fa30e4a298263289d30e61bd8c31807e50d2131c5950b2e30e4a19858f0f5a360c2d58d4d1bde33f4131854d0aa614a4293802b0b5a1e1c3c787a70eee30c49478ccd1a1610a2947c0d7088603f26f7c5290a560dd419f4c398b2a165c3d68d83287e098a2d6c1e7036916ae2ca85970b5a16ac22b84411bde50ca2d5c2630b2a165c3d68d830b5650cc3508c389a17006c0e94c39a4aa360a618c25f04d6349c06a82188b5716b401c85aa8b5f14a42958c39249230c22d5c54d0aa616aa2d6c5950b2e1eb46c182630a9a154c6409221287e00ec6669433087e16ae2d5928f063616b497045ab8a9a154c2d585af1a1550f668081b48f5b16542cb87ad2866) (ReplayFast.packedGroup 6 0xc541888478a85306ac18a86290ae51bce8c3847e8d2b187432d46918d2a1bcc34854278c6e1b6aa12c63d0c722c5a0a6c14d0a654c4623f931108f1353692584da96bf2f845e7863d16bd1fb689a90cb069e43da095c12b0fda3532a0ec4db02fa1202a04c6370c7227baa02c6db0f031e040a553ff8c7e27da9f2c6390c6e2b7229ac535273142ee27f863f0dc1336684d9085069e41da498ccd921de0d5485d492f925e0f9c4984b3388020fac59953cf803e006c05e53c5823e0a029e0cca1195a0d740a853318e121c54998527da4fa0cc28ffc2a50d4d05368ff814ca773012c9df8071a80a01c29d4c23104b94e8e79786851e654e2e7048f2f06d23c029a1cdeb02254cfe0cf8c50a66312a4352531b89fa435298ac4a31a1d4c4608c842c991f007c0978c8ea60b40741a79018a5e7336486952e189b2134c09b924aa5bf2fdc1f38c2890b320ec42c52db8e6214e2298c7310a6148de28384d89d3f48dc74f406da71601b2969c59527ed36ce0258db31be9471e8e38e9aa59f00b498d52c181d2063a83ad0751df23bb41d58eee8da31b4441352bd81aa45ca747ceb11d1e0ecc70852af827a04d4216528f805a28d41ae804b239549e608f827ea4a312943565239803601fa914c02d0066384a90bce9b22820d7487e520d9d6243b41a89108a4034f3c3c551c7a1a20d4487e41138b36044a8e0c17508fd46c61ad90faa35b448c7a583ad21d9465e7a9823d1ec539760748e80909f06544274811a2b23d041e290e08ff320443e141518ff238b411d8e5c829f053c0b18150a2fb00dc0d9477b8e4e1dea8bcd02f00c617dc67d512796ca25041fa8b709b37366c8a051019252248485cc3f3124d424e02f81d2891f123c24a8a42a0df473c1405053976a0f9c5ce504b827a0b12817c06323f13e6e12b8f6f8d420aba6edc05f1bb5263e4ba83e7131d3a7e75391791ce93a16030847106893a0615e822e9c43004c00c80829bdf1a842c64ded80ae01541404deb8f2e1f7c8e84ddb84e2074a6e3c19d1b8d3756070822c9b970d741b490b89b8f1cd440f91669b6749140384dab8d0a45726cdd09d0d0a45126ccc6a10965365e42d88409b1f43c489383ad1e9d361602c83429b0703548d0485790ae1a3a3bac0330ee932be0198cae90c706644314c538066314a667c57f199d35fe2bd8d7e965308f45944c598af63162633c24118cd35f620193109ad31ccc9674d61a746465a638c0e918e12f9693b8be49703066c5c045ad8afa16b26aec0330365171e01b85c69aa309649d247bd8b2e1ef26a6c0a9260904ae09592da9a83066c96944b989d612e269fc1e1205d310601d8c409a7306849574d2b832a4b02684c19725e521961838864822b04546844d278b2a165c7f54d238116172c0f74d17897e0e7268ac05906f2467a687c67b2685343630f824d0cb533f6284933092cf33f44b34d0b8266135a683c1a10a893416682836f06aa3a02682d10106ae3a7a681c17d02ea058267eccfd1a060fc42048bf09a0733f44b983ef131d33fe2e7839e99fb101c20283ed12e933ee2ce834299ef01740c74cf587f20ff41fd898e9937299451984911499218e179920510c5323e0858160990b33d46428c9b06ba323a642ccf5190a39c41aa8e7899eb33dc64d8cf5191d33de6428e6c99eb326c1b790b099e70a8c0e74c8f991e433a64dc3631935336666c834f0696450a66cd10b06c243fa666ce451c12486474d4cb9997208ec123905e997338847d54cad995a08f411d8f9a995b3dbc123904a9943328483782471ee9328611e823b1f89326e1b4835121f5323e1b78357216d32166428e99069e39fa642c36106963a12638c18303023176980822e98a314ac058818e914722844518572989306540cc88f097f7268450b80f513d12f968be8a6297c717bc2b94b81813e102c8c4921a85c31cd41704b3f834a1d1c2a34b138c3e195a586c091098e0e7255bc7090e221bba42fc7370d491ffe293933e829b065c0a647e5851a298a1e7c429076315849ff40a3879e028c65994291bb60f1c6f040a381460e36a1480f3997237ac1df8db28147028c079843108c21374292852902f6060c1c68ab702c203bc1d88bfd0a5e329a1c6c43108c2149429487e509ca2ff2079c4dd245a14940bd8183195a0ec40a380ef01e605841c68daa8fcb14a4293846108622fea3dac24d04591eb606a823b24511eae586848d162112ae30f8ca8879f1eac1e78d6f0f560f3c6ab87ab079e12ac1d88c9489571eac1e7857d01461eb498a88370f22045401b85c723a634dc11d86a10956348a1e7c7ad01461c6c38585250a561ffc1ae804b247203cc01583cf0aee18343da93150c0220d45f48c070ec20fd403847b58fca50fc69f43cfa4721ffc9d987ad1b7a03cc051818d02f6034442f83cf28461ed4650485f86ba011c292852b211a2f9c4b6874d081620bc2be85be8fff4ecc3ff83b118891ffe91693b318d63114a14942318e24f9463047d3960a2c441f98b128f6b030c49147ad8f5604540f287ad01e61ed49d980ef02f6060c0f38c4518a20bec350825722ee48ac627816118e208ec9e047b583ca1d7469b47ad876250fc64747ab8f6a1eb43d580a3069e15ec079803906361f5c3c885c68f6b0ec46408cc51ad20f0465c47ad83ca1eaea1f8c8f078a)) (q (ReplayFast.packedGroup 6 0x35c9dd40038202000c07d517383b201240d7d173035d0f460b583d09e4b0c447924a038516280aa9ac7310e4e2eeaa99c4f709be2a6aa98cc21185613c4565552f88ae3f5aa64c5b70c09336666c94c920fe0d2c84452378d7e48da2d6c02d0b5954b62c18d5ca8a71cfca2952798cf649e2817c5a5205d4f2e06b93caa4cf1024933552b90ba548a8bcd47123ed167e2cf9178aa530a5c5254eef877e0e947774f258b3a15ca77fceff1e49549684d81db1fa9548ea919525076e549e1df8eecaa4b3bc41e29076aa47427484083b91df154860eb8ffc9fb7076c7ed551f87860ed4778551d802a006c041546997ca51a4525551b8f361f128fbd51b1dfe47daa8dcf2523ed43162e783969e4b3c941d383b921893c9678583a11e4954660ed8f2eaa2f2bfc1ff8afcaa2b54548588359219d54561b2834d21f5544e865951187863caaa87c017003a020a67dc05919f554367fc81db2269542e1a6836506be43eaa84c87d1f5a11342198fb4a9f753ec6034ba5974a2a642728ba2875b3cbc1d6911497e30fe41f28bf09b0b16741e98d84aa0f015ca6f55058e221c54240817d09ad540e27784fb180553ce04894d5899a04fa781c4431e053f8e76981db1e1121467f181db21cd00e62c2803908ae214432545cda9e60ffc2e654d3a9aa0d7c1b68e5ea9a3534ca684d059a0a44b487a835d1d25540614b8a62a9ff0a34572500b8346484271cce3903ce076480554fd8b3e073aa75d4eb298553ee52494f9890a294a94dc7312536181aa60d4c1298553de1fd8b1ca9eb2f944e151cb8afa0d7402591ca9c6f3a9c0ed8e369c8f486472354f396120f9c58e4eff90260efc1db8efea9e30efc1d28f1ea9df0fa45f954ed9c9248647084e3d9c7a40340ec8eb09c7b079c0ed8e3ca9d72124a5b40af815e0342a74d4c12561539e8b88a2ea9cb38141a78e10a9c716e42db8a66a9832124a60514d886e11248a64e399c72076c756531383b23b626fecdfd03b638427ebcb430b1200ec9894f7d9ef23e0c21f8f7c80df00b403791c9036d38ee2be91649c633f5c71881e503ae38ea718ce311cd13f5e0f181e703b23f5a8f9d1f307420edc74854e18afa160c2c490eca9bf167c8fc54dd8b3e07f48fc4e3183b638c283cc5971ce7076c9fb4e2d9c5a115c22090a09c5b420c22190789c4b39cc70f8e25087e38b2739ce7308ae11047514e739cfa110c73946498c261922717ce4903b638baa6dc6110c9105360cb814ca9b32bfc1f48af8918f0fe41fd88ee9187231c46488c3250e22baa6bc1e329ad5336156824927894c7ea66931ea9af075c71a54d5a0ee398c1b4909aa9a7272424b89cca9a32c0457d849315f9533e7c783631c513f260f381d91f9153360f381d91ff916062bb858121c1472e01691cb036947ee1e991faa92306aca48549d8c525272a3ec0371c3d51ee2c181b49fd7012c0248fea891f123ca3d47818f0251f2a65c125283d424677c83a72121532666c836106aa41caa4ad495136152eea5d8a20a8fb51f450e54c781ce10a25bfc5b30c11199e5bf866717b553160ce88a68fcb1f945014faf9f5e10fc7c65365a6ca28b4523849514c5530e39982f6a97752ec50e54c18e66181a298c53125334a6430254bf81c2041aa5ec3511e2952ee2498a16a5431cc495054b9833a1cd429c91dfa3be4ab2a5bc7330c0552d642492b08ccf1cbc33e86670fca505293bd27728d351a452354b382ea06140684d7f889635fa231c66508c51e06a3e819513591b7635b81250f021b7296fc19513614a963f38818a1830ffc96f486983364a921d4c3a9218221a41e383c3218952c649c83ed126d4a9604b84fb254952be2478e9ea95b473c644404f809e071aa55c5d7273152a628284ef0a023012a53c3eb17e14dae430936aa94b426c341909ea12f425ca51d1390d0a44d2a50c83b0dad527e1ff8958a9235244012549d81da10b2a4dc5070ddd526647b88fd052624329d4c2c9275147068e091aaa7e74fcc4864f119e220d747a0541d8e221c54a0e5497869e37d2a4ac9a1051a267aa49c0331d8914d627e8534a9231c7438d80e52581523e0718106891b299c2468a60a91b175c8b1448d891a294aa45c46906fd52262ce8346a90f0eb47c852478bae491aa42c0b107b9520e11e8f76a903012c8e6c02d239951fe502828d143d3a0ea3f948106de0d5474154819d4e0d5c881547f9d2a43dc1ae9134a8fb06740cb89a0a8f7289c51484891461123e2478a4b090e2952a3cce9521960da489a54779a1e4db2a3ac59d067d17e62ae85f8a6df175c965536da6da4dba379d4330de551ce2c192cea0a7414c1ff83e9173517e62af85f8a8e3173c1cd492188020f9c490546f8022004c05e546d81d20af4114546b80ba0d0a10ac21504cd51a62468a42a8cf26b407a89f2a8cb0da47065463803e041aa30cd970d21517e38a811f28be3224188923d035206ac140545f8be217d438a8315285248f40d48280990f321c1be545d837609a2979c19505ed24c649892f2a8b71c8c31b84ff289951662b3856b0bf1515e9ce87c0a8ab09f413d811b23f15146a288280a80b140ca025225824a4892a29c4a9270151460be82c4a89f06a40d5827aa89b4e7435b88670db550fe01691cb14692f8e2f98be28d1f1c8c31b868ea8773ecc2198f90a867) (q (ReplayFast.packedGroup 6 0x67c9084d9d8a961d0c0d08d9ca5d34ba417b533d87fa241a99ac51f0a42293a96ac097283d367628b85429b1b147c5154d759b1a35d45ea4d8d87fa0fec4c64d89807a523a6bac40312c5353e28e851f14b10b6616c851099c30f6c1ee871511df0614240488997c623bc201888891bf237c1fe888899930f6c1ee87112669327e26984d50e224cf209ec13d25a9322e64f8c8a9987147c28e8c02997b327c1d28d4e996f36741d08d66993f0ee41d08c9e99270f6c3cc8469067605fc36184da9917353c1d28d6c98ff50741ed46c38d861b1c2b94c43ab06358a426cd890696359a41ac0b107c120ce5e983fb18412036048839c90131c541e98480900f11c41ea818e900b004ca3147f1918e237a196c7f1065a37c23f8c32d077e32f2196c80d076e0cb4abc449988d212fc68b856b084d1036103902e865b1264196840d06ea0c7a3efc3bb077e32da24cc32d101a0edc206849906aa0dbc6a593b118b51266406832d19920edc20683bf19264a5c9d88c42865b332440683b70c0215e420684990fe20e944028595065a1f7c41a85bb0d063632402cd4b1aea0c9c18f803f07051fc61aa836b1b011266664880d076e322c3f885210a3a357c6ad836b0d0610d463f84988fe3322c20687f106de0dac66147f1901a36342068cc90fe2113c21a929719c11fc66648683101a18042bc840d0fe2201440488070fe620cc42684190b76154c94b8647048e3382645c80d076e0efc649880d077e0eec30093e706d60e946648579081a32dc64f84bf063e5274645823d2b1d4f9e4068d8d877e32c2661d3e718d9326639f854298ff55dc20c4c4398fe310c64c8c392afd31a61de8cc2901b55f4634840d1992148428e929719da31f46ef8683089e1264402880d0e9a1e441968d8d0fb20c7c1bb802718ee079c12391d298fb0c7c9d88c7d1986030c63b557daafa35b29f1c37927c54ee639d938098d310341a48361063e35b2206d57b081a31a49dc8ddd06da31cc1a4932aa7db1cec2a153b998d20d242b093b91b9e002c19053b986920c84995801518e6492c1ab84691b1131a61b5836f06aa0d242ae93b906424cac0088c5b18da4fb463453b980160d24190440daaf63324206958aa3731cf4306518d8e7a368e33786a49a5f006c0834cab86f6021263ec52106f60dd463b8d8d005a079c9dc47f18a42147463e440d881a18046d1840d0c02330c69785750fe2363419687e10f220ef48c68de88fe310343008cc31a5e15d41bb8c770186079c1de8de9231a01d63c7876100e910366978575195610341df83bb2b1e32dc123815f18fd1036291851d19860ef46f4918d0f0e1e3c3a687f1065a10346c680c306ee31da8c6d1b9048e057c6764cab9b46157c1df83bb074a32dc64f83210026002c68b8caa9b47330c1de83a71bd2368cac883209a5f15842ba8d2f198618048c68015008200fc0058c7f188632ac12381e7249616b43c387890e9a1d4419685c519321a0c2348cb0a31b330c300918d0642563eac78c43005a079ca3d87870f121d343a8832d0b8a3264341837519614636123918d18fd563e1bb837b193232c42ca832d0d06462e3a6918aa31b08cc11e810d01c2322a697c575077e0ef41d38de91b465644ac791b90466091c11e8ced231a34baac7c3bf077a37a41d38da32b1e56462af80130016345c6e9558f86421e1c3a6832d1b1a1e3c40585210a3a0dd46ef8683093210d42278dd3291e33b297cc03f06ee4be2a35c3d528d5562eac58cbcab1b01048c6558b877e37c2ac4c377064135960f28d64ab0f004c03e449b8936358cac2c3bb1ad930e661c832cab070edc6f45581876a37a2abfc2470b5955f61dc8cc28833147c2908611083155ee24d8d6d2af30efc649449b87720edc661441b8a42147421b849b083655de3f98804865b148c290832c8b8f07942e3441b8a3e148406b841aaaeb038c0124df78e8647b2664ccc9077e37daab9c617043155c634483710b8955be3c38a34aadb1f843c88a348f471cc419840a981521e8aab5c40b07ee2d8aab4c64d0ca22f8aab1c2ed0ce21c7a031c0632ac5559e33786a6a2df45bc0ea5565848e08f47b655638b4a0d0aab0c06b11ed557e65083591959557633b847e96bf11849a14b5796be4ffc5ab863917994eb62c393aca7ff18dc9ff555b8c4a188438f485990b249029b5c61b0c321c7a937c1990e5e4dac17b438b8c26036c8d0838b08391b0636082c49a8b02a49374d439a8a350c0c755598cda19ac2b955578bc20fdc303529f83324a7aaaac66f2aa70ccc8f2818507c14a7e94f80c8aa931cc4aa455518e6e1bbaaa7c33326b95536395840b2a92206c40e885b10861a2caa5c6ff0c1155260cd840b0a7101de337847e80eb01dc0008074aa8f1cfc2548542a4cf178c04f9266aa8b0cfca3a95438b421c7aa12d42513ee2c5431f8b2495c316cc57054618352080a5bfc5b328c22dfaaa0d2f505014e4e0cc82f89b2f16cc2f18d9727251e862f186070f4207e25bfc72b16fd1e8e2f293030f4607e2087c037036a043c07b553f8c3a109a080c5e1020154f61fb939a9b2f365c304553b80820c82a9cc5d1072d54de38887050c1941be08f8d0f235e40bc837481f8e5e06748b38497103d1e8e3f787a28147028c65f52cd8e7e46aa080c733259a0bd207dc5890882) (ReplayFast.packedGroup 6 0x2c41ef88ed07c2131c4034619865a221c61e8c8a884310842a184a3065a221c24d4421a5460cf4210852112f1108619e8521080647b45ff433d867a310c19686190e2210842a48173266a4d0426b861d2496008c92e442188421bb4196461988420cb4376833d109a310c33e85430a9205dc1f084b106ea126a210c52108420cf452b442198860cf42908d4b1a7226a4196884d0cfa29cc32b86190c3a186c3078b130cb208cc28f851b0a422b1438f86af187630cc06d84210ff61ebc10c826104ae30d2562cc43067a14842f58ac52702294c2018904958b213433e833d096217ac539832d109a19f432b861d067a0d24196862d0a42294c61385d718f929ce621833d065a147c290858b23da29cc69c8c19182a175cabe4a73a3da213419e8521197a2b1456185d71be216d45394cbd9a9633e419691ed0b160cf42908d6d197a307a6b6c32d0b1618b4abb84bf184f1bf40b681670dee148452985d7184e50126a5c33d266933e68d2832c98d3469432b4c5b8c3618746854c558fb247da3efc7df18d237a2426c84d1887147419e852114a11d4e3a988730f960be2613cdd3088235b2426c33d0a3e14844268c270a8648c49c08a4f09ba0cf4196862d0dfa05b437b85210a0e310c4d4890526724e52621c5211312100c8f68c1e984f14842548a54909b0cf4426833d0a420ff41fd8905041e294a426c521145111fe33784a723c90cf623f833d1a9d0f661be93dd07050cf619e8177065a46ac251888707b20cf40bb91ab094611fc0588d8d109a309c1a5808518b5309e0428c54909b0d8c1ab8d4a87b30cf40bb91ab094611fc058851f07b233e223fc33d031605dc196851b08fe4dac61391ab094612942a485070cae1834abb832d110e0f544268c429a2721843464cb786260cb48d29582996337641de8cb0984f11fc19e80b10a3a1834530840312112226ac589648ab71c3c239941e899702c40c581850a361c7c265831106760f54199851d11be55dc36144cb8902132c1ed447f867a02c40c2832d0e2a0f641eb847f09020c5430e8889094a156a444c715067a06141ec8481065a187418a83d7016205fc2ad92372aee195a2adc5eb0a3a55dc444433d984e0cf42ad84a7196d156e6898c270ab60cf4259832d06660f741f08f250ac615c416b865a9e4b0c4c1968f251012187425f925d97c646962c5849a9e4b1afc196817d08da1bb426b4c7d865a162c63e8df09a27309c2ad833d065a344c25383330cb20f84abd858b0cae1874a828de585aa14626bac5630ae2195a6b3c92708062c72690c3950626461c01284251011344e6138cb78ab60cf41968887191632dc34b8a5b065a221c28e85eb07a621345ec8cbdab3e55f265bcc2709660cf2613c55b067a0cb42518887191632dc1f0846f14b7309c52d4cb7865a221c2f58c3d188755f461fd59f145d309e1da958494b723b428d871f098a310a476cc37076e30fa2adcc730ab6296c3cc83dd0bde17ac188833311d92f5e6138bd698ef162c8c980170ae523b628f8d8d2aee0fec476857294b70cf428f851d18ee0cf4196851f110e296c234884d1455296e19688870a3e296c5154c738be60cec1f04a5b94b630f61e9884d909a0d841aa8d4a94b730f41b0851f0c1a35b43008a5a987b359c19e83e1196e146c1b18c3d1b9e31cc220843919d6379401e853d100e46940aa8106996f0cf4259851f0a3a32f22adc33d0a3e14742ad8c77196e32f62528a58984f0fec6134cb78a3e28ac2b584b3073a4cf400980190106402a63bc4a314b11d4e27f86da8ab70cf428f83dd066628ac2ad87531979156e19688dd06de0d842ad48dd8ac20c7c65b47538ac20c7a2adcd6d276631da19ec32d0a3e14742ad87530e2a17ac19e861d283a11f41998175235620ca19ec715286617bc196931106660cf41e988dd0b16464c00b8f2491bb2374abb8be28ea7156c196851b07c2061c199875298db56746af836b1acd1d4e19688870ea6147c636938119f318346ba4c6d8a3e14745e983192af1237628f851d002e23744758c6d270201fa443c58b063d1d4e6b68ddf089a10cc676925d1ba5156e443879907c20ccca31831f0ab636020c3d36b0c3a061a2adc8870f320f841999463076e156a0c3c619030e11f22adc79907c20ccc18f833b0626146c61b959b035206ac6898cf91a42172c2c1855b1ab611cc265871e8ab7147c290830d0c2e036c21087530ab6165c6b35463865a162c3068d8128c6357c6b3836b0c0228baa31c32d0b160edc6c0cd6d1bbe10cc2228dd3097e37a2443c32d0a3a17aca3188870b1655dc25f83d30a8636041be8bd92b3e56046b6559f876e18046b34887865a518c30e8715286617bc2f988870ae556761b0835f1bb955de196858b1915518e38a95772839221e38a80170fb2518c8d5817508fe0f4c8fb4885910e2214aca959b0e2a2f8c211847cab371b0c38f87990ce60e4c2b9559982da1bdc96a5597880625b2aa9c7090e0e554aacac5670ad20cecac155938a42290aac8c403183d04de09b8024ab1f148c28e8a3aab17100c5ec558397c60f6c1f08393030a55742b94d81ab06357c1a58d80ab070d4c1af8d4a98db560c6af836318d9560e1b6835f18a955de38883d327234e4423e54638a3a229aa0fc17f07aa136aa0ec47b08f2061438a83e0a7cf))))) (q (q (q (ReplayFast.packedGroup 6 0x59e196817909361374210833d01fe18b437e852302da059c37b81a3134a240452080970205126e28f852301fe28e2235c0ff0a46148451b44218a12341a19ec73b0a0e150a19dc4d70e0a150a09dd1ab0a8a4b343738656826f04ec09b417981fe563a081d33b0db503fe07f9577065a03fc265833d08d6040c0bc84212aa614743a28b970e7a162c19d862d02ce126c25f91af26ca199a265c33d01fe11ac196858b02f21084aa98103067614745ec84cb2b3e36045e444cbaaee03fe19e81790e0e1084a19955302060cec07f87090a3a565426587f10ae60e4c3cc80b119ea2222265c17901fe132c196442188421484081851d11ce23a419d80ff02f21c2419684cb1836100c1fd898517a202c496344cb8e7a1ce432b44218206148428e8179065a162c19d833d09361b9c60e957717fa36042eb83b71836357c39e8be4867b0cb40bc869d02060cec07f87090e0e1f7c37386572aee12fc188c4b3095e0ccc188410381fe05e4196873f0e76040c29d8c688207040c19d81790e761d0c39f80ff065a148432b858b2aee126c284833d1802307cacf8d80867b0cb424d84bf0c5a1bf40b681670dee1484ac98d810bae0edc5618d5b1abe10dca024103867605e439d87430e7e03fc19695530cae221c2358103179a2f7c5f085d71b0255da081c32d01fe05e439d873f0676195c3a19553110e1d1c19e849b08d60cb431686fd02ce1bdc26e957702062f3c2108b92867b0cb407f81790e761cfc19d86572aa61d1c3a1846b065a221cabb849b097e46bc0818b7d051a2e4a19dc1791a9e1cec19d867d01fe0cb432b858b067a14ec24d433d82f2147c290846b149e554c515433b82f20cf40bc833b0e120cb428f851d18461a7439e955510650cf628f873f14b90cee28f85210a3a304c39f8c16862b068c2a240ff82f21c24383832d0a3e187407f83150e7e1d0c99a831106662f5c18a832d02f2187c07f8747266a147c19d8283236e286c1468a00867705e418a832d067603fc3a38483266a1d0c38387090c3a0c44199851f067a2ec41fd8b94867703fc19d933488431b6c9739412867b18b438081670dee505219dc17901fe0cb430e87090e0e0c441998d8d110e31b218ac51d01fe147c0bc87070e120cb430e852118260c441998bd30ac215ac1fe83fb13163084058873d0f320e740099193096631b207fc32d0c3a05e438287070a42147407f84d71a1605f419d831508fa32c45fe8ac10a02372421b843319ce4a4c6b1431582f21c14384832d0c3a03fc26b817f062a0f8219dc1790e0a1c24196861d01fe135c0b9817f07c2151418ac49b030f0dd444340ff82f20cb437387050dfa059c37b85210a3a03fc18a833b030e1a74257433b983a2ff4316833a862b05e429d831486771d143a98baa830f148428e8c1b183a2ff430e88790bae061c26d431581fe05e419686e709ba1874384816d0dee14843a187470a120c541ed83e101620cec19e8bad15864b544c3433d865a148420185d7030e25e219dd59113110c560bc832d0dce1d0c07f861d0e121c14a0f87990a120cb430e85212b26061c529832d0c3a18b430083150a42295c61389a8862b18749498ceb1bba10dc6e741879b02377c6e99293086e33b207fc179065a1b9c26e861d0ae215bc38487050e0e1bf40b383110666507c3cc8395110e061c23e918701fe1d0c3a38c6d02062f2c5e78b932b3e4baa081c32d110e31b461f8d8081ff0cb444386e70a3a146407f873d18da2f245ec8bdd0bae360207fc141004e187430f860f0a4219649b28233020634a46e28d5f19ca0354220841d0ee603fa0c3c69d0a76061a188c8ef07c1061e19984b282f30cb428e833d02f21084188861b0c3a061c67083331986507c3cc85eb1792301c46e85b71621061e0bc833d0a3e14746018395065a0c4430e85710ade0cec2108179067a14740c385eb07ae20246038175230e100c1fd897d179201ec06841878c3e146c28e936b030e0bb43578c33170609841c88c34862310840bc833d0a3a1864188831511ca156c5f18c93072615cc33b84cb18e5156e28e8179067a0cb447286190842162c8f68c072aee100c1fd897d179202c4199837f07c201e403d8d20862b10840bc833d065a147418a858b08d64c845e44315884218641888179067a146c28e88e50ab50c4618a8313062231fa2adcbe32b2a560c361857307261e640c5855b0e3d18660bc833d19850cee0bc833d0a3e147419d8c0288d70cb42c58c6c867710840bc833d065a14742358c9f19920c5430e847306660cec2348bc90c32132c3cc4619865a17bc63b8c6c88d710840bc833d065a146c28e861902fe062c1eb83d526d6132c38784d708d6239465b4619872610840bc832d0a3a31cc30c870f0e22186c1f083330f5e1fc410788de8f5f0c4c19685730b16296a30cc51b065a108430c8c7307260c4c3d791a50ae51ebe0bc833d0a3a239230cc61d09ae05f40c0880926d505e60bc8421867a564a0bcc17907fa10842518179067a100c8f68bca884346ac0ba81770c161864918921302f2108426e833d154a56645c9461987fa05e6210833d065a147c28d861923564e040ba817702f225ec442858b2aee31b425f89610666507230cc33d0a3e2914251833d144e128c210833d07f61864306832d0946221c29e851b12fe) (ReplayFast.packedGroup 6 0x41647b8904d252e4a4c2ba856120be416c5bb859520aa0234308905706f6394c0f38a352ade1e243c287511c390236230859506121a0c21a8611011a002417287dd0e9a1f6c416882f104a33bc32047f5877e0f1c1d980310eea416c2bb834920b23dc48269045252e4a4c1bb83750ac2417c729905703ce1a0ca96878d0f1220b43a885c50bae465421a8b7720a91dd6a9d8f70883b18449d6408d8c2216542bf84610d0610743fa87f30ea2212c66d4031877e0ecc1e38031002a007c3ec855f011a103c5d840f9848e32ba046c031002a0c841a48ac5011a0efc82b905520b610dc07c408d806200543ec858b0642034c56280ef077e0dd482d8cb9208a2f4452d80970ee900c65c98ac500ca03bc1df83b3078e2eac5e98483179a00c418f88870642023482a4031878e0ecc1df8ac517262f4c2418bcd00622f5a5e9cbab158a0efc5e98bdf069203e482d4be58b1619725efcac500ca03bc18f8887064202348308be520c52f4e5ef8b93077e0ecc5e94be586e203e25efc3bf078e41625d5cb93158a0efc1d983c717562f345e883bf20ad2f465628031077e2f4418f8bd7a0b60dd482a9045146a0c3406b804b14b61e1c04a874a97a3162c82f844320a92f369258bd108d22f3482c8ad520a12f468278ad520c92f36925845f179a2b545e84bab97260efc1d983c7086e2eac82c8bd395aa41325e6cbcd20852f468238bcdaada4efa5d5c3bf20a92e4e56283bf07660f1c2b585610fb20c7c0098bab172610dc5d8d059209a345c82a4bab877e0ecc82d904d20ae28d41cd83750f0e0f348228b958e9a42325c9c3bf20b62b142b0831f069203e62bb8031146a079c3c792cf0eee1d8404b8073001203e2562c0ef077e0ecc1e38ac51726394c1a483bf106600fc1bb905b20ae41148c785830b2a32e482f92950d061e343c4882d0ea232743254b939ca620cc01f9057231e113c82f4b7b8c3a2b5625f842c958b0c7c99583210abe395c72880130016345c72a4ac384665092560c193012e4bda547d4ad236d29ce2af856b0cb9296e0f3928e94af162c527c349063d29362798b729483158494b4a39817e08420e0c7a70c2603543c2874b0382468251bc529260d28ae980823094031c9490a498b8a0248924c4c3f729d1261e30880d7251925ee0fd91f882cb00f4aba40cb86ee4ef2062c0c502ca032a4bcc72b0f8a1f1c42d88432a961a4a477c8ef14c20fa451d48ef87ce5082474c0a12a7912f6198931d0979237e47489c311be082c481897b148e23bc52582d1134e064c1698a4d0e4a499c4bc49858952484a4bdc20b1206102c16889a7032625ec3d18731040a276497889c292f70b4427d89a692f3484c2548a2687974c3c1e548ef91d2270c39585b50416240c16889a7032608144ec809f012e100c96b91ea90d3100443448ed8e4a52aa474c20d1491239e2ae85670cb9237e10289d891bb102c94c921a919f19c435648c58bc622c6398954908164f62444c4c1084d22167168f7c90d717cc9f0484da7ca2b8a3b9c7731e9e3c341db8f3290670dec995482ba36e12c2187c30f23ed201e1de83bb1e151fc606d95728fbf036c54895728f5f036c59447738ee60ee41e291448ee743c41df90d28dfb1dcc1dc86fc8ee743b41df90ce8ecf0edc2a24753859608a2380d565208208ec7c946fd878a450237bc033036e1d9c04c46678cce44dc87183b91e85199e90383bf076e3c1230cc297143d16660ed8b1485d30ba4a78911107663caa174d1371e860e9c88f42dfa35e4602132c2d5055d07c6687902f24f106f6176811725820146338827c801b0ba417682df0d5e30dc333823305aa0b5c6888c911ad6362c01985cb252a48643c3878f03ee1e743d381f10dee35c4028800d1a6a095466980d5234209940de81bb0eaa22c446288cf028a0bcc3699456801b172c94a87870f3a07c43c588390f1a1ee43c787690f4e48640fa81f70b0600cc0eb800c80a31bdc6b88c910cce08cc6b592950f0e160c68885cb0066362c35782eb05da347c9e8824f0c323564669830d0c22110c8b98050801b172c15982b50c26098410c800d001203642cc81710dfa065414c46fd8132066454746f79a2235ac2e58c911b16199c11992950f0e1e740f8878b10721e343dc87a70d5e48640fa81f70b0600cc16b8c3705be0bb4174825104b6095c68f8cd31a6a0acc15a80d503ae098410c85590c2a1d2c0268171028a043a0b8c1710f9220ac37b8b7b2562176237bc7290e460a6a333c6670dee08ec11e823519a635c46a88d348def199c35782ed274a34d40eb86e784c22b52333c2eb05da0ba468f8ce927a2320c9a2822b1ab200cc669860f0886091c62f93ac8c33034c17582ed27a208a41278d5901ae334a2b7c5970b7d156e17582ed049608a22a2c31710ee0ee41da8f488a47148c7dd90e30882451a291d43b089a10dc86d451f8332242228dc08b0e95132e00c95868937102c583446b8b0e50f4a6d442187fe1e8a19dc0d70886184420f432d8afa079c51a92fd203d05e60d0854a82db13a4435413b8cde11e207fc17902760cb4290852301fe05b4443957a82db128c51b413b82f20cb4abd849b0276059e19e858b0a8a150c0b9873f27aa0cea09dc46b065a55ec2c5817909361f6400980ff02ce46ac09d87070e0a15ac30e839b2721)) (q (ReplayFast.packedGroup 6 0x19844558897052e417a43fc1ab03520a8c6a54537804207cc0d5801d0ac606a42b480171f920bec82887dd0a6e21fc1088c55055e2ffc0ba8dbf068a464c642889a90ff14dc8288fc905f60abc5ff94532a1e52ca29bcfc905f6225c7e490610a6e21fc17d802103e6084445383f5055e22743b7c5eb237114de7e482fb20c20a0c0108dfd05e61f243b7887f03b214da830d06120ca52e44535065841e22a41ff88a6a0c341440d481ab0fba15c42b1856d0ad2228c4538485113d25e62da8978a0a351247e4504f804206ec4494fc9804206ec449802103e606ac0d485691a9651547e4866120a2083c10588bb01fe413c82fc02105ce06ac44b88ab112a22a439993710bc616d43e08827202e0ad481950518352007400b807d1c61413e44b829111213f2601081f3035606a42b4904e9c5f3f24717504f84f251540be870f058941363ee82aca08f076c7f450439da2076c77b4d4f8302353a5ffc1ab03522ffa29ac1970a69238e1dd88e29ab313b46ac4d5b8bc6356a6b2c57d1ac9089609a8224843b0a8c10e488984b64a42312c6251111171e2be85c68a3f067428f47358e6a54d22adc0e10ab5337607f8cdc9aab03fc6aa4c6381fe318a6dbc0ff1b6d36c607f8db09a7b03fc69e4ca581fe32926ddc0ff1b75364e07f8d929b5303fc6d44dc181fe37026bdc0ff1af536b607f8dac816f0c3c0f98021016d14d63938534a0830c5c8f9503f83ce50fa80fc5012a05401e0f391ca9f7b113c8a648498bc62122770d03f00623b827d6c0b10f3128e60f98a38908b13944224f7d8f920bca440c729272634ac4404f7383ee209a0fac1f50ead37f6a62889691d7546476a48e5824a21a2471c3af078e3c6a45dc8bb035254940d49520917706a40f29524917313f495548b79fb2076c8554849a96e21249b844df89be23ac47288ba89bf238c45c84df116d238e27284f711c5239627588e4911f0a5c2da8df0804300844474313862637f27b4c73f0a913d960c2820298ab007400b807c80433d942b680210736158c62a49898332262262ac01718a93d9605d85f728c128062018a009e4b0ffc6ecc4fb255517c62f882028dc33764355867105511b7e37086f10dbd089611282c49e3f17dca384f0b88d23fba769c5e11be12c6634b869d0e3d1eae58c87aa9d3f165c2be81db0b8139b65b4840b1275232e46585d71199347e38a87090d4933ee33685a690fb3eb443e8cfb1a3d020601f80809caf1ca49aa82f49cab3a7c72b8e5506be0d3473f4e69a262185c82f4e61847a4eb272bce551cda0d4c7384e5586b60db41b390b09ca3136c26a86bf0a3138b6aa991ec962f2c445388af126362c5a70ecc4905e537c639992a69bd3100c1f489008637161418d498b832e262a6efc35d20e5377627982e09bb31cf43524dd39cc20d3c7344dcf86a20da48444dc9991212b23dbc7b70f1137168ef937e9b57184421f93ac8f43175c3d044658ce209fa0b4c41108ca05a425d4d8f9b1e49a486383b31e19134e26981731b2f1c142a44d8d9e0236347944d1187ce34426c6c43f1e6533b61f98cec9b171cac6cb4d819eca08f47b443d18fde1efc1f4838907a24ae26b8d4a1103135b639f85469ad710dc86b49898bc226226b1c4311f11357e1b590b69ab71ccc304441d80661072560c40315812e0604b8b809ab30e248f14d51a6ae4e1a6a7c1830e3d352e338827a9a6b09843f887a92322013a698c7ed06960d848814d29a6d234a469890be9a530eac6944d3187663c12694c3c51e3d34860ec9006809f166c0274d1f9f7a11048a44d1189c204aa67dc4832a1133e60cd9189066133be13981d28627079c989430f86260c3a676c5e1254133ae04b8d3099d3439c73b835d2169339e2f583da87c702ec1f1421d843a0142672c67104f64a2ca2a4ce18c4a109a66dc4a72319334ea9d816099930ffc2eb929a99870a5c5114cbda10609047c94cb78caa1aaa658c1390125327e865913908ae3e8a64ec19709ca49f2649cfab088244c2648c4e109f613cc55c4c8b8b4219bc9f04c8389f213cc58b43ed87da2dc263fc5eb19f531f60d192cc97a32f44a8983bd1e091d7e2c4875e98ef187432e4c739f7a08f47b94c6d95be124c56e4c698926270a607c9af01ea27d2603cabd174e301c98d8c0e98bf1cdc35642dfa3460b7a621cc010d061dca61fcb0907ea2c7261ec403226130ee39f9230986f09042268bb0986b18742164c338e2a1c243564c278c9a19442b9475f80761d7a611cb710802250260fcdab22b12c6e2498485163530767c984471f19306660c8fbb08963f1a60cc44d08ae457260bc7510add30560af810c98270efc7694c018dfa3d2c37e8f2f0dfa0edc7844bff8ce20a025fec66f08f92f7e7c7844f21dd2f5e25f851497a70fac5cd4b3387d62c1a055c0b101560e6a497cb33125d2f461da9510942f237c50b4bcd886e4f2a5d8c58928812eae8e791b69727514c03e4b778bd65222005c32100160c7a562c73f094a4e02412c403273d1fd636b921f0c051f7633d93c48fb712fca4e46c98d920b12195c5970655077602481dc882f012c186874d0e96105c9df42df85be49220eec1dd00e500c61e283bf006240e23bac5d1098a0e72320d55b085902362629538806300c404683bf0ee902363fa830900620efc1d983c70692) (q (ReplayFast.packedGroup 6 0xbec156442f8f9e1c2c38b842f0d4928a601693f692df28b4432c48514511f3e1b88cbe8f57030c80345ad805a07649c6442f822a32fc05183af9a7616b20c6c6111a35060e2b3865a82f714a42938c4f223a31aa08ac233074603cc9488115048e320208ac3af0a4a14a4256838d022a0ebca118da7199610bc664818d02f614ac1bd8d4319be03444b74115871a31bc0c18233197e1eac0ed944b02291eae1c68cd5197e10bc58f9263069e1d7a217c3af163e0e340c182330a5214ac3d5924927de045465f8c811a86011c123842f19aa498c43287cf0fa21e4c3a88d3f28720bec12f93c28f570e343d58cd69a870e3463d8247188d33561c68d73048e335266fcd4319bd0ebe11983a301e64a441d78c808f57091c6c843af9a8e0e3438587170d4a0ebc3d54d43871a350a6a3c38d048e378a6a1c2471b850ebe385838d0e2e1a941d781830466350c97281149a87076c65f438d87460e3269dd1c9182934de2198d1d86ce1d7a678c4330ebd3056016804903b201ca58fc40f245a4884664418981c230520c1cb1f0e2e1c2c3538dfd0a5206340c4852502f6060ca3484af1a852c7e6fe8b1f1a3a08cc1d180f303121c5c293852b0c3e028c0dc827f045a007c37693fd0abe162c1cf8d371a8e0eac69d4b1f847632041d180f3163708cc94847ab8a4a14a467887ab16362c7a47cc8f9050a23f26fecdfd048232026fec3a301e61494293815f0a2137ae292852928d1375e94481d29b7f09843f84da588c233dc9fc93b69b2b26fc1488a129a670b1416e4cf788c24742671c03327593326293852918de44746648ce28c93161c11e864894f316cc2db8a78970b0a5c5c24cf18a4a14a43d58b1499a300dc7394cc9848e375a637c3af19e208f466843af848e08ec69943a398de0e8c1dd83af1b290e8e6d283a31b7931bea118c6f1ade0f1c64a4c6f87820f0c6624c6986420c7c008855d0685315628392a28d531c5438485f30bde261c354416990e21efc436880102d104061f48100984f091ca414be3848e3b2a5c0c52d21812c9e27c82e0930f1954327811091b3276424989e091af272463489cc91ab40bc687425381c2094c08548d3848a261a468c4f909da2dba45ec78728f522ee1238f6a904b1c942eb8824915b28d43c387890f261d4469f825f115922d67db916d1f1913c62eb94c0897713c425d48b389f62e02456d3c30b812236011888c90d7018467b43dfa0160f7c43594850e120de49c0486b8162402c1ef886b07b922ae04b91f0915313e421048a78ada0582451c12d02c11bd606386f526121daa450c3872591213e05c80248977049c25d87f9109d227e205819b24751d6e1fb90b881fb000400480fc865f1d6c197489d9d52438c1b1913685830b0416e43d189da17841e8489b951e018c93c48978e2a1c24353489589f233222e2c0412769170e6f5804e8a9b17142a685c2912700ac039488b8b3a550a187c30f184d059618781648d870c3c3614137861e04da096c30f0259220e187955891030c3c96c46d3861e55a235dc30f292115ce1878be2843f0c3c10f4571861e48f22b6c30f265915a618792748ac70c3c8ea4547861e1aea173c30f230909a61879186804b0c3c0124111861e15ca086c4ed0bc2175c39286b507a221c436b402382220b9c12f802304ae5122011c2e704be044417d8023055903fe01b84de80470b9c12f811101fe151c011944905f60a0c16b82c9112e222c07785710ac615b40d48569002e065417987c50f6609a4451889f112a22b435b85031cae113c86a88a7094a1f647ef40238a8e19f408882fb050603fc0d581a91102008c12a8f611ec63d4c75b8f51252a15fc30987870f1a1e7441693c70c860f1c369889702220a0c17a87c90efe4a1444540239102008c0d48017021a234c4598f611d6e3d440ca929505e61e1c3e4879d0efe4f1c1e392849103008c00b8233021a224a2a3c11105ce097c16a944889bf184c73042e79102044407f82e7289215c42b1888311361a7c350889118de15c42b1865d17fe05d40be81a903561f742b880230dc61bb492584d70a8e137c7e6823b1eb9226e07f8023002e226c0858892913706ac0d4824704763f42449c1ab0352465a448c023002e042a441c881022203fc44882e7846621fc12a825711360b9c4414881822203fc440823304aa095c44d8883077e224a441c1ab03523b3c75b88831db9226e0d581a91f9e3d84808888381aa220c40a489381fe06ac0d48fff1daa3f2c7ab9001252a0354441c613164d22063fb811181fe06a445d811103ca3b641df900c8a6f1ce430642e791a20b5c16a88d7116a0b9c10785d711a90b9e04b88828573079476c41f583ca4032088c1a91da23f641df8fd481ff14dc164853701fe0b5c45640ff81fe083429b80210376224c44b88ab0a6e03fc10782d511021f040d581a9209e1f7444587290f76008417385710ac615b42b488a3112a148433286b71ee60ae207fc53705ae0b5416782c901fe00840dd889305060ab4456889d035206ac3ee88970e520bd43e0889b0cc20a0408881f50cca22820fac7bb00420b9c46c88bd25be04940fa82b891371ca444d88a8913b076c6db489b8042178c9ce889481ff008429b82cf059206ec07f889390fe224a07fc8bb01fe00840dd8893004207cc0d5856928aa) (ReplayFast.packedGroup 6 0x42ce0ed8ed6a14f412c2894f2385da0b9c012818f01d20a02645cc8b0d4d203609b880c87430e847914aa589fa2a92733ce6703ce429a739c1c52299357e62591d29a6314a47394a7b89ee13d453d47ed9702195a1a9c7ed06a634c4859835521c10d4ea8583531abd485690a8291052a288290ad21513ed19de01f9588867319dc19c4fd39fa6076c83f521783ae403a90ac29713d14836a8f909907723bd2903c2eb031d47fe3528257186501b6016806ca3e71c3438e860c9d4b1c1c75251e5874a3c8a8f1c6a727661ab26d9c57d005a36ca8efc55d0ace195a6d9c1e71b65476e87e90d1069e4502743d21723b644241b78e86a3b70d541ab8eb0a3ab533415748d38056234a8e5c39b23ed4246a808a1c9ddf3bbc8484b4796b649845a351c98e7a1a9438c91c89cc3011c730818ea3931cf4352918d0e1e214a8d4c9b7137a3f4614989cc96771574a0148cd97ea4c0c59d48c98482090c7d548c19fa209f2457cfd1050114d646088cd119214d445751a595da1adc59046938e561a4a396c72d0e4630aa8cbc99b01ea2742610c9dd260628ea5dacc2109762ed244ec89d232e39ec1af8e9aa32f0d9c1b690d08d8b1b141625195a5161a9c33881d4a0971b2c8254121803204828c4cc612495461e6078a4897572eac8d74c958e8232528c2d3672a612a0e9b38a830a0a2cea8b9c047068945be02f81cca29b067c0b0505f8dca417a8a4d2e1084d3bf677e94e506d252f2238c471031d4446888837ea23f09fc140911d84920aba88ccd1f1866261c1544fb59f6a3e02888c385094e5222881c7370e3d43ae15182710e92068c0c750e3890651da86bc52703a53bf677e8f0906ba380a863c273074543060d382ad04e2063a229c453087142fe21c845724c928de51b8677022142e6650870106c232e285bc4571e890b6616c8a1686730ce42d34f119e223832593cb4b16da2c9c5b450b5861e225a177c2ef1116482a844d1450d0a450260fd375183d41ce25687372acd41a622084571e794196073924aa0c33aec766843f1d85417e37583a29de73bcc3418ef69f3f521c7cf43ab9d763b2c1d58ebea0a3057429e81a6a09f1134227844921d540d644583429fbf1a1487f835d1d393f4633c867502213f261ff8fc89f9b17441d14fc98802263a7e0cfef1d053ede8c786aa9f6b08ec81a4faf9832438a7c9c6990d3e0e8a7b9c37106b23812090c01f02413dc611e8ee28cbf1c2c32f4f6b8d361a8c1d14f63a60a409a6e5d20d1b9639ec1a78e869ebb4e8c7784f059e82519478245478b4e151a238c37f08e20e127a9c6710d4d33be2d18cee9ca339442884e6d8e1e1c143534b6b9cda2daa7a8c35d1b653b4612093ba9ce704840c74e6188e20d026fec407169d37e6096818e98ef162c63b4deb920623dc07a88f09bc715f42c18f4a9bc302440c74dc3826e135a6dfd47f14cd36f62c38037223136be36a846a9b4f09a423d4da3a27208f482b4d91a96224fa5f1cbe31e9d360e89c8fa322523cac6b091369a871c2c11643ed9a86360c1f783ec9b07350c5b2840516c513462688d738ba20e7a6b7c4cf1a9d358606b80f898e731cc123823b20d1355e6ab8241046a3dc26abcf7b047640c26a3ced503ae3bc26a1cb5d16aa0fcc5ad47edaa2a1fb269dc4431d39337e1ba8f0a871b140c1c64cd7816e080a66ac2391b7d017e02f805b031d332e1f9890881db03b43148ca899930da40f38bb0998b012c0f4835d11251eb62c487ac997f49e421548038b0a200a659c23f1b05329e00f810a993b4c3430e84a70cb5046623e811902151c6e01e871a8873327421c8fb508a23e2221cc43908763e4a64ecfaf1f81325633891fe9903093c9484c7b848e54ba63cc39b0732174426b486b8b0606c2023c04710d531be02392429117011c44548a7808e229a58cc04716311906023864098d7011c9934a2b808e28aa0dec0470379319602394c698bb011c62e4c61808e556a5c0c04726d5214e02395449043011c8b7471f808e558a38dc04723511c5e02388208e17011c980456d808e4d6a073c04701cd14ae023856c8a53011c90e4201808e0802293c047249d14960238d60891b011c8ed43a3808e1c7a0c7c047031d0e3639194268207049435b810285b328742428a1883771cfc2528da2822b159c31092c50501011e023811507720edc6624115808e36f41e28ca681e706ec054404798c21c2c1c68717008e1a9408a8cbf10a612346e1868313ee0e8c07985250a4e0b64287448d90a63184385838d0e2e011c352871b0c1a32fc292852b091a18046fc8683170253ba246c85318c21c2c1c68717008e1a9438d860d0a4a14a4246485398c2214c023c833008d2f061078bc098c3355c64a83bf1add315e1078936988f166c3c24c4583ca4fda051c009021d011e622802d0146045465f804703ce4954623942e988b311462b942318c231e41d28c64988b31141e28c78988f0d2433e93f68147028c429cdaf19660efc6f0442f8f1205ee3a88df4814710bc0518cbf06d63192051c17b18f637ac33e8cbf01463a7c640883682f714942948853188e113c01b927718d6184c308817a98d704549d648538b0e04549108c6b0c2210d4637864710a632063c88115188a4a5463c4c6f8a4a14a493b4c4f824e3272217c42f1bd52c7e230838a8f9f)))) (q (q (ReplayFast.packedGroup 6 0x3a7a7b6c1ab04da37e2621d451183b09b415e818e97fb033c29f807b019a31aa2ccc1db1db6180476a453f86f2057468f8f190cfa19dc02c82330546460429f926b04220b5c12482d5040605dc96685990a322b467c58c1c8b33016403e802706f219dc1a4866718021dcc76784df1fae33447b6453f82ba514c06780cd054646041bc8a910cee19f410382d70592095412482d518860ccc29f818f08ea21f428c84d70cce30043b9859915a114fe0be8bfd01ce14fca6a91f6988719dc0ae824904aa0de4a2982a3230219f4603c66718021dcc3bc859983b63b3a29fc09123ed0e8600f931b031d0b7e1dc83a083a34404603415d82ba0de40e893810e0e081c8178315055e0ab433b838f04aa09248ea911f022e199c600877323ee310c2148ecf10fa16620e8c15d26d60de402c926b042219dc15782ad071e0b5416b8fe319de09c40e881fb0b1a22343338c4305be21dc3b38c1d1302100c60642df8b4a145c36183a30a7e063c26184c705bd4dfe06d80331651430656581b682bb4304103815ca1834dac86082af055a01641088fe384921f749bd8203030a4e14905485190a20ef47f1537b8bee5222860c2af0cee01640d48cef205e16940e8820703f6132c92b838f05aa0b5c164858d21821d24819813ea6f33a9488f536ba6d60de42a58175055e0ab41248209205e3a94140536b841205761bc8677055e0ab412488d528d2199a0abc15d02ae063a9b4c3f929ed2c361ee88350bde2c329adc5d116194d561f489c0a68f04dc26d4f238ce23c8a9a0c6c309ad4cf638c870d0d490b7e16f902e91970bb40729346851f27dc14789b68a6b232c29a533b845e516462e5339932e30ac1fa8bf895d733bc96295070d9a0e8a072c0e515d54cd68d7837919110ce619c90bf8c8240ce36183a2887b42b411e9032887342fc21c845508794cb639f873b0cb1233e39f88cea64f121c4e25321855e0aa439f931d8ce21a927cfc9b9050a26f27c2c2bd02ae0b727bfcf7f047640ca1d5c3ab1f3e0ecc1e28f84a2034404a7d4cfb839633ea97fc57d25fe06ca98dc2810272367a989c5cf072d4c3e56c8dc715bd4a26371865ca40f345c2b58ad49adf35bc94440e981d20394903822a95c327dc5708adb0b6a2d72570c5b915c14c262e7839c940f0a1c50349fb85220a1c4fd53078e6e1a9a7e6c5190856135a1cfcb7b097e007c539839e8b9f173c7e64d73a9123e4a61acc3517f91f36a3887cc99ff35cc67f871e97e3539c8b88bf0a60b15cc41a512796d243545a545d18b9e17447b54429897e10a26b3cd6708020ffc4944939a24e55ac49c83f3127d485674f8fcf8afa0c721d6c3ad219d2d965b883e716c936566ca89ea8fa73f3c3e951a9a42a46a2980d10305514bf63718a90a5ef1c7c86b4ccb9216332c48052e9a6621cfc3558a910e3e0aa27e7c291142d0a3e14789e49e430efc1d28f209eab4d741cd4ecf95963d5426f8ece959700ec5654ecf9d9e00c47e74b0987f60f9458452e78df64baa3e6c7cd07451b1ea38839b07321b1c7c952e5a8e24b863ba83a2a5bf19c410f52d9895e4b5e8db87db191118664e5861914cd4406a7c8a60987f43847dc845722b52b3627b84f515592b2e01980371d752ace22780fe95231c3c38286a494f31c54388862b0ae529de5488cb2923329e456685b914ed1d6e559891907ea2b2a24dd101187e44043ad849aa5ab15cc1f04227844e26fa964c175223d195e13d86750cad495e00a9256a58f3f5c8704a2983ce28a2469c44311a505a6274816894b313ec52c4db386ba36ca08ac629022949de31392768e5b1cac39647b58c3e1ed262ac73b18a94b0601d9378a5530fdc95452a5897e157c1ce801f0ac210b2293c1b90a4d4a762d183a28feb1c943fa52998e564a7286fc1e92ae141be33d906e843f513c10f507da34640ba668c59719a1413e69385be817b02f40c74f8b8ece21da60ecf8b209e30727c5d0df21ca11547c543b5876a41f25c2cb8516f20a3c5d448c991924e5a86ecded1e45219686e8a1c8923124443250dd93e60a444e4509184fa513c1734d11a1222722460d04b05b9114e46081a904f10cc61e492a5066110f621e845321b90ed694c83b51a214ae61cb83990aca4a9e00c91f8a5430a5c4f0528d852e28fa8d2cb21234a4a3294dc629255e473a440d44f11014a6684e907707824262688c3bd1dd91f963f28a1c961f27ac14289fc960b2c54a7f8af095d703a40c74ad195d62c3c5828ad11a222c42947d36705c1483639e86a6a0fb483483e4a598a0214146054a0f832a4a32095ca3b13ba283c52c8a5f02554a3639492e8a503557c63944c989921452932c26908f942fe93290bf250210e2944c0e70c8135c63938d71066149f63378c5e946f28dc1d15277857e08aa93ac091073149a602f91f89c6f0afc1248c5c9bf3067c066807900f637e2690ce3703ce3482933c3551d11498ea598464a4bb179c2f49118a4ab076c7ec524fa146079c73252438aba1f6291ed201036d48ee2f385e9246f261c44b46af8372073c293c6af0a4d45ce4459172a45b131428748d591aa1f727f9c1e703b23fca910c09100494536085914c844f284c14b8a308447088c11382a889fb2c0c57e84fd14dd03460d180d0a43f04dc26a4ba5aa662e92538d37b14e148760be809305cd) (ReplayFast.packedGroup 6 0x10744e581b1041e008c09a90eb2a1a0efc859441da2ba3eec8338a77102906ae0d585d7139e16d40d8cf41077e44d20d5d13722b216d49aa4101820229a42eb8a66820345747dd8f43228e110c20e40ff81e6057410780cd00f604ac119824904aa0ab41038535062a4e0438483e106fa1c8416a82d70592097c03c83490506223409a90eb01fe04044e581ab0b3206c44248031077e3e9c8a185a921f521267648f4d1e2a3b9c2d4c437163d166634182f50b320efc0ed90008b33076c76e42f583b640420d5c1ab0d06076c802410189ba1f6428a857505ea1f1c42188c3020206c42eb88491ffa43ec6ad889f16bd06c67e184370b310406461830d0d0616a42da81b113824d543c381011cd2346c81448c383561a0c2da93552261227e94c91eb166921262eb83e9077e2ad4a658b908b3345948848b1f20d906ae8968f39077e453a07fc51514ce227c07f8599086e10d40d58fc70c023f122cccbeb1092304207fc0ff0b323ec42279150913f2c2c59288498bae040207fcb150b323ec48a880ff20c516660ed85991fee0efc80147018ee62b2c7eb8587036e1e1c3d387010fe23b82380d03b19663e2229ac2d505ae03cc28c946910920b869b18a59135903cea29867d04aa0924095807b041e057416b82d501e60b84253866f027622343798bd7109214d4477839514bd14d67d1913920ae115407f440f8046230a170c0f305aa0b5c16482a328a6092409580cf019a083c0ae870105c220d438a87110c56103c1bd8def25aa008c29a48499e7e44cc1df91568e03039ca798d3081e7057424187010cde03cc41a955323fd1d6e80f8aba81e70574241870102760b5416b82070546514c33e8255049204ac1c3889f17ae1d6c424936301e5227ea29887d841e23ba424c449088e3eaa079cb1117062cdc0798be68eb744fc7d28ab320b11c06241815d05c220d4207c7150e1247fa170d453111a0b543c082a3040e4e8416b867d04aa08cc095838700f601e406780cd041e0d241418135031e34c409080e718f21374477840f0e02287c17982e10f8a2e2459c8c1b163a1ecca2e47018e02175c511470185e60b843e487ef0bae233209ac13724e904ae09582af0552223409a46c7894e343a09ac671026a1b1c42f413580f601e406780cd243a37e40c782dd026a32c4012412b85aa04aa364c9df1a8a28f2095c12b0d8f0dec8fb412b82ba04ac16b82e9055a033403d8079019e120c6879469111a48740c781370a2e0c5228aca191442122450b412b85aa04aa207cfff22820e866688fa884d3113c898412b819a01ec095817d01260e844468268874304ac0be94530f020a8c12a80cd02ba0f7403d80cf041e0a0c69880e7081e13548fb837b0fb20ba4548855d05b21de4aa8925305e6081c3e483a10f7e06ac9478fbd1576302c5f38d591805103ea2982d70a3104ae0ae812b094e01da095c2a30256081c9d0412b82ba083c066807900f6514c067818f07ba0a0c8fb837b1a3e0ba410182c905ae223409b83a105b24a3c09543a18a2a414c2e683a1077a0fce1df83a722410e8628a83a1230a2a0c471859910910e867908f48873f440418ec9f307e627b2160c637139d07462c3916483573d5c0ed8fa682bb19dc0ae81d10356132c16083330d8e47da160c15d03a21a7c0d582c105aa0aa492b82cb1b3e0de461d805924d619dc18e821126f63e4c911920b040609c40ab8da1073e148c3338c0110ee1804880439f9206199c2078876858306ac0ae81d10582095c15492570d3e0de433b8333235e18741d0839f25fa1944a2f8f92873f1a7c8d7861d04ae1a6416e842d20964764365826b03fe310c0d38c99073e47da1d0c333099619dc10891790c190b060e88257055201640d592570996057434f86990cee0de418e821126f63e4c97e82c11c6e0b7491191d90d92321c1ce91a2863b2ddc30641ab82ba07441bc8059019a033c03d831d055206ac08f91af17fe063c0738137186906ae103805903a2033406781ab063a0aa47b6815d00f61a64817828102fa045c8a682db205e514c4468f23243a143c1ca84c51ae506ae103831d05520574a29807b019e03340e8869906f201648178701035609b41d08f228e0340bc33b87010cce21dc3b388510ef11c06376853fa14e0b7218ec25703a305741bc867700b23c6429f82a925d219c418e926b04220744165875b0666047c8d791cf050207ec0ab887712721d9c380475b86f2057478c831d04220744165805924d6347c29f82a90ce219dc3ad827104d607ec0ab8ad113de1c043b38cb88eb7084492b8f65050208bc2b3920b0405103e201910083a3016418e837902ba3c64108926b1a3e2a4429f82a90e3e1c8488192e90cee0a0c03282dd131a09ac82581d1066646bc207887d19722ac43ad487d969e4d9c49c889f1d9e0b840508b4883a30b7482581fb034e319428c887d13de07443808cb9194218042a24b4f95162dbc5a784bb16e5263633b8bfc8eb71d6c99c898d17360fd45da4b9b97de12ec5ce498d931a12ec4ac4ab199960fdc2058bf515622e6c25d8bec913f24e4767929f169e227c5a84ecf926a0b8449f4bfd8a3221dc3b388511acd0c7606780cd02ba0de45488d1f0a7e0aa488186710cee538433e8349040e40bc5fe8c4305ba3db43338c010ee63b3c56581db063a)) (q (ReplayFast.packedGroup 6 0x53aa292c23d213d13464fd89e905162792264c9eb137e0a1c4fe44bb937e28c414a89ea88f746bc8c0847908f6168c84943a983e2073481781cf023a5572072c0e5045d0c9614a8a068387100c1ff893e835715cc1ed402380460bb4154825700460bb415482ad04aa06ac419933c835700340e183b9078a36e208acd810476091c80940ffa2da03fc2248d6281ff45b46b588b48047008c99580ff022a0ab401181ab0fba12c424786668357008c04282071c4240bca8392c5106a15948e54115a23a03fe0118085019e0334a8e8e212a1e03fc34c8115035600f412c943721ba0aa2112c23b20b506ae07f8023277a008ca8e8085019a033c07f81150d4231f41038225035606c6376841c8357008ca8e82a911aa3684042820f0cce326c88087790bae30042db8523144d04fe6818280822b09343da8c1d1b3d03fe0118085019e0334a8e8e212a1e089407f871b02a614aa07fc225055219c408a885f022a008c04282070e6e0b3411282a90ce20c9406780cd041e547409f811f01fe40bc23482812676317440491f6827f008c11282a90ce20c946f781151c42021439b82cd05b6033c066951d2a1e12b49518c550dca31940d5813f22e618ac96a8cff23ed06ae136818f057a04fa08ac2250552008c0428207019e03340d881ab235e047c8378115255e063a0d5c023010a06c463e8225055219c41928339004602140d88c7d044a0aa433883250cfa10741548023010a033c06681ab02ae09c460341b1804608941548671064a021406780cd0d4606c408f84a5031e21e420e41b18552008c04280cf019a12b495181b10a2e06ac46041b18046021495182a9064a081c06780cd0596142463281ab1bda2bac1d490b9136e06c44f743a9944e06c44df4325810a033c066951d1c42543c01f8325004a50d486e85611d0214a2112c2d70046089416a808518fa4cac19cc5190839089616b802326561a8c1518085019e0334a8e8e2105aa089419c841d0a3212941ef935b1a610ce602c932b205a398481a84a5099213441d442258046021406780cd2a3a0ce428c8225094a2c346984339a6561072112c02326561a6c3518e2125ca47da0aec411097503fe338811f1912063c94d8d6f2a0e0a02011c02301fe0e3a095c4610b8503fe011815d0d420df42c583d88047008c07f82af02561cf4370837b026b132c08091f68257008c10880ff055e04ac07f802302ba08449ae82af099604d48fb412ba4ae04aa07fc02302ba03fc11282ad1a1e047c99a837b0672495c1048115085a47dc25f841d90ee0bd63b382f486730ab4687837b0b1a4cd498a9257111a084419c82d70e910ce608f867b06720a040fe81cb217d0ce633d826b0442517c19c439f8806529a07fc0ff044a008c0ae839e87cf107420083e7129d10765e98956873f0ab4265888d073e00fc03e82e700ae4de21cfc4cb06fa47dc08083158e8612ba17ac80721d20efc78341018c1a47b4a3840ff8046084411282ad24ae132c44680ff007e01f417380b700ae0ab40808210858b0fa4acb42c18582454421b8fc4858310d42278fb082030924aa040ff858a0574011821126ba0894156825f0466495c265834906fa0b048fb839b0ad6492c12482d705aa04042f880b7004e1c043b98c0101fe3fa2080d25709960e6c2b5924b0aca0844156858d04e607ec3e6854102010b6629d90330a2d0b16011822502ba0b141bd821126ba132ca3483d90abe0e6c17442c184220b0415642c5844a0574257837c8583495c265888d007a49b412582e7016e5502112c22509523c6401182a3044a084425492cd02ee1cfc9988a910a4a080a112c2250046132c39e8f190c1a47b41bd9178844b0b5c011821124ae04ac0ae8023099608449ae81351bca0ea209ac39b0abe17441ec412b807e0dec03e80b71a3e015c10140f3807a056c0aa8c6e8047057401182af05521b1c10780cd019e01e403d812b00460abc154828328a62234338815d026a120c1bd8def18d61744406818f022e09c413682e701e60b0416d82252aa22adc2a3422589ba10a4112851085830b0445182dc81e7412c07983970e2220d2160c4dd0852143c112c39511de32e44db91270363411c600413580460abc154867110be0334067807900f604ac01182af05520a0ca29888d041e04d412f82dd1eda06c411288a3083a31cc26e89f50bae2d4c86a8b72844b008c15482af111a0334067807900f604ac09a82dd1bf2045c08541b180460aa414182af28a6223406680cf00f201ec095820f026a0b746fc8271022e3db4103838702ba347c1f081b105ba057c880877905b24dc43e487ef058232e4650860104490b0616c839f164e37746104225984e0bd20d8c10b114506ae1368f85031d04d660e8a9101e70b141129220804704ac03d8079019e033407982ad0046047c99a888d031e039c9104023825601ec03c80cf019a081c011813501ce06ac4468025072a31920d5c0cf019a039c1bd820f20ca10a42b38877258a1d9c4289355139504d6011837b05aa0b5c0798255049208cc09580cf019a0d24080c2ad04be30043b98701159610e428b84c7031e09c47ac80ffa0f2076c16040238256033c0668535062a008c0738428804703cc0ae820f019a01ec095823304920954156853527021c241f082d704be01e407f81010356) (q (ReplayFast.packedGroup 6 0x13e46024c2589e6139c27f8c2499f733fca5140ff890603fa2fac5f519f5292e1dd8f20915b0a8c96f472d8a5a1cb211fc73f149507860f088ac838308fc0e04c1f8326496a197c309065d138e1418c1e873f138c5b44217a6be0e7c10b4337866e02d26b5ce091ac7079c797449b9c62126a6adc01323313566200949e982317dc05d8c10931b26344f746758ace19d4a2a4d4fa69609f238cc7070e3134be1be838500b249aa692d0971a0333fca524535a35214d49874ceb89f633aa67fc6870d12450a674c03308d5338e7898f47065a383a670d3f3012e5252665c09715112e867628f4508863cd2084c03f17423fcc0844cbf895230ea658ce0902123a4a5fcc40307d62fe25fbd20b2492080a5aec35d21f125060fd8280825f04bc049435f92820d7c5ae496d9bf6091c70a408180ae02021edd1a3205e0f6a1f7c97f07de25b24bbc97708060fac5fb4977932a0fa44bb4ca7806e00cc760496599ea2592339ce9321ea0cb489641198ce6046264dc0e31b4d32668999139087644a2648c2bd05b914a60ac81530a5131ce00a923892eb0fec1f283fd12e931b613782bf0745213e42783ff0802265a05ac0b507c10b0e16189f6928331b44a0840716e131b62048405127d0bae175822897db05dc8d547498e764a8a17ec2fd0e910d3e1a78e4e93272fb44c9836106c63aca621cf871f4e0da47114c35858a25fc1f58be889271224482439f89260e7a53dca7b14e125968ba840307fe2592615c2af09524c82611c53b25c12b1e0aa87008eb709ac6c343dd99222b1c3ad43db87ba0f6c05c94de817b017c13880bc98433f241cf4c1da05e0a023b3c76702b630741b283711ce130760ad90cf06ce3a6260dc26d04de30460728d4f031d301e2a98ce297ff076c7194bfd9d6607648074bf583ce076c71f49939cfa0dbc877498f83b6385a4b9c91f15fe102c57e4929880e1014494439f873e25cc1f4898e909f264c2018c2a8e5b1cb43938731185902d605a884e97df34042a74beda286434c1b48e9c97cf082c157435f926e102c5ad415b86da0d7c1b58e7882ab056c0aa818e97a72d742018936976b004c6534ba19d1a07647f84abda1860e9c78449f1860e0c3486442c3891227c2072c18f058603924c4cabd1532245c4c48aae97371afc6704b9187ee2e82564c4ff0a02139c5644b6d900a0e72271cb6d09c62d9a5c4c4f916d929c65388b108eb732443ad4b858b6a18125c1c5b523d52b1e2738501158d293609984d491a3234452640eb81d653ca500c5e114012dde93d8022946f0a9c01147198e1e1c5438c8a3681d303a41164b5fa6ba460438d44858816121448241c38386308a10bc2c5042d2d3e14b89b0900f047c33d880719112d269138e7b078e380a561cad929722b7a26dc6c309b52136561884d13ed2ce683090691e063c32582cb8516092cde2818a7488cf4c8c2334af181c23172525c66f24a1234e0ba84b1235511c6342857911a5046e5258a17052627ba017d52302361d0c0178471094a2cdc2548743111a08345788d9488e3548c08d874308e22ce4106885d24f22cda59cc20d044d23e647c88f6966f0d24a9b91ed23e6214c6424b359b963bf41e383c519d12c9e7828b271c220d947014b2786ce0dc47844471883a47cc3a183850a7a11c2575d09f1df60ee48414a839506373c6e94441877244bc2208fa894630edc79484411d810ea651888f282372baca918b2707521cf408d4b339bfa24d2593c20d09a11ed633687b4961f2c3c509411b9a96119433892790236045c35686a71b3e0afc38f85eb222212b2592d2330cb92c7e3718b18962b22342f385e921692c360ab851895e348ec3064aeb87522b96446923b23712b761e28e7695a3389c22b8eaa956b42dc7624ab389f235c2541d07f1bbe397a2c0c08f0739151e1fe83f9124d15060c2921c88e33a9420e91f723da4c4c97284c70a82023c23845418c1a0dfc0238b76875300bc10684af24f254aa192c19312110a3e2a08325051d00be0178a8304122acc81783a9041a0e14a578226805f2a0c104902f156a428c73290a520f6421c01785810a8e503a55dd07f03ce397a55aca8304122acc1d48385091d2ace39e8c33246a1c7c3574ab1841240ba541c80d070a2a0c1c2820d0412217411381f1091e1d9a541d1bd29a638c44df4a77938654a450b4a3191fa0a5c4864a07a51a28522a0c541051d280e008834493fb27245018a1c92df25bc51344d189a23e7c69249fba26e3cac1e3913292432484599892693db0f1c778498d93ee124c4f9493987ea2da2466d2010365230e12d922a8f6f0ecc84742a185421edc0da449591be12544e648c18a4e49a223bc47720c902be0d180ae916b270c4e284891399227e3a192c28a4b1494818487795ca2bc41428adc90a3096c32c48498e8a47b2406cc332371202637685188be338040f38ef685df492417785f0900f35bc0c746e18dc23de422790828e3717dc38d47cd923e100457e47b58cde0d123b3d4790ece3a9c1b08e748ecf0dbc1b190e08a8f493c0f285468e3702ec1014701802234ba370c44b089a3e0a363ca2f0b6a28c2325d02f0705191665f93d08ba3121c523454f8c96153c32245c3a0fa49222d4cef31df5166684d81e71cc5151e0f18ea68a83273414489b88a6b31b44fb452b8df6) (ReplayFast.packedGroup 6 0x58e0b181bd1375058e0b181bd859246a2097c08923520b240de812f02c7284414b8a08825f06f4141808910ba04bc93c820f0c320b8c0b1872b0b6a0a5c6618db714321adc332867514ee145431b88288ceb0a5c2f085e3140e1c6c4e94163825e02245348207041e022430c8163165e178c8d4887311da141433a48738506217493c8baf0a42083c30c87252352219c3dd939d0cc209ec10993870ceb0b5455041638d6e083c04486190e4a06f4141885d24f24a8452a85e30a4219d443388730f764e743e5866105f209ec0b192e295cf13fc47647d38a0a23b233ac089235219d416a89b10a0629da33ac20f011223b430c41bd81122734141808910ba46a40979279041e18640de8af315ee14843328207059226d457385e30bae1adc395939d107a219c30186850db106f610780890c321cac141885d025e49e44e285210cca04e64e791a9041e186410382c9136a26ec2f1939d0f824acc16a8998825f022416b91a88113223409782d5011204bc16b807b00f22e4c28c4089883a01ec0448283025e32dc3ec412f85060224067807b00f2033426881bd004a04bc08588a3050630cc20e86ab0b1648d4268910305ba04e4592412f8506022491a8c3309a201ec03c80cf019a06f488182070ce21aac5c9901305961462044c0cf00f601e45c980cd09060de41bd84a70cea107426e828309a206f40128089021619c410380bf29c2401c28c8141059604bc2149013112e0f843e9901f0ee51f4e14187d31e422d2a80fcb3904861bda809c8e71b3e5152803c6ed260d19d61bd807b00f22e4c16b82d50671088611086749617083c30c83e9140e2c2a35ec007008607bc0f991f885d71c1c13782ea87130e2495486bd2531098e3088262a00b102474c500392c210045e44ff3a6c20f9c14b89209007115c4014ff183c6090407d4fe983ce01d42e34fe78b0e00b412181e3036900ae015824703ce11aa1abc35718cd3f961028022885f15f40f38a3506ba10ba7f1c57d1f93079ca084fc580963c1a775c671260d1f86775803120e11d661518050838f165c3f0874d0eb21e4441781c7036a0a2474f4eab9f8a3acc73e83651d553f167e2836706d2456a7e2d0ef06e243927ded1cf0fb9158e1d18b19264a158a7d5d279205e2a3a7cfc015064121de28f80c6850f0a1c43b4f8b8e5e1a32501c04903b23c1a466c58311990f8e18f83210aba280a101c20307c53e26737818e9f0b39b43774f798b0e090c9eb81b49a1b1a846864c1b84aa0582074cc1b01d116ae2b0855d0b550636186818c97db3de45f64f83841e02125f6c4a30666554c5f683e089e317841f484f09ef30ccc3848715094647027b6c44f09bd3d9615280229eb31aa41f04f459e46548a609cfdd18263f9a7a1d44f04f6187c0884f3fa1920f147944f3585f6008a3e9c20f0fa6232223dc2d5020d11e623d92f508f13c8e10580229e4349844f94aed96422bb453a8d519aa234aa5f7cbef1b7922f63c988bc94f72f448b44a7194f629c2786c50927053c1e01693f49e0b05cc26c4ee180b24d22744cee106b20dc47444ea789663a9a781c5d714d13bce0f38b3a82130c4c0848e3c9dc3442c1ad8eb296ff178c5bf4ab989da52a455c4edd8686128c1a34ecf8b3a47ea756cead06de499a756d10b06ae3aca746ce9d22860d7487f4e8186ba3c3a73bc4af291612ca737c46d20c9399e2cb81c69ccb173c05544318862111c89846f98df21a3262fc6ab18be1972084c3b30211374e0a881e719412de64458344967741046e94aab9c721732349d2730d2510560f281e31cf10a1e20a8291050e2de2554c34116760cfa48cc3b32229060648c8a6f155616d455440e7830205fc0734e618856097272fc1d719b1309e613907104763f1a713c589241d039e0738e269c9f079c7154e3f9d5e441c803915e9c6f162c1914e3381220e6a54eca9d1ccd389e83294592311060e2ae818296e307f48634b5196a249845b84e178e3212026fec23b00612f6e55483ff154d2f6674e823d1ca52d961078b6495fb2bf45ec8bda98eb091463a4df983ae3f92263c4c724e9080e7f782030e3651d25b2d21117e10f065b28f091e960f047a34b6596ca43b41e1915e96cb0f1c1e290e6863b0c745b24deda6d2545a5ecc5b90b6a2f62605caff0bae2c0a0e8c1b528f60742368cfbf047641aa2fec5fd0da116862d083468a3f147c6058a1c9bcb0edc70944cd899a0e626efce3906260f1c71e44cf8d5e133c8b74ddd9f860f147644dd39cf639bc1d98e029b9f3ccc1238ec09a8706644814c0b833623f2175c2eb1a85300e60584ed1805372e63c84d496c324d486a893e92732d8449c893a820b054c0824da79e8e079c7074d87859650aa6c0c0971339312662489a0966f4244387934694f729ec59b8b208dbb141436e4d7987d610045b14d738bda537a132c2d104c92e2629381d496e71c8c36b4abda3be4f5426d46c3839e53f4366929c8663066c19845a78746169c36146ad8d5a2da427f8b728d5b13cc5c443ad8e7e12a435642dfa0ea0eb40f282df157916662cc81e303ca3a621d6d07503ca0eb254ec1e303ca3ab219ac33525a92a6e54e84e1153535c68e9857d280d07862be81e09adf1d84004807291a315f46bc85c0853f1ee414f439f91a20e7a67fd0f91d2e0cb489d4c0589c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2e00683c519452ca67e98b25aa4a0ee48214b2388d23682585c73325e52bce02b9437004a49aa542c4a70705297639e92c28e331c649324147828e3aba52ac023060631ba449c3711125290610789ca893311a4214801f0931271e12f9180865f172c197487b86922dda3d8c02500f91be648f83eb15f10d8662194cf18860dbc1b046f18612311a324c27122dd16ae817837e82df480c3d8816e8aff178c0fc44ab8de21be220fc59506b217021c5c0db077e43ec2bd80db077e0e2c9498fa7078e061c89d9135231e005401f888716f63a641a4912d0b06035c21b8caf1406271c11d8ffd21364824018438b81b60efc1e3857b22860e2c7d38041083e0194324913b252e54ec9528375225a44d421a857f0f0e1e343f9882d095515fe2bf83bf1aba4a542cc931f046608f42d580308c930efc87d44ab82be52fc018941b238a192220fd0fb1d320ddca9d438b877e0f1c2bd838b083e43ec89d9135225a0dd4952831e883f0e2c22783bf078e15ec89d912d097e527407c80d500610e2e2218d6081b715ec79783bb1e8e036c79c8357a54a1f640098015240d036e06d8ec91e5e0eec7a3858301ae0e2c7a68887231e0d2400a803f1c220d5c7a08437138e3bdc5018ed9083e08cc11d84ab1dcd107e01b887b14810d5e8c7803f1c223cbc2c181871e2a012c1ab841e9483160c0db487b81ae1e3c3bb93d2883f0e4477b438b81b63b2401b8f2f07763d1c2c182470676110c25a88150f1e1e343bb882d236621eca6d40db9e5e0eec7a3857b00824a4ca9d92971e9a29542ae855f254a3ce452e8ee701b6057c20f8f1507163d041bd94471c223bdc01681e3165234d412f8ed9100a1c047aa81d48717107c78a804125263cbc1dd8f472a764a5c2bd92a514ba3b9c79c855d06923d3452a8483086a29046d2838307163b6412f9252883f3cbc1dd8f470af654ec9498f4d0082295494b92a51e7229740af8ee701b618442af837706ea38447a0802d086a2a1420f84b516d92a162c193ab0ff52976127919c9483117c2308f391482493252ac233047a06247734a3f84a2367a518c0371b7a4eec6b7878e853f097c14f49c78482078c9dd49198cbe2052285c25f03a901b69dd800900d903f628c850b20bd01be07e806e8677323419d465f8f1e00dc1238bcc8af715ec1df91e48af72464797455b8ab6197a19bc30d1a91080e2bd9496817702ec101418b8316399200ec01d066d1c4e2798c0481cb1c4c072447782ea11da4bdc73b138d0bae38a82ea899b016c4bd4325832e0c92176c09109990b6616c8518817b0bb405e4441878a110250cc3c514610cde008833681cb189c0724477830a11da4e9c40307d62f0a4e3c6bf293524a60b5886887db2d6c5aa83ed07ea315a456c72b0e4a2f8243bc193032a23f243acead1d1921ce107802517e101fe01f837b00fd0d8671483611c3d05764e289c3138e273c4cc815d1379211601680371c4500ae221802a907b066c96e8876905715f42c490ce9053091c877432b925225ca0eec371065649140ee47b7841a008a3d7cecd192e3f1a385c1e71f891aee01f80828cf310ac13087e08ceb08d43f04607894a01da2f0ce091d023cba2d4c5eb0e2d158e2cb8d708a8336441f8840716c514860bf817702c1096612c8d99010e1434a0c44b98e0e1c3c38a856287b322b441542b7856e2d4c16d8a84856f0b5c16a82cf154509f64be92ab12a1087e7ca844321fd06f686d90f108863e420b1c8e7251504e60f28fd2820b037c08241379a220ffc30c412f84c21eba074c0e904da378435d40259e460092074c70b01d102260ed8c5280f700cc0ed9214804b0224012807b041e0d24a91837b025e04dc7ea95251de2426c2be8d5d0f121d448c78d251d3d04de1df90431dee18048c786ab0b522c8a097d52321563be47ec9255214a15f46ae8789231e1d449ba8e9e825b3bbc84e80938f6e3bc2044c207258a157481783d9004a0deca91407983ca3002012c20b0272083c0448619004a2884066812f037222348d4885d0506081c11089d3258a157419a8a071a8a480c41e83e92531009609c807b00f203340678089025e06e4446885d28020a5c01289b1025a063c1738093070e04dc52e83951616281c054820713c104de25a812f026e081c95c4137819a01e409794dd081a0f82012c139052e022403d8079019a033c141940110ba083c30c91a9111a04bc0b181bd14aa148439982e325661f243e087bf026e0094173821f0ffe1984383867914ba4b1435c88270bc228fc9ae91a306f20e1c8d588451a2104de10780890c3201ec03c80cd019e04bc0b192b30f8e210c3e487bf0f8204e414b8283280221748d4888d037a2954399827d14ba04dc10786190e660a5c04983951e4a281c5858d110bc2181c62a8f0284fb1eec29082e310ba1ae48ee821304fa15041c384b914ed09f642e94010506063c13e80910cc20f6c41385e1140d06f633d91b7023e087c109818f10ea048c0968a5d037a26c209cc07b00f20334067808902c622348d4820f0c322174a008283137a04e44e2867b236e047c10f8213031e21d4091812d138e26640dec6b925664d5c15b4139840e02244e686650a42083c30c872b137a033409781b9111a46a442e8283044226d4962855d066a270409c8d4505b6480c4cc87c12565) (ReplayFast.packedGroup 6 0x61c18f8321001631a4a9d883322d615742ba801100263a141a2846f08d20dbc6f083d5077e0eec79b43d59bce375430083bf1e7a3b0cabf87890ea216fc2a888cd10a61b3c1e983d518462c326f3c3bf1e7137866f081e71ba93786194838a86df0dd400588330642004418f855d068a11a4194838b06de37561df8e0a8e5b1cb429c4dcd849e37526e0d301055d19d61218674948329044e7899923c22722218c431225610d489f4d4d9bd228f41f5890a8f331e6464286cd06420c7c95284c3002a15846a64dbb93ea175c4fc4db9939e175c4e54db7813e032493f93028f4b3b047c383c51f511c0e3d287029b633dec75c83bf1f01017e93b946d00bd15c634c8a4f0c9a19442b84cc19982268a6d6d1292272110c7d14da9841a46a26d2ceeb09a136662cb834095b32b6486a8ade9b273f6c8564cc181ea27aa1a5c139194607941a58cc0837f1a0c01b82471b7a4fdc3c68553105a06fa6c8c097134135ee0298055158d04ee09d861d26212d564cc8b551385355633886ae97ff0d941b88bfe9a7b3dcc78a835b1c2133761a49364994b0bec124904c991f08d469a49199ef6427c48c909498c700b4a3e49739dea030c84c486b9d3a1b5474d4541848225ca1f6c54107d91f7e11a87df10d530e67c68f91078e3aea5eecbdd0361196e30f82510cb52f76128861f059a08bc00a918e979f26c44d082931339149e29391f8945744bc84e8fa921a23fc474d45a384ee168c0e9801b145515a644685689793463c00a8da0963707cc01085708833004c6474171883205c2566c41928b52a9e20c944c954b106499b475788321d5a381c4190e05209e20c8826949f1ba437183a292fb0deca9d420184022302418d00307f20ff44be47fb8ff62f74553850317911fee5668aa5179d1f4613586ae88370dd49764419994a10641e28dba883310646aa858b149e106a0b0c509026606840b0441b8fa232946aa841b194a36c41e38dba883733743fd841b1b591fee20c93b318c633740c38db71af615f40258c67072234f220dc41b1b520d5c6c983b31b751f4620c92931aa910666528dbb08320f1c6d844199b8236ec20c83c51aa9106620c8da906ae0ecc6c94419878a35541e38db10fa236b421a84190ff61e4440a9295163633723e8c8331b6e002c631834906ea28d461c8d7a81e703cc92c432b89860caa18dc585063647bc3e88553106135c626880512351304e65b8c12940b484c91887430421122e16882108763122c521428b841e287c107828b140908ae7358e63077e3802114c229076208aa1e7c3cf084d35be2bd91409a0b54dc8e14c4b81ae44b2429c3bf074a3c723cccc850d9a37cc19046cd990a002c68243418d0a312c6b2433f8e221dd43cc413186820cfc42981310d990d060238340964b2c9409c4d6189fe52326a4c387256934c61d186bf18b9342639292ca80bf017c6234b0b8afe48145854071a11a012c03841d1a3a6074245dc8bb175f1ebc11d87e0917708f445d41479c56051c70943ef86922ebc1f7432d994205441968cac998709ac93b4ca399465492660ce5f1fd90ae615c9042827304e47e94cb7996e0ee41e28ffe996f3b6c1db8ed4995f3cd46578cb7106604e609c8df8996f32bc79a88331fa532be79a8b249947075c0f28ffc83eb075c0fa42b983ae0ae2592cb2503ae079476c83c52019325e03c9522900f3adc0ed8ec88c93201c257400d801a192207ec00d01f929560068a548973003425c4c8d801a4cfa2d4c00d0b5103a600680e88a5300342944b79801a2de2637c00d1cdd2dc60068b70899f00342674c6d801a31b2608c00d1821169e00685a68d8700343614ac7801a2b1a611c00d1845201e0068806961b00345864155801a0552578c00d15e12c7e0068b1e88ef003423b48c1801a2302635c00d231103ce00680f285b3003416c4c65801a4c220abc00d02ad173e00685ce98c300349724c5d801a4c4a62bc00d25ed1fb600687ec98a700346984c51801a45ca624c00d20bd311e00690d6988700347c94c0d801a3daa5dfc00d22dd017e006805e808f0034023488b801a222a453c00d114d2c660068b188c8300343204b81801a31aa515c00d14552c060068c6495fb003462e4a51801a2e02429c00d10a5208600688208fff00346284717801a1ffa36dc00d0e2d15b6006856c874700341d1418f801a063a33fc1fd2a0d17464b785d114a117f620594b88a3b0dc48d844fd977e0fac4b0432b801a3e220c0c18105a230320c0cc43065630345808aff16062bf4396851d030213f46848817103220ec1638ae905c61adc9cc86db0cfe17f2621c20b181b2bf457794d1044e37b46e34c09a4960034a2c8c60980b08d41208f74963b09047c7497384861eba195c9730656249c2048b1c97d30d9461b4be1a05e537c41a4bcda13244fc67f868522752f065e08bf097970c0c1574981930230342058c089787112c22687ae975f2ebc5f48409177d2ebe1fb83f117952e4e17d8ef096db4cb42a449838c22110c06b937292ff260c2eb897e96132c24a6c4b6391be26645aac0f5136d2d4e34287ae96971e3441682628e1b00b40ec8371242900365a5870d064200325a5d1f3001a00fc6e6471d848e28c2386c71d0e1a379c8f9802527d121de43b8c4881ef035407b400d801a2d2c66083b91b71)) (q (ReplayFast.packedGroup 6 0x2e0a489c1e517d100360be800c91db0ff44e943358aba0cd2397c7330e5d21d601d8c628d2b162c34a4621830a21d200ec01b003911de310847691c336b46c141c783be071a051c067014522de6ba8abc8663100419841f583ea22da46dcd3d1e210cd62b38334918f2f0c55a487582ea31ba09cc83103ae115c09c48319b26079490b41d79b6207940eb8f5e846f1ebc3f082371175151e6bd919e8a5f0794a0385c6808f20c410788750a5a2f04476813305b614bc41a8fad072a011c46388e109fe236a023c19f008e1374646892b002a03742a3452f8a5a13742978875106223b4099819f19a61c446858913084612b453d492b833e229c9f34913833e2f040588c8d09ba334c6378bd091db20c4107852d09f622b61fc8bda906314b4279883090eb0fe420083ff09c2258c1078bd490972bfc605891f14de22b45608ace8f43175c27f8741a5ce53a2394cfb30c023ec2374c4f9248d1b864e589cd0b6626fa363d4e30d8d1b6e36d89ea8d8b2b2455c8abe8447088c36246dd80964e3a354c5650b9e136a34ccbc1106a2592323c5d71a1115fe7ee804f21610a4e50f89f50526299a081c8770206191c33687c90f821dfc901814f02964a1404b816b125615fc4a5466d85f24ac43974647935e26cc39482f90f861f1c41d884311da29fc47688251225040e43b887502062a8c48a8aa1153e027c20187230f41040e511864712b22e9c5dc8b8d012e1c8c31b81028c8f1b746be89468b771b8c3748c4716e2149a292c73f1ea50b962528baa838712949c441ad8dc246fa073cfaf18323e4422790f0817319d4292407d807600cc78040779a161c046e14005804e01f4620918f005a02e403e8c4100ee039c0198e0f2a7648a40198e151c120f3433e83490ede384430083a51c0e0d5c70581ad0e9a001470283750666440470641ad8c220d242c38033105e212c2a685bb035a16543238e05086a0dd470640e7806601f470483bb245102e603b80b9095230eca2286aa817301f4620953b00ed01f603b80b9004a01f451b8d7680fb02e403e8379004a223403b802724ae042c05a85ef0be648da03ec0b9004a223403b802724ae01f46bb801d146e1aa2065c08705b629ca05cc0770196039c05c8c73265d04ee2ae85670cda317a05cca37027602e49a4413b911a3b847ac40e7819601dc01380b101ce28dc12d86aa819701dc01380850162032c073c087033e2e02065c08500ee345412d88351e46225a03bcacb22d601dc419811c80ef01dc2418acb004e3eda03bcacb22d6000433e80770196039c1a48377194e047401b80331d863b2475e8ecb1bc61184300859523160b9208ec0372925039e56580270641032e565896722d501de565916b12ce45ac565867722d6009c0658077023a1ec2065cacb22d628dc07380cb152204ec1d18741004645aa09dc0e7195645ac653813b004a20d463e8872827745ac56580e70e0e31ac653801f1eca28dc06591d7195619f4639834902762d2c0e1413b9596009c3ec855f0aea329c6568ca1184e165430083a50b7620bc3a68005079a30841cd9231230e00cc75f40cb98861a6463b80cb0d7e04ec5cd40e799562b2c8b580270e2a1c2468f858b277a18740658025163622342b9821114aa132c18186f301cd359e2c5861f0ad132ae565916b2372009c655918f1a3d32ae1078caa8bdb17b42f485eb254e51c2694c3ff22790d1e1a184a7068d0fce52583f31e91320e1b88d28915f159c2b091f9115d1b7639285d70db931a681794fd07c130b68c7837e92cf3c8c655487390e6259a611c59525fd2fe601f8fb6978b00fc3d84b5d80ae1ec25a5d21300452cc65a58dbc965f35ec3d840098f4e1e4c13081df2342002473349ed93da4272595c2510c3e2f7432e4b2184861a14969431b8d0a0c6a3d8c7b10105265e01d8daa92ff0954448492d88ca134242bc0871b62209e6608a268d67021c5fd8db08cc719649ff87ae8c5f198c359862f0e46209c42b415382a605640c746f5812e066405086f525a1227e04b939a8e5f1cbc3948c2c90eb2cbc4968b2d16622a04595872b012e4dba36dd561136d181e070824b26b111b61df80da87df20cc07e8349110e0c84366831f10ea00542af85611d0e492c216846d07de181ca9b85eb1bee1b6a303ccf50c0e25ec44f897f0c6e0ff41fd899492ff0ff44bf489f87fa265a1f7c015249611b4216801306922f041cd860712f6227c1f78bc50c6e2fe44cbc3fb132d227e00a842d2a6e227ca3784d50a7a0caa26acf0525dd134e26984d496231c242a44b0d9b4a46a257ece9716ba44ea451c57b22bd0f8e1d182bf15f90f4e4908ce71acd0dbe6418b2109fe2c421a2d2d51b95061e71c8ddb153903f61ba83e306de228c190801100260c7c0058c690aba0d14237818701fa17aca9b86da830f3cec89783a722360f4c61140fd87c6061c1b788a306ea002c8a9914f10663a84a9d8fb32afe1e3c3b48f3b18d20c84013902b01162c3405f8099028203f40e28e510bee3b3a586c965225d228e1f1836f11462c3479d83bd225d2c361ba800a91470f8c1b783750016452a1f1c37508d20f8a1b7c37506de002c634831f0aba0c84008834508d211bc74280131e520ecc887946b07a61f346118c4916191f3689583c71e51151e0cf88a287ab151c3e6436f86ea) (q (ReplayFast.packedGroup 6 0x348c3ce8787146a070207cd0d304ae022c01985cb0b0603e47c3829d0eb640bc81c90b10476035418481b70f0e1e743a580430d7a16ec473429d84ae0bec8678fdd083a0e44865819103833cd473841918b2e0dc40f040f9a1a6095c17d90cf004639c407c8fdd0b2e07841a482590ecd03e686990cf205e1d7485883530e1503ae075903901f23e1c1e38c81219903ae07c8f87011600cc2e58583047a184c0db92190f0e1e440f987a7078e4334a23907701d627c48648783066e33543f8858f0086142c7ee40eb847a03e47c383c7219a057c0e080e3243207cc1598213056241dc14e814b032247dc25f80eb15aa10a428b85110ace46dc37591ab1042362424c857e853b00cc11e92190c26172c3be8843053a1b3c9e691f6853b160c0db878d105a31043218685117907060198583078e433490c808b0b961bdc8fb84bf0a2e1b3c1698a39188103e62c185cb0066022c1239219151a31b40a081f3102a0f1c86687910f1e1e1c077862d0562133c14e84c1207203540e080f906120c2c35190b1093242f2260c629239e4f4412482d720ee1a1c865949d0c8a146431084c3098209dc29e853b04010a7640a878d105a091c0198583053a190c8fb86130fb640e214ec141102a1e343dc87910f1e1e1c12382b10d9e0b7414e81c10616226485e87f9097e22920e0c2470f4e03548d0825f0c261d543c181c10086163c0ea8fdc853b0ac481c8d5127a2092412f829d20ed133e40a87870f4e0bec18082ff05a60b3c83b84cf18db48bc86444cf848e473c81c80d52342097c1308fdd099e1b0a546c5cb0116091c90c80330b061bdc6368c4114720b4416982cf151928e62fd8a3898db0ac41238815078e4334019878f0eee46cc86491f7097e1b3c63691cf01ee40e2636c2d50a2d31ae3ed841c984742c4867834b1845107e1f5931683bf46fc35581de8527107c14941df9a4a44d40ef8ff898d331a41df83bd215131a677c83bb1de92ae60928ab8972b090411a8f7695f70dd457d4affa28644b42218fa6905f37d47a8882f07d62e522f8caff0be1087e10f90f498c746fc6d88437089e4282630d0f720ae44a489c8ff9047234d2351cc9f0d46434c2278f8696c7175c53084011215267e0438b62850b26744d08285133d124e249890c9417282c5194c539e1e43f41d990f291bb175c27c88dc988f006400987b0918b26d446288f2892312442e84c459d52391c70648ab91563df2430cf8b10c2504a620c5832479308670b84ae907b05fc0bb8d9709ad0fd605083f510792dee25f8b7b003e0e6260ccfeb00e5195e58986568aff15fc86848bd8bc61cac304457fa9ae39c47ee9039005a098411a88bd0afd304e1a48f8297d309541574bdb87a2211caab4b3f89062cfa5eac4fb19f112b625691be95e3021c8c38db09573025c55c455b98da156a125c24b15e1158e7a085631dad2f467b88f328d472f0c64f42fd8d460bf2505ca131aa2282a5b1c84d16c61eba57ed13b15fa37d487c43038606069a5bcc05916f12eae5e0931e87ab0f541078dec8cc71b3c3314b4f810e37ac6d84aeda05e0d2a565c74309522b9430682a324b921ae4358e96944f289c4e1806b1205265e0e6805b18d124c61269418869f24c41a78e5892630d441b49048910326845a7899890f73b8c439c03120b91aee48d840115bd19e615791be8c5754b451a91408bdf19ac31541c9802200640e488808a5335ec9a444c7a4c22bb2258c87b19090d2e1a48c85010a06362638c850692083c791834b096221cc8ed85290cfa33641a994e100fa107460091f7192e02341cc94711ec62c6425f81b312621e1c1218f3f132e06342ca90b08b372bcc65144c7990a0d2471044b1990a3c8c263820b0961131e1a48c851e460d2c710951d019e033411f873f254647dc63084c70ce2314a1a5cc850692543ca8e88350bde17cc33f871519b2082c258867d112e261c99784d104be3d0c5658575069606cc3c387890f261d446008c13009e165c2de83fb23b615fc1e28f0e89630d4c1a484b119b2083c20e8c0123ee166c2d992d71b7d166e64b89cc8a530d242598352883f100ca4c43c39b4239821aac03d0f6214a48dd41c7883e071c35d8772838f0f0c3d7803700ae404402c910d00862eac20f8679215e15048a2859b22ca2d2c1aa81c7188a331c8e843c39af6458c5e890f107863d3a5e8c97d175745945d5841f03ca2ddc8574bab974e19e620f8b7683bf077c4e645c783ca273220fc7731e6a42bc012834906f64be48ae84e3221a45945a581e5083e20bc41b874d0f261e442e387af15e640448e88cf7009e117c33c9152974f138c5c1c6ab13992d2e2c18e3a8d8b52a43624b49a352548a57fc1e503c6384206dc0db1e952b7607093589177380c6f291e8846f22ec12182368a5f16542be852e8c8f064c04b86469583465c4ec488f852e16d444782f70dfe344a55fcabf05b62b02564c4a91ad92b064e784ff13852afe4cc850113852af63e592b29253221c4bd47f99a561fe495d47278e4e24a49a741698cca05a255cc50526312ad642e82ad237d2a8e2068382925b24b48d44a5596922952218c431193129fe0fd902e94ab383c56e8eae93a7007c64d49638b2e07824a5cd25139906760ce819b12b5138e9ba84e3237d002611c80088b471c1c2d1492b8e56) (ReplayFast.packedGroup 6 0x134000800506ee032a002c04d00360004002810b0b16096c5959057000a171489483831d2a46fc89a802d046a474c3c387a7138e1fc2085c01b02e1032e5798382800b001433e84830082032c12d88c30cb24c2c9da93ed023251a2065c0cb1a02001600280cb8082095424181a9288a042c065856d14fe120c4e98778800b00144e640cb82be341a002d29309061aaa000c01b009a0004241800501963ff480086831706032c7fe800520021a0c12a8fff0b8a3fdc21a86111e6a38d40168ed52a5a1e3426f882d1f96333c0978ffa8197001424180cb04aa05c2065c0cb03121a0c38685c5000a120c5c182fb004638247498e9b006654b421a861109be1e34729882d025e333c74b41898196001424181911a4a06220c8c2fb0322008c74e4189800a032c0c4870d1d39062600280cb1e6601ec1ac867721fd05c6355894a825f093c02081888197450400291430b0e01048138f2f0b9654b43c383c72276057ca5f905b0c261bc41c5400584b617142c580410906021c44480cb11222ed468387190ef10006026801b00820004002812f02e23ff47ea90010b164ecc71b825b0836094c71a83491a4e3f2c11a88bf145212e433e827b051d05c6a9d812f06ea001402081712286426c87d858b04b63274129912d191e416a0b8c12f06f60d242be817114063a720b8c12f06ea0dec00280410b16096c64e825302e23a4c7318e53191e39fa0b8c12f0b2e00141ba8349005a0ebc0b892ff0afa0a24385908482e300b42cb934d0f261e1ca21412f800a010489a8ff9237e44e471b825b0b8a094c8949057046a098469a87f121ee1ea41bb91911a7e3a52002c005226a3fe489c8e370692165c12a82fb0046078474a40058c0e09542e28f35020a3a748009145000a40a2082cf35008238dc20d8c2c800b172c8a191311cd2160c2cb8a35061a4df2000c04d0036000412a80410c0e04bca238087021604142b6808712fe1714002912f227a417421d823d13dd00162e287cd176a17140b880051f963b547fd823d0066070621d8dae800b01044be953b0fb203f463c83490abe0f5c1ce883d00ee1c3c188867d000a33fc90a83c71e5d05c63168a4d02e20ecc5e88f2d096e10ec5b3417191c6444a097c60704aa171431691371b464a44894862d226610c436a846b00663caa000c04d0002022e1278adc800318b4026801b0002171405c808b20b63f2c8188ee320aa15e4342859700660c343088f79068206d43c387850ba64172045c62d01721714045812f1de1022e2e2823902e21a144fb8d4b01163b54097c033025e54ea0b8cffd1e5e44b4130937e811708e43734001809a006c119808b000200cc7788ed51dc63cbc13091a70f2a399a045c2332a76022c097c587036a1e3c3b0862d069205c409781df06ea30620b8c37706f631848df408b8082022a097ce631c6a394c0978e928037006c02681431e6a050c12a944902864c7c1388143263e51140a984cd0aba4a5a0abc153010d050e2cd85988117038c23d401b809a022c01f8b5d0036022c7f28ca28117166400d804d01164c7c0fe81f302e206bc98f815702863a742c58ccd046608ec0e08e52828706bc98f81e72286162c0a182330476416c0e0c26b0cb649dc62141afa56e45020abc247028748646b5406f902a1e3c3bb8247089e01ba00dc04d003603dc79a8ca28037013498f801b0117388c0f38fa68037166408b801b205e21140a1808b0476394c0f3905a811705c46b5902f028a1e3c43d80d50115051694a942d2281022e04581451d323a6ca1681570f0d05c681381e71c89055e0458257028a3a6473f83090b2a346c3aa861700863a4c2dd8c76828b079c9ed90fa828721148a28e9d205243fc79987e11972022c184804b257a4a5200dd02f048e161c0a1859905f620543c3878d0f4e20b443d8cb304be07340e78011003615742b382ad0cfa098c3399193150a492a0a1c599022f0bec12492be81ef00fc5ae404d809a406204cc03d0f61013686880f71ce202640268f01278e1e743c3929504660d5207bc0f71e0103e638181f881ef01349e3879d0f0e28d486740eb8bb218bc2de4099a19e03ac7388a35009a0262075cf351f0e00dc026858320ee09040db80998f0e1e749e38f00809b3c0407590d3009a222420e404d8b96022c07590d3219e03e483b81e52a5a1e1c3ce81ef03e61e3c3b4877700660ac47c38241083a1bb40e0804d013247dc05f80f7207228fc12893c9239e007c08b82dd21921dd40ab8555279e432c91583d7163103de12080f6809b070407590d30116433c07c907703ca54b43c78f87083a1bb412085cb0f0e1e740f781f30f1620e43c687b90ec21e9c01982b10282050c0a282dd04a240e406a82b505320134130829d051a3f742d28c22809b40e40f990cf20ee07943ef82192192156430786150a3206bc021804d02e246dc11f91df03a905c669691f6809b029481c90770fbe43242e585831aa63f740fb804d02e209e423b827a85333e1c81c90770482433c0f2829b0cfa477c14c829d84be09847ee93eb258a42c46628e708537433c0f2829b1846097c13093eb1fb9070607590d30116433c07c907703ca54b47c3841d0dda137412085cb0f0e1e740f780330b060bc410682cf15c6272c2f185ff154e1a0415040f981d60ac486780f903e6)))) (q (q (ReplayFast.packedGroup 6 0x202c32f8f290a9e1b3c36a8f2d0856117c24e852d0a31086e12f93a90459043e08788871e01043e1a48f311e5e15f4780858b00023b0401b81bf1e56006c5958ee301aa08ec1a091d3086e11243c387891e523cb43d387510c3a1bb49ea865d0cfa095c2e0854d1de2154c2ff82a10436532c08741bf837e0c2c9498f0086173c0476081bf0b164ecc7978e090afa0c2c78785e10096319c7788d0d1dc608ec1a9430b81fa3c020dfcf011e5e0e340df823315ba373a0dfcf2f071a3ccc1858f01037e0d647608595066e00121c6cf3306162f440df80011d810d667998f2f0616006c78081bf1d82181c7ae88d08617006c1a480051d8236f43c387f3048e161c3c6882d13063ca4185838d08d20d621c6cdbd0f1a20b4123858708563b8c65a93ae86b30e34780430b80360d240028ec11b7a1e1c3f98f01048e161c3c6882d13063ca422a8f2d06ae3c6c798830b0b920d641c6c8330bc10d6666f84691daa10ac2cb92fb1dc506fe799801b037e3cac1c684431e520d64798438d9e66006c0df8f2b1e0200dc1c682b112ce38242be8a30871b3ccc00d81bf1e562bec780435980363c0401b91d30f0e15f422a8f2d06ae3c6c18585c9071a3c3c66f8ed50b2e0d64668438da3a61e1c2be859525a60d66318878486a7006c780803723a61e3c3b08a5700e50d0600d93bb0afa3cba19bc3751e1d0cae79783279ad60794191cf351de10b7e04b841e856b1adc1c642b3812e2f3a158cef11e1e3cbc5908f32853b147473f83591d310a6e2be8d5e82cf134c0b393d5094a368214cc25d046e2b6a146c58716610a2604b8a8684e3161c5a54239a6ba265a112c2251f4d08661ab800b0ce502a621b84350f5d01d622b843f1f41012679a804903ce015a024c0491cfa387c2278e7480af30fc5e18bde80932f0c5684045808a20ac0268057040e01d405f804906d208645678a5b207e460c0218cb703f2204c5f080a915f1086602b81e700933004022c075043201147979141076644541ab800b2259011602b8045146a1e3c3b0857d017e296c18b801b040e07e487e804901fa44dc4498238808b15dc11c8057041e0c5c00d89cb0432081c1058075017e296c1298aef159e302c7f491cd23060b6c0228b0b14dd094e032837104a603f4629826186ae1b32129c2e906ae002c894423980ea0c5c0028057017e296c7ca840d01fa3d5c7d183712305086602b8317003601d400280bf043208e47968fa50c56296c3c790f90ec210347fd8049112603f48994239862e006c55f4219957e44ea02bc05700ea01349958057009a01d400d8e09157e3a5c10c800b1d2508661ab8e9b07663a2a02bd1e7062e47dc03a8e2116ee081c10c8057062e20aca918cb7185e1e343c4882d0ea20c5c20e8c010f7a199c2a387a5048226fc18b841d0a8e1e9471087751802083c4e58319031a037c2d98d8509322c643b9854f1662175c8974219862e01d47108b77040e0b7c651805780ae47e45f093fa83f343f48178ffe80eb00941a480bf040e07e410c8317003601d47d48e230b06460c8e68f57009640bc7ca407584320c5c00d802503f221141a480bf00ea00941038239205e08641ba8317003607e442283491d323a5471a81bf242a3a7433e8689071e398a11cc219062e006c01281f9108a52cc1a482391d36382473f85832a5a1e243a883b3078e3a2c74b83571d26094c74e858b231e0e0c74c8013002e16542e0867d04c612bc1308e1704664c92131c02501a2402c055839918aa502a130c219062e006c105853505aa2022129c0251d3654b43c6882d0b06083c4e582470886175ca6d4239869202fc03ac075036618ac6f14219840e009410c41f9804a081c0fc82198b560094a70804d069202fc8f49183196d07e618b800083c349e412487dc808f011c93041df8046402a0eac18f02a63244140415f82be14fa0e9c0871b620706a338a46835352d430241918bae2ef2082c5190209062653294b91445060622484470f5d05c64f98dc713d1046606f81808217079c7a541079c9e3f0a082c2e11c71040e195842c81bf16cc2db89cc81bb3e7c60440b99de601de2bd91ac800b54ec0264001809a006c00080051c6e02e403b817081730c8c2ae80770082133406e94bf0e02021c40280b881bb01040ac82d5170102e61ec81d280ef0954043832326b21574266856c800b013400d8001000a2bcc03b83830b4a09542668ddb02ad01de082825506ea511c30385c515e60d2403b8e9d21fe450c5a5870a80ef01dc5e8823d10e501de1ba834900ee3a4c4358e971c1210ec6744077805a07443c787611b6a43f487c81c121e900160268001003600149498077049e0dd402082d5059e0b2416b948f0e02041c40280dd01be02e408180410fb231e42ae855f26ba0e746a781d48207010408380df01ba20141ba81b901de137419385190abe12a429d853d073604049ae87ff020502e6020810701ba2014380948f06ea0dec0d480b903521f6428c85170aba14f438b8b3703f6075205ccbcd243e1b1203bd29306ea01dc05c40cb856e025c49a40b980822b742e2808726b22ed4626929102b203742b680b9095e215428685490e0e42448bf884d213d02e664484810e0e1c3c0fd8b8880ef2b74949837506f612a402092910b8a06a473680772aa202e41cf8bcc800b) (ReplayFast.packedGroup 6 0x2ce003952d0f121d442c18059041217ec7118fa7085e15bc7ca902f1ead020e123823b00ba006c003952d0f121d442c1804d041217ec041902f016615bc2a690011f9619f42c5865a8107017400d80072a5a1e243a88583009a17ec041904f016708948a18d670b1646e432d4083822e21ea02ec00700b203ac00383c500ba016410491411f523a6c1b48083016608cc120909d205e0bec4b18ffe81673ea418b8007176211042269117083a126489b405d862e0164104805d0b3200bc5768ab1010702cc003405d80ba0c5c02c8209000e020c1a4876704b2264a02ec62d00b2001c02e80f30b3227341e28d9a81e701748cd40838bf6020c05980eb878a06ba059c5890bf635741e28789228205ec87e40838b120ca4817931f1aba0f143c4914100c3305c0fc405d8c5a3a9400391b90e7a1a942f485eb01060d1c030805d078a2b1c2a240838c5a3a9490691b90bce17a433e83170b1a01642fd84b1010650a4059823d17b2416c217904481670c5c02c85fb000e05143c491e90dfa1d440f3854c81070c5c3168ea5241a12c42c691b90ad21cf433e953700b208242f786730fa210fc98f875e80b31edc02c407d81d61e12031c73d23c5016660982090bf6001c03183170b120f1437e952303ca30bc3c4875100b1018e00d804d1d4a20cc70d89cd27be349202ccdf50ade07e2010c3c5000d002648e92ab124d001e0048f33000e008470480591e5e54dc47581e50cfe3bc4621853703d9016679781bf185e1e243a880070bf616241018f0f00b215bc5588ed480b3001c2fd81bf185e1e243a882031e1e54dc0108e0900123ccc1a4836518fe3cac58c8537053e21447608ef1048203ec79491df27c50086032800704120082004c00904863bc4316830b1b9d00260048e09037e01646648f2e80b30024704862d000e17ec0df83170896115c2288d8d1e563b0479694471de200bc0f183271fce3c3c3c48f0b0ea20d247978f5d0a99002619180091e5606fc12180831e5d0026316829f0011001e02c8f33000e06fc18b80631c1201f41938fe71e1e1e3c81787611daa4e2c60a407d800e01145c9821080c70164799806304860c8a031c0591e6601f403180b280fb01f402c8f33037e0d240128fd708a203cc796407d80b23ccc0df8ec11b9e115c03e83491fad01f602c8f331b9e01f4059cf2b037e3cd47978ef1010707946bf407d80b2018e5bb80099de23cbc7ae800880b306fc18b841d0dda06fc18b841d222e3cc402c8f2f000e162403e80630692020c77881e503661d7c3c387890ea202cc78783791e56244c678822d1d8102ce3a681bf0b120c1c2ca8df5247e175433e878523be4b1476a897123a20f342098b7b1e51020e14f805880c701640318b771de1018e0df8317083a445c02c8f2f008a07942948ec1048203ec794861d18e62b5202cc007004306fc18b938b1e5e38242c48fe314063c3c8178ed4800f06fc18b807d000e3cac0108f0f069a0164760844d25821f5c3b180631c12358c6da4063837e016476080071e560084787834d089a1eb477180630c3e4b043eb87910b120c5c03e80831de209340d9837d11d632a47918c728107016476080071e5606fc0108f0f069a30dc0f28f2e80c706fc0038f2b00423c3c1a680591d8231ec799405980c6001c79581bf00423c3c1a6858900b23f1470440639ad6016600380211e1e07cc5798f2b1daa01640ec80831a8d01660df834d02264d0c3cb845f08c21f5479492c1261a112c7994021800e3cac0df8589062e01f40e48ef1004238241b381e3186e3b0402c844b088a10cc7998f2d1e522e1c8d18f2f070a07740318ed480b33bc40df8f2b1c12078c68e402183923bc40038f2b037e3cbc0f2836512263b043af803d00b207cc01081bf089611142198f331e5a3ca4986816508ea02cc0aa948e8393072414fc02305062e4a0e4c0071e5638246b581bf06ce0c5c3af8d370896113488b841d1e523ccc5c38ec081073cd47044007800e19f41588083066e001c33e82b1010638240df83171de20724799824327160a7a0e4cef10cfa020c70481bf062e4e2c14f8233046a3b8c0e482411d8107265ee86970d3a45ec07088e703920f8c2fb8346853f078c0df8589062e01f42d681b51daa1e3414f9180810706fc1bc80591a2a020c7608b77002a3bc4120834106562c8c07d8f288683002479742b1800e19f4158432786a21b72158cf0f037e0c5c797834b064e16540df831700fa4bfa003c2b103e606fc0038f2f0682016468a80831d8200545bb8ef103ca09044e680fb1eba2c8c794434183e60ac40038f2f1ad61b82003c3791ad6272c1bc8d6b1c123cbc1a481bf0b123cc451a8f070f0e001c2ea879d03de3b7a158c34106924d740df831706fe00947f28f311e5e06fc18b807d1de207943af82b1222e10745bd80f314310d067878f2f06823f8c7044341808a021201dc03d165d00260df8f330b0a00ec1218d6503ca31643c3878d1e1e20b41bc83411e1611a476a800908563b8a1a0cf33037e0c5c7948d8d0ec90cde0df8e091e5e35ac1858ec1066e3ccc6e7845719910cde35089cc861706fc18b9447083908b65c38f28837f06fc795810f1e6608b43418f2e845b3cc40008ec1021e3ccc00d8dbd0f1e1ddc6e781bf1e56113c9e980d51dc6000c0a0878d105a)) (q (ReplayFast.packedGroup 6 0x1cfc10380d12966071402d84cd177e46542ae85651656114a101c361099107c60f8820f139601141f481f7804a402c4e041f1804a38c20eec025296609fa0d5c9cb15c6246c535864715ad05f630c84030751051e76283bf1f75043e70680a5877e3aa2013c4931205005e2c5918f110e004c08780170a32145c254853b0cb21fb41c882cf004e02941318101042102962c58b13281622dc096817d08a62172013cf1f03fa195c42e812c802f043c26e918f002e004c2c593b1110e4a4c18b81470d3a129c25486a11792143c43c80270cba4ff44738a5109b651c41c381dd27ce02946ab884f16c6059e5ca8fb4814b27cc6dd89f511ee1cc419840278d2e1a742c58887094e2f2408784a910f2463c00b850f0d521a8433e8349004e004c07e83170466193c57280a5035623bc00d8d6f25a6314a052c39b0ae602920a3c2d50cb1043e08785570405043e2c593b1110e059c08784a90d42051c0fb410f83e2059c8c780170026162c9d880fd27aa1964a0591df046607b41ce934102fa043c10c41f182ce162c9d880fd1d2e44ec7f190f883db228c52591071e921eac757410f910e551c0f680fd02fe05cc2a4870907c24bbc2c593b1038a05f40b388872a8e2c4ca058855062e07c42298d4d19c2043a101c2030b164a4c6818521276239cc8c78017002603f444382190d2e1a742538bc9045a19f46328225153a0f4c67f422d8266316c1a24225984a1c4c60142198b164f54a058c208407068416a8b6c82cf463c00b8015002603f4443858b05c21b14aa3816727aa502c8ef839b107a4d041f08173162107de0fb89ad041e001420088f0828f296452b92930a3207c40a3867d03f2080c07e8c328407146494981f1028e2a748dc8db883f333fc1df8ce283ef26cc4d789ad0bae34a20a3c147227a3efc7a4915f01863fa20f8cc692131077639e8100839309246614085804a02120d4c73d1c3648d41048d54831b2e5c200894c82f70a447e841778bf615f42df88370f2245f451a8e2a82cb0d3c81e903706ba39320aac6370cca1224a0b414586ea4d72085c10b1c2504e61ff89c8826b009402281139c7a0efc18940f9808a083c2e640eba0e612ca066c46f0b4102ce3d284570ee5020e012840d24c5009601280b31e4603340418113031a03ac39f8c8a81d70334089818d004a49ec7918045041e03ac07c83fb1395044e01280b31e4649ec04180f3019a548a079c2270a4a3f82041c0cd1e46020a067ca0b13450336012932a816702cc089807902260094a878c4724f6033c06680f30166011410780eb07aa2c2434b869d1ed2129419f83df16322de42e785f30696261c6ca411381663d1207cc40d165103ce0598f23004a49ec0418c7d2a4603ae0228025041e089c1fd8618816700949de40a5a45a2c62041c025041e548c60081e51bda0112040c6c70dc101f60cc81a880eb01d416a805d041e083416d880d1aee196492b91a9041246fca34898d03e21d4c11b40759f060b5402e820f111a120c1bd83791d4a083416d820924ae132c03a85eb0ede0f8467380b5235205fc0bb803d114e137432c831125b2475c4cb823715b204e489340759f0601741078005124208341bd82d500ea46e45a440758cfe32ba039c5d109220ec44b7406397820012030c00523da2f0202ec05d265601743a1860d0cfe3a941bd854b02ea09fc031820d041e132c42e8101025901763a1820f0269016603a8c92800b00148a08583204e001c02c805d00663a64026801b000206cc55f8fa70f0e15ec1c5913b0612012c1ab8c4b0a350016104805d0002001c02e801b0afa35743c48751009a016400285fb00c21d3c2178f9501fa3e8c1b890df00e602ca030c007000a0f1c2fd857d00ba006c6ae83b30f121d443c3879d009a00cc02c8081119a020c9e38d2305c61adc0308e8b1d2e0d5c749830d01ae146c052800b069215bc2df854d0b22164c39180f880c30014003805d003615f46ae87870f3a020c9e382e31a4602043c487510f1620e402685fb085e01841b880f30506044c07e80eb05d227ec2cb81f706ae01f4186912882270d240038005078e017400d857d1aba1e243a8804d00b217ec629826115f903ce1a48007000a0f1c02e801b0afa35743c48751009a01642fd80f301fa221c6298afd210a3f7c10c40f385d227ec1ab888711c1018602e801b00c20012041c05d0036013402c80050bf63914217901d01fa408c1b880608103001c00283c700ba006c2be8d5d0f121d4402680590bf615442e585bf1c8a40941a4842f04a501860398082805b0a747414005822600b408980f3213a018402e804d041e0dec9d98081000a422446483a11ffd044e079909d00c2017400d804d0afa083c2fd8349000a3ea401b81131d364ecc04091451b323ffa089c05d00c20134032811281e7018402e804d12ce03cc089c0fd1d0d03ce030805d009a259c016ce9b005a017400d857d0bf6510c3c487510ade03cc7ff406180ba006c2be85fb226e001c104805900663a6c1b89443085e01843c440fb85061a2470d89cc81e717ec558842f21f902ce18b80a3800236c2041c00700523f3c2fd854d0cfa15f407780071e0e4b3c04b80a30466090446489ed245625ca039c0072a5a160c3c7876100ba000401980b3010651cc0398097014503ae81780fd1ff1) (q (ReplayFast.packedGroup 6 0x83c0ee88ee8107010c286819f004a1cfca298ac51ed234e40c5813100e71e6431286cc80b7010c13280508087009402882fb00b6095c02182dd00e607141118be480e7016c02180af0aae014202dc043004a52cc05580510506083c039824905f602c43ac80ad03460ca405f80af0106129c06689cb00b62c5a066c0ad004a010c05580d10209020e05680d1026a020a057c025015d02fe02280250906056c1c2818a815b0094a59805100e609240588759015a02fc9948135004a033405f80b1296602ac3bc847f01f1033601294b300a201cc12480b10eb202b405f9329059202ac17d87810086348410789cb00a20a0c02283ff157e098c8d28af4817f01440398025016202b4103867d04aa45ac124818b017e3a0c8178d21010502fe022802506da0dac7148eb31eda3962056c0ab008a083c056818b26d202b4012820729660144039824901621d6402180ab1ba20412056c051004a01cc10394b3049202c43ac80ad01ba02fc71e40ad86ea02c4028802500e6081c33e804301560334056855d19e6146408a40cd8162129c0288025296601cc124875905f6010c055820f05fa0b2410382830d86297c2898e3902b902b6055802500a201cc17d8483296609240588759081e0dd4103867d00860334a7e80ad14f252141ca83931a2e0456082836f03f102b60128051296601cc12480b10eb2081c06694fd01590336055805105f6120c058840f06ea1a6c021820f05fa169c0588051004a52cc03982490eb2081c05fc1cd039e004492140b1804a02ac05880cd154602ac02185190156010c1708025015602c403980d1019a0dd402280dd1b4e0efc1198025017e38fa06ec0ab008a083c03d40cd80a20bec15684b30199034620681a2819b03342068d0e819b062c012936d1f8102c60558045041e04d403d40af870a1d9c0c540ad826a02ac07c407380a2010c1108073022e04d40558a408107083c4e580ab008a062c20289c880f704e44e540738086009402882fb038a34cc15780ab0e225124a5986710502103441a867d015e020a021c025296602ac0288207019a0b5ca2480430ce22f7460e8072808701ec0218025019a014416b94490ce219f40558045041e2adcaa8885f0d7e021c0568375106a020c057811707ba2aaa057c025065902b60288043156e033416b80ab00f65124338885f008a083c07e869880f7010c17a804480df161c03740438dda0094066805105ae5124338885f015a511c2418c490dca13741038737041652cc0558283008a083c07e807b0502149c00880430fb20c842ba85f906920f3405780d1184e2b64058810681a3098c02240af8156009410789cb1492303c5a887af020e328465681150c6a1654197407b80a2083c08b807b026a272a03dc2cd05ae473c37680cd00a25124338885f015a03f405581171b920d24a23804500f6098c0128e3d16aa3f0a03dc6ed004a033402882d7289219c442f94470906137433e820b01560a0c02286011c7a2b645aa8be300f63d82056c025019a014416b94490ce231241668207038a52cc055820f034640bc7678281239e3942039c051004a1a8446a8383031601cc74140ab804a02bc80580ab27721cec10780ad01fa0334a298ac50316037436640ad815a068a066c05105ae2f9a056c02501a202b480580ab0e924ee476e80cd0b3a31220d1c02506960dfc0c540ab841602aa0c5c20f03bd02ae0c592a30e0a1c1c0d18f6900a2011401280d1015e52cc0e28be70f9e08cc88f84cd0aca40bc05584d90d8a07b20efc1df145d062e028825928a6009412682ad0492094c02280d1015e098429d83e903ee04d48178051008a00941bf813504e6062c131810b074e448c0f38e9084c718042364261804a52cc05793810e0e192c140425984a601141fd81de84a7094c012820f20160964517804507ca083c51e4259804a02bc805820f28a609344e582c9149209642518025008a09840dc811284c3083c130826317762e345968b9d175a2ee42f286651599098e0ca866c84c3083c3e092030d9109660289453004a0ab4a5980af27021c1c325911e84a7083c4d7424d855e0142110d44500a1077e11080510416077c02283e91449088651683ff008904de123828c81630ffc0e04083808a083c18e405b939226644e289b90e62119c9384051841e0114105805107f6016c1fc8a6080a301440588137004a52cc0e282070106016c022820f04424f9c477408380b601148d484d110fa35c4496847f0ce2020c0ee83db17c220d400c87090e223f34632423d8d6643540e94137826e02c416a822180b6011428c8c6883bb00949f34137826e08f40ee887f0442020c12641dd80b60772126d305106a195444b423d80b621f4022422d94e2131a110c20704410776022820f13fa0ffc14589ca8163014411682d7016104de02d8045041e04da058d1a90e6e016c02284d110fa19c4a2781dd01620cd41ed85cf061e1a9a116c2d705b6016c022820f03a60ffc5784051841e016c5178045004a01449f39170843b01cc256405180a2016c42b82d7137e1fec02d80250a322a72028c0252966089c7f08d9500a2087410982d505ae033a0dad229036908668458a5b215507c650389c080b707c401280d1099a1594805820b00b6011410780ab025a18641f48a0703ed016e0f881a3004a) (ReplayFast.packedGroup 6 0x3fe37680ff2766107207fc0ff1e6a30ca07fc0ff0dc6310a07fc6510c9a029c376927d0ca6317c09d923505b6067c04393df01fe29ea0cfc32722923684a9f80152a3a0e4c8c78c86832b008400d415b8ca63e72053c6e30e6e029c32988df0e3e0a1c32988df0dc6029c39b82db02b60e8c3378c430e3e11a435981d322ce27fc3e28a430f6608541668a0c82b71b8c0538b1902471bb49f640a7942e0a7c328864d0ad2292458d89d9013e029c201889e814f19443268307014e15a452488df05b62abc1ae83c711d1029e46f864d0ca22c6c2b48a4913b20c1c0cf8123014e291c459827c8247067c46f864d0ca22c6c2b48a4913b20c1c091815d1732064c04f83f702b6031c60f876b024a049c3f58b8b17464aa42838d4882b7237c091815d012e067a091c19f0c9a19442b48a490ca60b6c0ca92b30f921dfc1d9832d02964a145ee81230d82056a1d9c19f0c9a19442b48a4925661f24183809706ca47c20cfc8df0c9a19442b48a49060e0b6c0cf8a99155e0d740cc873305f223a43e487ef07664aa2235c64d0ca215a429b44698ca627ba233c4f325550b7e0c982de8497156c1254461800a084222bc7150b4500360ba800c838f071c75a4073869201ca22ac3490d99114e1ff86e887c315ac1f0438d83ca2c821c4c3f707110e2e01e85a886d335e41c64335871600f419a41b5980201341b481b488a317ac031444983ee01ac4e744458bae287a221cc831675107e20f89c88877100c0ee4413981e102419641a38826068a1f6c30d07d9068e0d18a2e88032a0c42b43e98e56180a0e5c1cb042105260a4833382d633e211cd18104710cbe30d928886232c6413dcb1b042105de255924082570fa40fc40e3a6ba173205ac5e7065d02965a98db08133455422791608113201c75b8ec302563af203fcec51f763e5c7dc80891eb500f63b7800500fe37dc4248e2d007a51a43b78098807b01fc424802307061dbc6fb8e2d007a00141a482af046645ac2fd9469156234842b181350186029204cc099237d01fe2f588491bee3a9429b803d0ede00740028349016a0dd48fa8ce726ba0c441ab84af00fe026429082e118d20abc15681e123f2163c0718e0f077e3aba071d16b0bf6038c8af81e702ed038e2c183bf08da10ec78940b5909237dc75285eb0a6e1dbc2578311066639dc673802300ea2f5c20e40999a2210041a0403d807a110c8f687450e861c1c3b785eb003a026422280b507062ac4718827a816b0dd405a80e3062109ee3b78e2d29ea2ad48df827b049e46a201ec443007a0104222c02f041216aa221d1ed0e8a1dbc5f443bda3ee34b420e43bb836a22ec1df8e7a836b22ec1dc91e880e306d41df81b5002e1bb4949858b276245ac1ef80fd077601c41de915e877706d400b86ed0b164ec41de8eae80e3030c03883bd220d01c60f38db307d201c20dac01717ba4a4c2c593b122d603f46f183bb1d963c5c7a58e1302163ba411d93a703690eee6f180170dda4a4c2c593b122d60f7c07e83bb01b6098c7898e0f0877369c41740318da210ec01883c5047630e221dcee504763b1a21bc7291f410d6e0fe8210834723b41f481a2839b15ec758910906b615ec8ac41ab839a29bc56d819305920b3c16b8ae915de2ae45814025804a06aa0bec02502f90636012818c801300940044435804a126a10bc025042d10ce01284928527009414943f5804a0fd2218c88d268110ae01288f881970094065441f804a231220dc0250db5104e0128974881f2234565440d804a3462181c02506050fbe01286ba87db00945a7419d804a06721f3c02519e90f96012884a87c3223445743df804a0fba1eec88d0ae10f6601283ec87af009450243d3804a122a1e6c0251a990ec601284fc875f009451343a9804a26021d3c02510ed0e860128ff2873f009437c427d804a09f203fc02500fd0e560128d428723009428f4325804a0c921c6c02516c10e2e012893886fb0094697436f804a35621b5c02512ed0d7e012835e86cb009461a435d804a26221acc02512c902d644680b486a700945e94351804a121205ec02501790d3e0128b32869b00944974345804a248216cc88d05b1009e0128026858b00941624341804a0ea219fc02524ad0cde01283e6866b00945b54331804a4142197c88d22310cb60128dea8657009470e430f911a0c3a193c88d11050c8e44686d2861b0094a4c430b911a1bca183c88d0ae50b9e0129352856322341734211804a08420d3c025034d0a7e0128902853b0094485428d804a24ea145c02512650a06012894284c3009449a4259804a24da129c025127d093601288f6844700944924221804a2472107c025128d082e01288fa822322340884207804a24020fcc025129d07de012890e83db00944c841df804a25820eec0251299073e012896a839b009448f41c5804a23fa0d1c02512bd067e012891683170094491415d804a25420adc025129104e60128958826b00944794131804a25a208bc02511e904560128910820b009448440f9804a241206ec025121903460128944819b009448a40bf804a23c2058c025132902be01288fc815b00944a940ab804a255a041c02512b5016e012895c80a3009449e4045804a241a021c955004b016c021819f00a2011401281dd05aa2d940418be680b7016ca298043008a))))) (q (q (q (ReplayFast.packedGroup 6 0x140288f6f231e44443b3806306860ec42a18161198212fc03f8523077e0222028c0050bd21c4410682af0e7a0aa433885cf0736023c00f8019002638cc62e802304021a941a380e902a20144699816102260fba028cd050a0e0142074c2af055219c435285cf01d20cc426b91b528520b2c6f7830318560c820a8d16b0bf632b40a88c271ba632849e08583105d0856047818e840317b48dc87f683e3311c1cd41e9800a073e1a083eb03e1058e01785ed15620dfc0b141c183820f020b1c16300c506fe1d78a54813b027406441a580d603720bfcfbd235d05c639e82a30d5d058e3a1860c823300b40b84047808e52e2051c2b30619024e01f804d2a4e420201fc22b023220cc04980a30cfa00fc096413780f60efc15c403f8cee46fc01f808501ee2f14623833f00aa014c0b18167242608449ae813682cf51a4305821682c701747528162814708ac09680a31d4a386c02e91bf02c719dc01f8c47061651a2051c03f014603dc623833f026f23bca388cd724260842051c67726ba08449098bf905cd024e0498833007e028c8c7909e8147426c00d91bf0d06028c84c86d5088e00043168db111922fba051c01b06ae425409b80a2823308ac4198118823f091c6d84119845600fc07b81f5231e2e9a072c24f010d009601282d105a60ce4012811905a6039208cc20d06b1039644382d1000a0c5c00d89cb004a325408c81be804b0b3c0729279041a06943a3802502fe0614232827904fe1c3c3118c51040a0b4416982c7045e0054a8e8e3107ca0c841a54025834a0394465820d03a6081416882d3058e00946a58d9f0a4900960428e31004a0f9408f8db902cd047e0428e311396232c6cf83fb1191039610681a50e8e047c7f782cf039e09d40b1817f1cba0af463880e50ac2187c33f81fd0a4e14941e9801123260d2c0f44163834a083416781cf04ea09dc08f8fef0e8e063c10084cd03f61c442ae83d307c60b4c00a951d23260d2c0b181e9897610020e7c1d3010a0b4c16882cf023e3fbc1068215069628bc0f48167181617c40e785d71559073e04b85d7039d07a60f4821d8512096210ac2d3040a0b3c106874703a630c4443823719ca106c5708dbb1d6107a677e85f115b5047e0d28747059e46dc08f867b03d20afc313889b18223eaa0f4d1b7023e19ec1d182010b3e0af454741d385a20b3c04341c194aa07a41da41bf85c2146489d41778e4616d40bb86ff0df6216434641778e461824420883f10b620ec0bb4165846a059203bc44300ed04c6201863d0261067e2548f1882e34bf4aa8415b810e3b1a0a7c4fb012e0ccc434414d91624b6c37f869281d7028450040a785ae029c075834905b600b4043814d26560c8442f8011002a1ed417588db250236020a6c2db010e00b41fe80070d46052e04b89a681971bfc6f840a781d60b6c01680a712f6021c252848307fa032c5fd89a1012e3b02065c3a707fa0a0c17987c50ffa032c4ce89a9134e26ac208831909ce116c1238458819722ac28084ef1489029e0658349014e0d6409340cb81d61a6c1a480cb029a052c2288c48829b00b439b8df712f631748fb40cb869200b406584a512f603f41e7932b08a9032e075848305060d24065814b09ba1b9486a838b14760fc4002414b805a341208aca490bfa291a075c14507fa03ac252834905b600b439b8eeb0d4e19ac0a58507084e045484a800b2a4504561fe8287022a0a120a5c737005a3e12075c145069200b40754145805a1aaa093c097000d032e0658a1c822b0c6404b81be8197101c50b80a705b61e04028848309ee14cc40c91fd244a0b345c580f5012e053a053c2db0906029c0658a95019a101c08a8a9f2a9229b440e88430eda206c3f1806b0b6e532406283c506e5045605382db01962a5406684070f02120c016873704122a0404f8a6d00d603243b6881d0a66137437786bf1535032e05382db090600b4a5c926109ba2adc29b88ac814f0b6c4d6405185ae029c16d802d0e6e014454581150196137437786bf16de13ac5b4411586be47b41ec40cb85ae029c16d805115160b345a2812515be120c169814504a601ac92f40518906029c16b82d3028a0b6c3c082cd005a1b3c08a80512aa21374930834f168214cc092881923fa032c0a540518d7e0144272812724c209841a780970299045615b8dc5022901460288dc51699051616d802d0e6e2d1c5438b5b09ba139437786bf16b103fe035829c814f0b5c16980a681970704a5c8bfa814f0b6c24180cb01fe137437280a7028a1dbc58a828306d1051610885f7063903fe19a82db010e129c01687370dde2e6ca9b84390422051418e40cb89062b0c16d8391005a1b3c00280ff2aa2029c26e85db16a2001c00d80cb078a53a207fc02d1cda0a0c0b840a7890600b4aa88c0d09ba2c3411e402d85a61b8c235864d0ca20c4409181d3033e11ac39b86e3005a222c18780a724fa0bbc10840a7805a074c0cf815b08d603fc33e83dd205e23bc053821c805b2f740e9819f02b611ac07f865307062fc4016821507ba118210ecfa31f4e388c3868f56842b355c4f541d388d61934328869704f6293a0cfc323163e0c8c23580ff0ca61cdc3718c430e3e49f40cf8385043a1d9c587419f8422463c008813b98ae1c6a053c46b014e194c16d8c0f065a2feca33840b08cd) (ReplayFast.packedGroup 6 0x37c0c64137a6ba018a002c005026d059e002816681ff001407f41cf800a0d6a0e5c005039504560028114839b001420940e3800a038a0ddc005145d05f6002817c8357001421a41a9800a0a4a0d3c0051b75068e00282fc833f0014524418d800a272a0c5c00507cd02060028080830f00143974179800a461a0b8c0050e59058e0028db882ab00141e94151800a0f3209fc005075104f600281a2827300141b74121800a0daa089c00506c904460028358821700141a94109800a23ba03dc00500f5040e00287348203001414e40fb800a277a079c005173903a60028a6681a3001409c40bd800a2a7a05ac00513e902c60028bb8815b001452940ab800a2cf2049c005016102460028b74811f0014614407f800a287a03bc005177501d620187a480c7001410840618b2a15dc51a842f19761e1a02ec7730f4a0914a914051800a1032023c005088a288a01ec0050c3100ce6e88e30805f00cca68802e806701ac0d28105103e02ba017c9bd003f371c4e4401197ea2ff2004cea301863cf2002c01f005e08cc1418005054e011c207801100120b540d54009802200bc00f8005054e011c2078df7146e19f4119803d090600242fd8077110e46348e493271d12073469e8033180e0a6a008c0050e7a00f4241802f003e0a9c023840f001228dc05c88870d4a19ac8c6832100220054677924b0211011e002804700c6001600f820d004600f4241800900a2123c45a80050706170c0894051803e08341568209005e00f4241824911a9011e017801f054628dc153873d007a120ca9b83830c1a222c05a402f841a007c1578a5d005e007c15482af0ce21cf4023848d007a120c98e802d0046002463b813d00ba00b4287848318ee46bc3bc88e7044a061c028405d807a120c6ce4047803e0abc39e804700c2007c157873d007a120c154931d005a0f5c16e4047803e00f42418023070a007c157873d007a120c154931d005a0b740bc80090b1631dc023832f0609011e00f82af0e7a00f424182a9263a00b416e80472526340c53980518b16044430f87d900220f82023c01f055e1cf401e848305524c74016856717c900f600491f7003e00f4004800505d203f402887390e86099402340518012339c17495371d4a001400f82fb007a0abc961860d05ae0b54164804700a2137426a86c480a3011c2f4803d003e0bec156800907e614f428b805123aa32242128423099a040a028c00907e6145c25a803d003e0e3c8cd8f3500a20fac4e089a50226025c460810b09860e944298ebf06763c9a028c01f1e6a0bec01e82af00a206e404740518bb60a0c028808300ba016c0ae8acd041d01461d382f30f82480c1038d45022d011e004851905c20fca01ec01f05061cf4028804700ea00f4017837b000a54dc8dc8a5d068a176c1a6811303721abc15283370722218c17987c124063514103407580a2018e39e806080a3002402884a905d1014602380851bee007c00486a1094a47dc5548321063e00542b0924b00a2004400491b91ae60422028c085000a11541cf404780120ba2017c00923ed007e106801f007a00140048eff1dde073c002880d1d4a01c4906401f800a002400f83db00c608340178eff1dde221c1ef80f2805f002400f83db0352083400281e91ddd007e0428009003e0ba40028eef1d4a044c07d8e1b041a3a3c1b68226803f001400480851dde00bc44383df041a089c44b91b8801300242f591b9000a002401e820d1bee00341ea8085022608e455890e30966011c7418a2c803330040f383ba801b06341fc83fd015500260068051003e083400c80090046095c0028ea500ea377c1a24075833e4bbc96487ce801b01fc00f80090032095c10482d5041a336c65287cf001a2ac4644931505da069c03a408f822604d203fd537003e00241068023003208242f68ab102e2183418a838280eb085405e405d815a1994334808305460342028c051000a27041f5813480a30024106802300320b5c16a8005022617b430687430a31007e031874300120064124820d003e0a8c752860d0bda1f74469911e803f018c004801904ae1f3c0dd80090f9e018c3a1801904ae040478c8013011e0244090832100a2063a004c20d0012007c02e813f1c6101762f68009003e083400280e900fd007e3a1805d0c1a17b4718400980320b5c16482d5041a01d41c380090e860404306800515ca0e9c009801f0bda27348c787d9100a09742b0823103c2273c4e083eb0682062c11081550445002655f83450012024c53a8af50dea2c1a09fc00501d3006457283a1011901d60b18c470736159403a805d00ca00641c3820d05ae08241c892c5164a0d1455f800901262c1c6db8ad280a314f420e4019803201440318743010a01fc08085ed00260c840174093a55629b43938af680a3014400c80051d4a024c03f85ed28e238c41a283ad1b52356c5aa8db081273a9400c808d1b521cf42e781f0811b0194044c093062e548a028c01900ea014403fc005237218343a2874307420d1411582091c6217c481783bf01860862028c01900ea17b48628e31000a33f41a24019841a0abc154873d0ce2173c1cd8bb5041a0abc39e82a90ce2173c1cd801f18ba080400c871f1a6247641f1808d027e0b7200cc20d055e1cf415486710b9e0e6c00c801318ba097c01182010bd2)) (q (ReplayFast.packedGroup 6 0x26742818193133e0b1c10289e715821adc15a81250bc6027c4338aa702de198455289e4804b05e43318090802b261446f802b03a608140aa82cf010a009400a8033104e07340da4033810a080c6d8402ba426074c01282c7040a0b3c11f8855010a000c00a801701fa01cc11480330531009e0c284cd04fd00961539449002b0a9446784a90049002e2dc81e080130d9c83f400380164fb4376800b05ae484c0278003023619e4005804f05ae484c001811b033e143404393ed09ba0cf40048015293a009c089840307f62fb40ef40279972001c665828c802b021c8d782ab07da100c48c40098236067c1d3829f0a2a269c20188aa8007013c005802b0e7646ac0ba82d70a1a021c9f6833d2426000c00a871500ae11f403880a90586009c00482691f4100262018061001101c60438dad1742043c03880c30659015e26e949d06ae015c0438c27197232841d283bf0c0205e475f4057874e27dc4f480b5049a26742018cfb11550056005802b0e764fb419e800300ae0f3c320801506420e0c2398c4880af013c16b800b0a1a021c9098057235e45fc1558c6280af002c16b850d010e013c9f6921300ea318c15580570586009c624826f19722ebc201806080af002c16b850d010e01c402b817880eb15040d482c31b5901c60a38dac80af021c02b8dad08060cb40a34057810e02a421b832d089e30f2027c00b05ae484c990814480970e64096402b80160b5c2869213000600ac043804b009e046c1579522809f021c025838500e9012e3b9866701ce1a8c225844f077e3aea015c1230017000c16b800b00ae01e4015804b00e203f42868087009e05e43d780b500c318f4074404f810e100c131832d1c563e6408382712901012e015807905ae14340438057001606c44bd804f0ee6128c0dd8131021500ae01581b100560b5c286808700ae02cc026402b80f20b5c28680870016001c03d802b293a1a541e78cb909460872015c00705ae1434043800322d603f403c80570d9e02342c58aff043e02640158d3b1c4500ae184804b005628d40308787082e025481f4099861219cc8978e93226218c4030408d85ae1434043800322d60c5c00d80fd00ae1f640468aff043e32c4a068a3480573ea48a2802b225d02363ec8013001601ec00382d7264a0e7437682d70a1a215405182af025901ee16b873b0a0e25ec2a481830b161a540b9843080f3015c00182d70a1a0d2418c8079009a0c7c19080fd0ac2005422a8929085901e604383df039a0d8202bc50d00ae001c0a5829e80af067c201829e80170b5c28684a90016015c03ac8df033e021c03a80a707f60cb43d24075833e021c413807503bd015e00582d70a1a021c016897b094a013a005c2d70a1a021c016897b094a12a4001800b01fa0f3c22a81bb104e10da027c41d23ee14f401d83bd160215ac2c0403b9672110402683bf0379000e042803527da484c16b850d010e008c3768002806f020c058804f177a00ec55080370c8e2e3a01dc0b10076013c5de8bb7033a22a440c883b17520b2c5738b8e809f00ec5db82db15420b340588731010623945c7403b80762a8401b8b8f0162020c3238bbd05ae00dc5c780b1010600ec5508647177a141c04b89e91752140407a815a807702c42868191177a14245d484ff05aa19649ff9162806f02c404184030596049c5504003811a00d400184e300760d2402b8037011a00d41a484e306ee33ec23686850c0214bc8824037811a00d4001834909c6015c67d8037074a01e201bc08d00061a241a4803509c6015c1bb8687221600ec01b82710a8201ec76881d101a6035c06a878722a21f843c9862901ee403c10d804e80f702340018687006a0d24271805701ee20c202bc54100f61a1c34480571fae43ba03dc54100f6079434290e517620edc351407b8a820262001c08d0a8200d43558349000601ec2e3809980ae4b1a03dc3770006023401a8349023a01ec89c9135071a43da03dc08d0a8200d435589f7059e0ddc09b8120800701ec00180350d56273407b81d680f7000c0468541006a1aac1a4807b0b8e3f5c7c7407b806a023435580988007023401a86ab000601ec04cc5c700ad01ee01a8065089e071c0c085c7058202648a18357074a4492001c08d006e00d413885410d560d2403d83170b8e06dc3c7878d0eee202c4168003094214b409f801b22860a8445c854e80f700dc2a086ab13ee09c40db8fd70f1e1ddc405855527a6127c069845f0b8e0f0c86c40798d0e1a241608181224a0d5c8b0405d9a460b3c100403b9b621ebc05286871f7100e64148f8e806b00d479a837b192d00d679a803506f601ec25489cd05ea3004a91817d0d0a0b3c9158772806b3cd4003837b009a00d41e2909c806b0dec03c821500760de401c846126ba0dec0268007006a0d240f884a7188e47dc60087751e3e083458c844100ba0c6c3b941f1842a0de401c846126ba0dec4e68007009a47dc1e281f121121bb4a05421586f6107201cc37b0692085420e86cf000e0134032803b2a460f143d286ed038e422402e8038842b001c1bd804d083a30041e2803b1f520854a91841d09520b3c9158c750ee508561688518842303cc1f580d0841b12fc69684290ad616ba104cfa9225e450474d8471213908060f9806280ef01dc5c8805a83d3102420281ec83c3) (q (ReplayFast.packedGroup 6 0x36006801d002e26f4007839100b60b2c10786b708a60342007c1f30052040c0cd80670186030429c8817103a1eec4218a2300fe22641658a0905c61adc2eb8895012a181455985dd0bbe16c450b86330f061e7c00781ef02521d5c06c82ba801b01fc00e80690816552440e876d018a26f4006801b078a01c2006c017001a26f40ca808c80d3016c4de8017003a01a406881390bae01c689b80351d3501a6068800d03ba16dc2eb84f90a61018602d80d123c20072021c017143a01fc3988043002e26f41c894bb144200ac44c8a172a9216d440e88b12a9a1db42ee85df0c6218dc31d80710f06288c27982db134201846758097013601a40a480f1001d010e09c801d943a005e00e8017142626f403580ae803b000c00b89bd003a02442db8a330bae010c0464091802e021400b801d00863a62041c06303e6011e90c901a80870fec21d401d833e005c0dd80d1137a0ff418c801a802f000c00e801717da01fc5118515137a175c01b8403005500de89b8035035d005e03f80031446000c00b801d008e00dc4de85d7170a211c04181f907a2010a041c017143600dc0018017003a011c4de85d7170a20fc41d83890d6a13b45b986371731011e5de81911766020c5cf872517b500de0238210803b005c65f80030a2e551a00bc01701222fb400e809d006d007600e807e813b26f4015807f134205440198a1480ef0f040f38a54808f100c095401780fe005c00ec73f01220e9c001802b1446268404b864700c603ac5048a150d9617dc38d801d18ad005e00b8003006e26f428a807f0b6a288c2eb9158802f12a401b89bd000601fc2da8063008e300418b801706ea006c8b2935d022618dc03b40478006011a048c1a10a122b2401b8509137a19f4048809902c231a40a1409985aa46a2048c5090266068460d82ae811b021474d4009845600248df400b8cfa002a03cc1e9011e101c04940758a82047c857407384b6000c00a8658809f097411b8024808b08248a2402b820200ac0398045017e01d40fb804f004a0404392829f065a021c3318015015e34ac2eb87c3107642ea027c2cf009d01ce1ff8104809f01cc03a81f7008a02fc0578d2b0f8620ec3e981008057040403a81f7009e045c02280bf00560094167808c8057011405f807503ee01e40828101009e045c09a802b011b02bc2eb8d688057040400a80dd125616d431c8295108200ac42d84dd167e1a4203cc07503ee011405f8079011a0b1c105408d8ef601ee167802480f3011405f88b9015d01d61698101000604141ff8045017e376405740738592082a027c07303ee013c02280bf00060c9408284fb0202108455e882280e701e40398105053e011405f85050202175c367807b01ba18dc8a28659059e01d203dc045053e040400a80af074e1e8203cc10100f20fec0e2407980e6041402280bf020205442eb85050bee007410280af074e01d4975873f0d6204ea03ac045074e02bc09a80bf020203741a085b50a56283a039c10107fe011405f88b9009f08140574045809e011416882db03ee01ec057404f85b607dc1688079008b01d4039801500060b5432c829f004a07dc06e8639009e040439285d709fe1b5c8b18509008a04341038bed01f210cc0b4407580e6005400182d50cb200940fb80dd0c7204040e285d707f64512039c29f000607dc16a8025015e013c16580730c7e01d402284e91cae0a0c18682e5085501d6284800303ee0b5401280730c7e070c03a404f800607dc35b804e80f7023414f407582021b3c32c85091ac101ce08085d700e618fc16a802480e703e4039807b0e7e0b2c10586b702021c9436c887110de1efc421816d008a3c34254807526ee081a039c2cb04161adc080872501ba18dc36c886d10b60d04039408d8202041427a92ab24c20424088954f06a101ee08083fb197e071203cc101022e178c0828391112901d627f81010bae01d43fe886d0dbd01d607c81c5090e0c6427f81010bae116422e841101de011403a87e910de1b7a03ac1c5063213fc057810107f6175c1e4838702c202fc6b480bb022d013e165820a80670b7c3b89298805718e40bb4025804a00cc16889e8804b013c001803313d200544f78025009e000c01989e9002a19644fb802b00e900ce027800313f200cc05a40738cca12243474033806609347fa899c806701cc1268199009e000c65f89f7030e01d405a94090066223c4db4075809e000c4fc4073816a00cc0278003083602140d38e9a809f013c146807300c6013c46f407380e6013c03a8a8905b61ab203ac4fb13e501ce05a89f3040a01ca027c04f13d201d405a8033255627ca039cd4113d1013e039804f05a2081453e407589e627ca039c9f309e607cc031804f049a02d44f987310066066c90d92f105a229aa027c07313e602d4459807513e613dc0cb80b500661e8c40c91fd0282013c145407593e613dc16389f3016a00cc95589e880e72744039820513d227cc0cb80b5006613dc3d188230f9635044f48d2b050101ce16989f3032e02d401984f70f46208c3e592ad13d101c6033809c80c3025c5ea4057806a0212012c0870049013e19692828067100c126402b810e19f433186cf00560814141899f158216d42f185d70cfa4ffc1f4899d1082140c42d84ab0fe900ae043867d0cc60cb49ff86cf0e56) (ReplayFast.packedGroup 6 0xd8c8e38499145501561dd8e9a80a7107402680531d760efc7c84053809a014c713803b07fa01b2029c04d000a0eea027c05907722ce201dd1f70fb600ea025c8c7078a039a023c1110f4900de6028f7e800b001400a402ba1da011c784402383d6546c195400580ca00dc18b80f700360014011808903ea07942364005810a015c01b80f7178a014c02a8317003600ac9098005146e059c02581db08da4562025ced7077e4022002c057006e484c18b801b01ee00140fa4037806e021402b837c806f00ac04280570692019479a8089006e07941198fd71bba1134408403780ca3cd404481e5005608cc8768f09059e020a015c025067e019401580f726b23cd4044824103ad00ae1aa802b004a019479a808903ca2c72015c355004a019479a808903ca09046ee40298016089a00ac037001e063401580151392102ca5c92ab09061374025811911ad00560018029002a012e025800e806f081401b404b805606644e7818d02c62afc20187408053063400189cf0e4a00ac0258029006e003c9c987c710862092025c205139a063400189cf0e4a00ac00793930f8620ec02582c905aa26ec4cc82b51385012e015818d0006273c392800f27261f0c41d89cd004a18e40b18abf0dbd00de169818d0096272401b80290bc622544e7404b8056000c014818d139e35f41688998805300a44da4033a37e00046d8402980c60b4c4f18063006603ec00a802913b900ce4f0802b00c603ec2da803313ba237416989e28067012c030802b13aa03ec201872b0b6a018c00189e30bae1814420885b0066275c5f6921313b6120c332868b0c6e2762019c0fb0056100c031803305a2266a025c04b13ba19f446c80fb0056102c01b85b500c6053414a807a809703ec0218025009618e4001867d0cb2175c0e3404b8006278a021c2cf00c500f67af81d91c5100de0cd802a806b1504a91402f944226c45348d5114210076027821305aa0b2406740178bae28ca006c3bf1df50006948841d01fa021c000875d1f3a005c01a8025090605541028013055e0aa40d1869b0bea00340a9801f03fe092a006c00d1bb61c6c0158109003a045200fc94102a5007600682831bb6007c008863f0311000600b8087006a120c94882d102b20554009801d076a0c5c020800117024d740fd81aa803b003401288650522038ca5c4017810e54ec01280852522005c59a81bb1c4e0b6c519801d078229542eb8fc922190076042863f037d005e9488085004a1d7416880171b2a0ed200bcd8702ca2a0a005c02b005e002c02580df059e018c0f9800f0466102403e90272432001a005c00b06920214040802b200a03a2005c02f04660d24042800b1d62005c03181f329d9005e1a48085002e0bec1154017805e007400b8349010a00bc11982f100c600f41a081f30812333200bc2cf002d00be01b8349010a00bc3fb822a806f00bc012801d0006012c03080df139a00dc007802b08920664204863900d100de0178025003a081403089cd0096000c0158449136a102431c849516fd00be0128349010a0074001828323520a3c102808100560b1c7d5802f009601842248409139a26d44e286391b1500be12182411d6601cc714401d869200740058085006e00bc00e800b0692012c030820500cd00be1a4801d001601ac688802f0692010a035c00f092e062ca5c406981962182033d4d1083d0186035802a809703fc0c64043810a00de9b28ea6805f062c017401d99ba273400e8063006e037c1a48085034a3a9a01bc079011e02ac049809f00d6066c064876d103a0b4c0b8401d80f200740478205001e00f46e3401d806e007410280791a2252e40074037840a0674531401d81be273400e82050085007603c873305ee371c76987c503da2fcc3cd806b26661c6a00cc1c7048e38aa009c4a9094600d42418013003208141bf8329003a27340ca8036803b01340038003001e061c015801d0132025c440401d83320bdc3e28801003a49bc231843f033e25e44e1401d938a25e40564019802600d4015840300320632009c2050952120c1ba935d00260c5c24180030fb2157c00e81a10132099416a812d072e0e6c284841880270c5c00180130082007404c816104ca012a00ec3a702a2006c00e89cf001e0e5453b819f298613c416289c112f22faa02dc4151575007600789cf0f420632007c07f001e288c00e80298056066c44a86fb08a5003e01582db003a01fc4d0840b0e62053a006c01d0272005c00682db0f02007400780d1019a4b6c16b82cd1032009410791fd13160572007c017001a0b6c3c0801d0052003c270805a801f007400682db005201840b584b5002e1e041668067017a2a4c398800f0d722e941c384bc80cf003400e82db0052018400b878109ca14cc40b8819101e47f400e84e5002e0b6c3c082d7059a00949a8800f11422e2a030c0a101e62a5c39882d7189e009407a8b988053005c006804305b61e0400e8029143600b435f955109ba016e299881d0eda364406340298086003400b82db0f0200740b5802d14361afcaa884dd0a6620648fe93951341003e8d18460801b007400b800d1446003c0688063072204e427c84210bae206467687e7079607e2007c063003a288c0068103002e0fd403f8a152a92102c40c87e709f2175c1e5400d80c600346c880610199)))) (q (q (ReplayFast.packedGroup 5 0x2416780630492094416482d705aa00840fe824f0426001400e802906ea004c9ae80190742166200ec2cf001e0b540028e6d0a4a1c7c3c0872105f21f143f1801d06ea4d7400a81090b3100762418317002a07940f1811106e60072003c005000e011490c8f67205248bc8104017800a005a013c005009a079c0154019845a003a00bc03d03ce263a004c017049e0024a24800905f6018c00b824f00020014136826b0e36009c1658153055e50aca18817f03fe159c5fb83810031009e07280168033001498e873f17560052004c017049e001400482c7040a0b44a188567002a46ec8fc8e308013005c1278001001e009c8bd8dcd268a159c1668009000a375c00c40098002009407786ab001205ec5ab8aea804f018c00b824f004207ec13a81568043001400cce310029002601280051d56090c115803306e2002200bc027000a0e14010801904a251240108019004e2f74002826b002a34841898e3d078a00d400b81ba806b00140308bff1cf1009e00c8bdd12620086010801904a2187c72e802517ba001400a85f11c6200d400782ff0602017c13a8277031e239c0134035800a0a4411581e7078a42aa010c0530029006602a8349004200d41248025000a00ec1c092090032012c0f381d9009d015602b81bb00420bec01a8249004a0a0c109803b0032012c0f3804903b2018c00793710f8a1ecc02780ed04d648240fd847916fa099c5e3404f800a004463d8f5e8077015c0108249004a001401c803b00aa079c0274055806a01543af4057804200d41248025002a018400cc00500320f144b6404f807a091c0084035804200d400a403985f6092402740358492009401a81e70071013e0e791770392303201ac0051c3e091c73e4021806a00841a4804f00b200145a18fd70f1e015c3ea81e3076a016c3ed888480b3150403a8db1048e0162025c04b0ebd013e2c48349000a21d40d9875f0f1e1f5402d8c6b009d016e1d588031b1d015e52a8b3b0fb6389201ac035004a005471390c10f0e1e7402b40358a82047c65e4021806a008202cc3c51df5008601280211c4e005416790c100c61e1c3c781f30f3a1f5402c803b03c601840d692c08077001401d4059800a0134030801c809b380c73d8d231c8500ee1dd91e8803b0b3c16b801c804301340128e2721821e1c3c7879d0faa015c02c800514aa00ec01092c080b3078ca91405780ae078c776908100ba405202bc0051c0639ec02e8e4280a7001402d404d80a601345d8805580761072026c41d00aa3aec7c883bf009901560298e27000a013401d87730e3a0eea029c41d00a6008602a83b70041015600291f700aa) (q (ReplayFast.packedGroup 4 0x8cc0038005071e0aa434f80351c7a0c4c6fe8016806b162c1978b708067042400d402f800a00ba009c3750026068c1818648805f38bc71e8d230625007e0039449288a2ed433882b1003d007600380051ba5006600285f1003a0064115402b800a07940f3822a8053018400a400b846601440f980050016395444e8b270546460490c8e2f0029000e28b80030a2100860038005038e3ac47158e5b27e23aa2008c007000a38546fd8dff27e23832006c007006d002600386750879001e004861f000e0082004c011000e009400482fb001a0b44ac64011800e004430f802180122f94016930a80230084003800900c600ac154826f04da09ac008804101c204bc05b8cd7156e075468f8bca8023008400382a904d600140088021000e0aa41358025048e00a2015c0090042001c01286070072001401482470023004400a4029802e0052010c007004a0024045800d80ea15046d888c9048e003200ec00503ca078c72492191d61001e004824904660c5c167806303e6001c01f8015003300142f881e72156486480b4007859e003c16a82d7059209441248213000e1aac00a8297005d001e164824904a20b3c16a80630042115c007824f0466120c00c93d1000e00a4a4a8013160a4a1c3f2400780c607cc353873f16be042400340198906) (ReplayFast.packedGroup 3 0xbec03181fd03f61f3c009801b26ba04f2003c3170002009416a82fb00c600540f98255000a45ac12b8271036e1e1c3ce802f03721e344168283001e0cac3e2879b000e079c01480170035001e0038005004231140f580112432392c72093f11c31005e002802301b611b4061810722b201bc8b24001802e005400e8001111200d2000c01d0466005c00082fb002a001c8cd93211522347c6e0815f00690076119801705f6018c020801f2335005e17d8015000a007400b838f1f3600b461d8385000e011c088823b10f500b600e838f005a08cc17d800705ba412c3628003006100d60028076802f005400e82fb00c6))) (q (ReplayFast.packedGroup 2 0x3e012825504ae00148b58271036e1e1c3ce82fb00c607cc013800b0b1a00bc0fe82d505ae1f3c0e5827305b200d2005c0250092002c7eb400785f6018c00a81f30002009412a800522d6095c13881b70f0e1e7401782d505ae0c5c003800f0546004400d8b5f0279004618b84a916be00ca007c0fd062e) (q (ReplayFast.packedGroup 1 0x9402181f300320052000c2fb00c607cc000802504aa00148b582d504ae005413881b70f0e1e7401781fd000e009c005800f181a02e401a84c50005) (ReplayFast.packedGroup 0 0x540008005000600ac004800d252622240e040038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32715 : (runProg 6 (evenMask 217) (s32715,get4 s32715 0) p32715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7382 u104 104),(R u1 Z3 1)⟩,⟨Z1174,(R (R Z4986 u12 12) u76 76),Z1174,Z1174⟩,⟨(R u38 Z2045 38),(R Z5842 u106 106),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2871,(R Z6719 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R Z190 u84 84),Z3978,(R Z7650 u118 118),(R Z190 u84 84)⟩,⟨Z1393,Z5091,Z1393,Z1393⟩,⟨Z2241,(R Z6032 u70 70),Z2241,Z2241⟩,⟨Z3080,Z6850,Z3080,Z3080⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4743 u12 12) u76 76),(R Z7784 u116 116),(R Z485 u12 12)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5275 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u38 Z2366 38),(R Z6266 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3242 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4887 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1868 u116 116),(R Z5625 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2547 49),Z6583,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R Z7116 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7468 u85 85) u104 104),(R u65 Z29 65)⟩,⟨Z1265,(R (R Z5010 u12 12) u76 76),Z1265,Z1265⟩,⟨Z2109,Z5863,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6740,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4098 u12 12) u76 76),Z7677,(R u15 Z309 15)⟩,⟨(R Z1420 u12 12),Z5146,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2268 u12 12),(R Z6072 u70 70),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3113,(R Z6872 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R Z562 u76 76),(R Z4776 u84 84),(R Z7813 u118 118),(R Z562 u76 76)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5309 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6411,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7012 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4910 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1925 38),Z5731,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2634 113),(R Z6622 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7152 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7596,(R u65 Z70 65)⟩,⟨(R u18 Z1302 18),(R (R Z5035 u12 12) u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2145,(R Z5954 u70 70),Z2145,Z2145⟩,⟨Z2986,(R Z6780 u85 85),Z2986,Z2986⟩⟩,⟨⟨Z354,(R Z4206 u84 84),Z7744,Z354⟩,⟨(R u94 Z1483 94),Z5179,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2327,(R (R Z6094 u70 70) u118 118),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4823,(R (R (R Z7830 u104 104) u116 116) u118 118),Z671⟩,⟨Z1813,Z5521,Z1813,Z1813⟩,⟨Z2499,Z6472,Z2499,Z2499⟩,⟨(R u127 Z3297 127),(R (R Z7028 u70 70) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z937,(R (R (R Z4929 u12 12) u76 76) u84 84),Z937,Z937⟩,⟨(R u38 Z1941 38),Z5764,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2671,(R Z6651 u104 104),Z2671,Z2671⟩,⟨Z3614,Z7169,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,Z7618,(R u65 Z129 65)⟩,⟨Z1343,(R (R Z5051 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2191,Z6000,Z2191,Z2191⟩,⟨Z3018,Z6820,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4586,(R Z7760 u116 116),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5232 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2350 38),Z6147,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3203 u30 30),(R Z6961 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4861 u106 106),(R Z7850 u116 116),(R Z719 u70 70)⟩,⟨Z1830,(R Z5559 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2527 113),Z6552,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7066 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z980,(R (R Z4964 u12 12) u76 76),Z980,Z980⟩,⟨(R Z2028 u104 104),Z5788,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6684 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7357,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R Z7390 u118 118),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4991 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2049,(R Z5848 u106 106),Z2049,Z2049⟩,⟨(R Z2884 u24 24),(R (R Z6724 u70 70) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z194,Z4034,(R Z7657 u116 116),Z194⟩,⟨Z1398,(R Z5108 u106 106),Z1398,Z1398⟩,⟨Z2245,(R Z6050 u70 70),Z2245,Z2245⟩,⟨Z3091,Z6855,Z3091,Z3091⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4747 u12 12) u76 76),(R (R Z7794 u116 116) u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,(R Z6284 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4893,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),Z5647,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6591 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R (R Z7473 u85 85) u104 104),(R u1 Z36 1)⟩,⟨Z1282,(R (R Z5015 u12 12) u76 76),Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z5869,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6745 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4110 u12 12) u76 76),(R Z7683 u118 118),(R u15 Z320 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5154,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2285,(R Z6078 u70 70),Z2285,Z2285⟩,⟨Z3120,(R Z6876 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z630 15),(R Z4781 u84 84),(R Z7818 u104 104),(R u15 Z630 15)⟩,⟨Z1765,(R Z5436 u106 106),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6431,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4915 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5736 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2652,(R Z6631 u104 104),Z2652,Z2652⟩,⟨Z3555,(R (R Z7156 u104 104) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R Z7602 u116 116),(R u1 Z91 1)⟩,⟨(R u94 Z1315 94),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2149,Z5968,Z2149,Z2149⟩,⟨Z2990,(R (R Z6790 u85 85) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R Z378 u24 24),(R Z4238 u84 84),(R Z7748 u104 104),(R Z378 u24 24)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5186,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2331,(R Z6099 u70 70),Z2331,Z2331⟩,⟨(R u127 Z3165 127),(R (R Z6898 u70 70) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4842 u106 106),Z7836,Z693⟩,⟨Z1818,Z5534,Z1818,Z1818⟩,⟨(R Z2504 u104 104),Z6534,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3316,(R (R Z7032 u70 70) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z960,(R (R (R Z4933 u12 12) u76 76) u84 84),Z960,Z960⟩,⟨(R u38 Z1945 38),(R Z5770 u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2706 49),Z6659,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R (R Z7304 u85 85) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z153,Z3874,Z7626,Z153⟩,⟨Z1366,(R (R Z5056 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2217,Z6007,Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R Z6826 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4680,(R Z7764 u118 118),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5248 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2354,(R Z6158 u116 116),Z2354,Z2354⟩,⟨(R u94 Z3216 94),(R (R Z6969 u70 70) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4866,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R Z5568 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2533 113),(R Z6560 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7081 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z990,(R (R Z4968 u12 12) u76 76),Z990,Z990⟩,⟨(R u38 Z2033 38),(R Z5820 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2837 127),(R Z6695 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3675,Z7361,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7397 u118 118),(R u65 Z19 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5000 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2084,(R Z5852 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R (R Z6728 u70 70) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4066 u12 12) u76 76),(R Z7665 u118 118),(R u65 Z238 65)⟩,⟨Z1405,(R Z5120 u106 106),Z1405,Z1405⟩,⟨Z2253,(R Z6062 u70 70),Z2253,Z2253⟩,⟨Z3095,(R Z6861 u118 118),Z3095,Z3095⟩⟩,⟨⟨Z512,Z4754,(R Z7798 u104 104),Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5294 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6310 u85 85),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z7004 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,Z4899,Z758,Z758⟩,⟨Z1897,Z5686,Z1897,Z1897⟩,⟨(R u49 Z2595 49),Z6600,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R Z7135 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R Z7571 u104 104),(R u1 Z40 1)⟩,⟨Z1287,(R (R Z5019 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2137,Z5890,Z2137,Z2137⟩,⟨Z2968,Z6767,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z335 79),(R Z4123 u84 84),(R Z7734 u104 104),(R u79 Z335 79)⟩,⟨Z1447,Z5168,Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6083 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3124,(R (R Z6881 u116 116) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4809,(R Z7822 u104 104),(R u79 Z647 79)⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,⟨Z2475,(R Z6444 u118 118),Z2475,Z2475⟩,⟨(R u63 Z3272 63),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z4919 u12 12) u76 76),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u38 Z1933 38),Z5744,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2660,(R Z6639 u104 104),Z2660,Z2660⟩,⟨Z3572,(R Z7160 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z113,Z3848,(R Z7609 u116 116),Z113⟩,⟨(R u94 Z1321 94),(R (R Z5043 u12 12) u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2153,Z5984,Z2153,Z2153⟩,⟨Z3002,Z6810,Z3002,Z3002⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4370,(R (R Z7752 u104 104) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5215 u84 84) u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2341,Z6120,Z2341,Z2341⟩,⟨Z3182,(R Z6920 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R Z697 u30 30),(R Z4852 u106 106),(R Z7841 u116 116),(R Z697 u30 30)⟩,⟨Z1822,Z5539,Z1822,Z1822⟩,⟨(R u49 Z2514 49),Z6540,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z7053 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4952 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2001,Z5775,Z2001,Z2001⟩,⟨(R u113 Z2743 113),(R Z6666 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,Z7331,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z164,Z3878,(R Z7632 u118 118),Z164⟩,⟨Z1375,(R (R Z5066 u84 84) u106 106),Z1375,Z1375⟩,⟨Z2224,Z6016,Z2224,Z2224⟩,⟨(R u127 Z3051 127),(R Z6841 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z466,(R (R Z4733 u12 12) u76 76),(R Z7768 u118 118),Z466⟩,⟨Z1606,(R (R Z5261 u84 84) u106 106),Z1606,Z1606⟩,⟨Z2358,Z6168,Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4878,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1838,Z5581,Z1838,Z1838⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z7100 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z4973 u12 12) u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2037,Z5832,Z2037,Z2037⟩,⟨(R u127 Z2847 127),(R (R Z6703 u116 116) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3694,Z7371,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7446 u85 85) u104 104),(R u65 Z24 65)⟩,⟨(R Z1259 u17 17),(R (R Z5006 u12 12) u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2104,Z5856,Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z6733 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4079 u12 12) u76 76),(R Z7669 u104 104),(R Z268 u22 22)⟩,⟨(R Z1415 u12 12),(R Z5141 u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2263,(R Z6067 u70 70),Z2263,Z2263⟩,⟨Z3101,(R (R Z6866 u104 104) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),Z4765,(R Z7802 u104 104),(R u79 Z551 79)⟩,⟨(R u38 Z1723 38),(R Z5299 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6320 u85 85),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3259 127),(R Z7008 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5725 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2609 49),Z6612,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,(R Z7143 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7590 u104 104),(R u1 Z44 1)⟩,⟨Z1292,(R (R Z5031 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2141,Z5918,Z2141,Z2141⟩,⟨Z2978,Z6775,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R Z7739 u118 118),(R u79 Z344 79)⟩,⟨(R Z1471 u30 30),(R Z5173 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2317,(R Z6088 u70 70),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z6889 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4818,(R Z7826 u104 104),(R u79 Z658 79)⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨Z2479,Z6460,Z2479,Z2479⟩,⟨(R u127 Z3292 127),(R (R Z7024 u70 70) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,(R (R (R Z4924 u12 12) u76 76) u84 84),Z917,Z917⟩,⟨(R u38 Z1937 38),Z5750,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2667,(R (R Z6646 u104 104) u118 118),Z2667,Z2667⟩,⟨Z3585,(R Z7164 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R Z7614 u104 104),(R u65 Z118 65)⟩,⟨Z1330,(R (R Z5047 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2157,Z5994,Z2157,Z2157⟩,⟨(R Z3014 u106 106),(R Z6815 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4506,(R Z7756 u116 116),(R u1 Z420 1)⟩,⟨(R u94 Z1545 94),(R Z5224 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R (R Z6929 u70 70) u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),Z4856,(R (R Z7846 u116 116) u118 118),(R u94 Z709 94)⟩,⟨Z1826,Z5546,Z1826,Z1826⟩,⟨(R u49 Z2521 49),Z6546,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3328,Z7062,Z3328,Z3328⟩⟩,⟨⟨(R u18 Z973 18),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2022,Z5783,Z2022,Z2022⟩,⟨(R Z2775 u22 22),Z6675,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3642,(R Z7341 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z174,Z3883,Z7646,Z174⟩,⟨Z1388,(R Z5071 u84 84),Z1388,Z1388⟩,⟨Z2236,(R Z6024 u118 118),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R Z6845 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4738 u12 12) u76 76),(R Z7778 u104 104),(R Z481 u12 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5269 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u38 Z2362 38),Z6255,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3237 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4883 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1853,(R Z5601 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2543 49),(R Z6574 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7108,Z3420,Z3420⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z4978 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2041 38),Z5836,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2855,(R Z6712 u118 118),Z2855,Z2855⟩,⟨Z3704,(R Z7378 u104 104),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z7386 u118 118),(R u1 Z5 1)⟩,⟨(R Z1181 u85 85),(R (R Z4987 u12 12) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u38 Z2046 38),(R Z5843 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2881 u24 24),(R Z6721 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3998,Z7651,(R (R Z191 u76 76) u84 84)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨Z2242,(R Z6038 u70 70),Z2242,Z2242⟩,⟨Z3085,Z6851,Z3085,Z3085⟩⟩,⟨⟨Z502,(R (R (R Z4744 u12 12) u76 76) u106 106),(R Z7788 u116 116),Z502⟩,⟨(R u88 Z1649 88),(R Z5276 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2367,(R Z6268 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R Z6995 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4888 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5634 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6584,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3460,Z7117,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R (R Z7469 u85 85) u104 104),(R u65 Z31 65)⟩,⟨Z1268,(R (R Z5011 u12 12) u76 76),Z1268,Z1268⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R Z6741 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4100 u12 12) u76 76),(R Z7679 u116 116),(R u15 Z315 15)⟩,⟨Z1424,Z5147,Z1424,Z1424⟩,⟨Z2273,(R (R Z6074 u70 70) u104 104),Z2273,Z2273⟩,⟨Z3116,Z6873,Z3116,Z3116⟩⟩,⟨⟨Z618,(R (R Z4777 u84 84) u106 106),(R (R Z7815 u116 116) u118 118),Z618⟩,⟨(R Z1761 u102 102),(R Z5310 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7013 u70 70) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4911 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1926 38),(R Z5733 u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2635 113),(R Z6623 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R Z7153 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7597,Z88⟩,⟨(R u18 Z1303 18),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2146,(R Z5955 u70 70),Z2146,Z2146⟩,⟨Z2987,(R Z6783 u85 85),Z2987,Z2987⟩⟩,⟨⟨Z366,(R Z4210 u84 84),(R Z7745 u116 116),Z366⟩,⟨Z1492,Z5180,Z1492,Z1492⟩,⟨Z2328,(R (R Z6095 u70 70) u118 118),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z6895 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4825,(R (R Z7831 u104 104) u116 116),Z676⟩,⟨Z1814,(R Z5525 u106 106),Z1814,Z1814⟩,⟨(R Z2501 u104 104),Z6474,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z939 u17 17),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u38 Z1942 38),Z5765,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2672,(R Z6652 u104 104),Z2672,Z2672⟩,⟨Z3615,(R (R Z7170 u116 116) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R Z7620 u116 116),(R u65 Z130 65)⟩,⟨Z1344,(R (R Z5052 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2210,(R Z6003 u104 104),Z2210,Z2210⟩,⟨(R u63 Z3019 63),(R Z6822 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4654 u106 106),(R Z7761 u118 118),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5234 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2351,Z6148,Z2351,Z2351⟩,⟨(R u94 Z3210 94),(R (R Z6964 u70 70) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4863,(R Z7851 u118 118),(R u15 Z726 15)⟩,⟨Z1831,Z5562,Z1831,Z1831⟩,⟨(R u113 Z2529 113),Z6555,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩,⟨⟨(R u18 Z984 18),(R (R Z4965 u12 12) u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2029,(R Z5817 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6688,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,Z7358,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R Z7392 u116 116),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4992 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2050,(R Z5849 u106 106),Z2050,Z2050⟩,⟨(R Z2885 u24 24),(R Z6725 u70 70),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4050 u12 12) u76 76),(R Z7658 u118 118),(R u1 Z200 1)⟩,⟨Z1399,Z5111,Z1399,Z1399⟩,⟨Z2247,(R Z6051 u70 70),Z2247,Z2247⟩,⟨Z3092,(R Z6856 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4748 u12 12) u76 76),(R Z7795 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,(R Z6286 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4894,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1874 38),(R Z5656 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2575 113),(R Z6594 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,Z7132,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7477 u85 85) u118 118),(R u1 Z37 1)⟩,⟨Z1283,(R (R Z5016 u12 12) u76 76),Z1283,Z1283⟩,⟨(R Z2133 u106 106),Z5870,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,(R Z6746 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4114 u12 12) u76 76),(R (R Z7685 u116 116) u118 118),(R u79 Z328 79)⟩,⟨(R Z1443 u76 76),Z5155,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2289 u106 106),(R Z6079 u70 70),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3121 u116 116),Z6877,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4801,(R Z7819 u104 104),(R u15 Z634 15)⟩,⟨Z1785,Z5443,Z1785,Z1785⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7017 u70 70) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4916 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1930 38),Z5739,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2655,(R Z6632 u104 104),Z2655,Z2655⟩,⟨Z3559,(R Z7157 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,Z7604,(R u1 Z92 1)⟩,⟨Z1317,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1317,Z1317⟩,⟨Z2150,(R Z5970 u85 85),Z2150,Z2150⟩,⟨Z2991,(R Z6792 u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z379 u24 24),(R Z4242 u84 84),(R Z7749 u104 104),(R Z379 u24 24)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5187,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2338,(R Z6100 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4846,(R Z7838 u118 118),(R Z694 u30 30)⟩,⟨Z1819,(R Z5535 u106 106),Z1819,Z1819⟩,⟨(R Z2505 u104 104),Z6535,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z961,(R (R (R Z4934 u12 12) u76 76) u84 84),Z961,Z961⟩,⟨(R u38 Z1948 38),(R Z5771 u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2707 49),Z6660,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z7325 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3875,(R Z7628 u118 118),Z160⟩,⟨Z1369,(R Z5059 u84 84),Z1369,Z1369⟩,⟨Z2218,Z6008,Z2218,Z2218⟩,⟨(R u127 Z3045 127),(R Z6827 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4694,Z7765,(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5251 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2355,(R Z6159 u116 116),Z2355,Z2355⟩,⟨(R u94 Z3219 94),(R Z6970 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4867,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1835,(R Z5569 u106 106),Z1835,Z1835⟩,⟨(R u113 Z2534 113),(R Z6562 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z7095,Z3392,Z3392⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4969 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z2034 38),(R Z5821 u106 106),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2840 127),(R Z6696 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3680,(R Z7363 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7422 u85 85),(R u65 Z20 65)⟩,⟨Z1235,(R (R Z5002 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2086,Z5853,Z2086,Z2086⟩,⟨(R u49 Z2921 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4070 u12 12) u76 76),Z7666,(R (R Z244 u70 70) u85 85)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2254,(R Z6063 u70 70),Z2254,Z2254⟩,⟨Z3096,(R Z6863 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z530 15),Z4756,(R Z7799 u104 104),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5295 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2397 u106 106),(R Z6311 u85 85),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),(R Z7005 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4900,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5710 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2596 49),(R Z6603 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,Z7136,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3797,(R Z7575 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1288,(R (R Z5020 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2138,Z5903,Z2138,Z2138⟩,⟨Z2971,Z6769,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z340 79),Z4134,Z7736,(R u79 Z340 79)⟩,⟨Z1464,Z5169,Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6084 u70 70),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3125 63),(R Z6882 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4814,(R Z7823 u104 104),(R u79 Z648 79)⟩,⟨Z1796,Z5484,Z1796,Z1796⟩,⟨Z2476,Z6448,Z2476,Z2476⟩,⟨(R u63 Z3273 63),(R (R Z7021 u70 70) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4920 u12 12) u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u38 Z1934 38),Z5745,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2664,(R Z6640 u104 104),Z2664,Z2664⟩,⟨Z3575,(R Z7161 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,Z7611,(R u65 Z115 65)⟩,⟨Z1324,(R (R Z5044 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2154,Z5990,Z2154,Z2154⟩,⟨Z3004,(R Z6811 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z406,Z4378,(R Z7753 u104 104),Z406⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5218 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2342,Z6130,Z2342,Z2342⟩,⟨Z3188,(R Z6922 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u94 Z703 94),Z4853,(R Z7842 u118 118),(R u94 Z703 94)⟩,⟨Z1823,Z5541,Z1823,Z1823⟩,⟨(R u49 Z2515 49),(R Z6541 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7055,Z3324,Z3324⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4955 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,Z5779,Z2015,Z2015⟩,⟨Z2755,(R Z6667 u118 118),Z2755,Z2755⟩,⟨Z3637,Z7333,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,Z7643,(R Z165 u12 12)⟩,⟨Z1376,(R Z5067 u84 84),Z1376,Z1376⟩,⟨Z2229,(R Z6019 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6842,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z469,(R (R (R Z4734 u12 12) u76 76) u84 84),(R Z7769 u104 104),Z469⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5262 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u38 Z2359 38),(R Z6236 u85 85),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3233 63),(R Z6977 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4879,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1844,Z5583,Z1844,Z1844⟩,⟨(R u113 Z2540 113),Z6568,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,Z7102,Z3412,Z3412⟩⟩,⟨⟨Z1129,(R (R Z4975 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2038,Z5833,Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R (R Z6704 u116 116) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z7374 u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R Z7450 u85 85) u116 116),(R u65 Z25 65)⟩,⟨(R Z1260 u17 17),(R (R Z5007 u12 12) u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2105,Z5857,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6735,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4082 u12 12) u76 76),(R (R Z7670 u104 104) u116 116),(R u15 Z302 15)⟩,⟨Z1416,Z5143,Z1416,Z1416⟩,⟨(R Z2264 u12 12),(R Z6068 u70 70),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3107,(R (R Z6867 u104 104) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z555 79),(R Z4770 u84 84),(R Z7806 u118 118),(R u79 Z555 79)⟩,⟨Z1736,(R Z5301 u84 84),Z1736,Z1736⟩,⟨Z2401,(R (R Z6344 u85 85) u118 118),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z7009 u70 70) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4906 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5728,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z7144,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3823,Z7591,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1296 18),(R (R Z5032 u12 12) u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2142,Z5931,Z2142,Z2142⟩,⟨Z2979,(R Z6776 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z346 79),Z4174,Z7740,(R u79 Z346 79)⟩,⟨Z1473,(R Z5174 u106 106),Z1473,Z1473⟩,⟨Z2318,(R (R Z6090 u70 70) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6891 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4819 u106 106),(R (R Z7827 u104 104) u116 116),(R u79 Z659 79)⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨Z2492,Z6464,Z2492,Z2492⟩,⟨(R u127 Z3293 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z922,(R (R (R Z4925 u12 12) u76 76) u84 84),Z922,Z922⟩,⟨(R u38 Z1938 38),Z5751,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2668,(R (R Z6647 u104 104) u118 118),Z2668,Z2668⟩,⟨Z3589,(R Z7165 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R (R Z7615 u104 104) u116 116),(R u65 Z126 65)⟩,⟨(R u94 Z1333 94),(R (R Z5048 u12 12) u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2158,Z5995,Z2158,Z2158⟩,⟨(R Z3015 u106 106),(R Z6816 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4562 u106 106),(R Z7757 u118 118),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5225 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2347,(R Z6142 u104 104),Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R (R Z6930 u70 70) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z710,Z4857,(R Z7847 u116 116),Z710⟩,⟨Z1827,Z5547,Z1827,Z1827⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6547,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3342,Z7063,Z3342,Z3342⟩⟩,⟨⟨(R u18 Z974 18),(R (R Z4960 u12 12) u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2024 u104 104),Z5784,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2806,Z6676,Z2806,Z2806⟩,⟨Z3644,Z7342,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z180,Z3885,Z7647,Z180⟩,⟨Z1389,(R Z5072 u84 84),Z1389,Z1389⟩,⟨Z2237,Z6028,Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R Z6846 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4739 u12 12) u76 76),(R (R Z7779 u104 104) u116 116),(R Z482 u12 12)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5270 u84 84) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u38 Z2363 38),Z6256,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),(R Z6981 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4884 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1859,Z5607,Z1859,Z1859⟩,⟨(R u49 Z2544 49),(R Z6575 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7111 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z4980 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u38 Z2042 38),(R Z5838 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2859,(R Z6713 u70 70),Z2859,Z2859⟩,⟨Z3706,(R Z7379 u104 104),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7387,(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4988 u12 12) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2047,(R Z5846 u106 106),Z2047,Z2047⟩,⟨(R Z2882 u24 24),(R Z6722 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4022 u106 106),(R Z7653 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨Z2243,(R Z6040 u70 70),Z2243,Z2243⟩,⟨Z3086,(R Z6853 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4745 u12 12) u76 76),Z7790,(R Z506 u76 76)⟩,⟨(R u88 Z1652 88),(R (R Z5285 u84 84) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u38 Z2368 38),Z6272,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),(R Z6996 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4890,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5636 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7129,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7470 u85 85) u104 104),(R u65 Z34 65)⟩,⟨Z1273,(R (R Z5013 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2122,Z5865,Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6742,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4103 u12 12) u76 76),(R Z7680 u118 118),(R u15 Z317 15)⟩,⟨Z1427,(R Z5150 u106 106),Z1427,Z1427⟩,⟨Z2274,(R (R Z6075 u70 70) u104 104),Z2274,Z2274⟩,⟨(R Z3118 u116 116),Z6874,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4778 u84 84),(R Z7816 u116 116),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R Z5312 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6414,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4913 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1927 38),(R Z5734 u106 106),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2636 113),(R Z6624 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R Z7154 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R Z7598 u104 104),(R u1 Z89 1)⟩,⟨Z1304,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1304,Z1304⟩,⟨Z2147,(R Z5956 u70 70),Z2147,Z2147⟩,⟨Z2988,(R (R Z6786 u85 85) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z376 u24 24),(R Z4211 u84 84),(R Z7746 u118 118),(R Z376 u24 24)⟩,⟨(R Z1499 u85 85),Z5182,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2329,(R (R Z6096 u70 70) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6896 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4827,(R (R Z7832 u104 104) u118 118),Z682⟩,⟨Z1815,Z5528,Z1815,Z1815⟩,⟨(R Z2502 u104 104),Z6476,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),(R Z7030 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z940 u17 17),(R (R (R Z4931 u12 12) u76 76) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z1943 38),Z5766,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2673,Z6655,Z2673,Z2673⟩,⟨Z3616,(R Z7171 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7623,Z141⟩,⟨Z1356,(R (R Z5053 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2212,(R Z6004 u104 104),Z2212,Z2212⟩,⟨(R u63 Z3024 63),Z6824,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4658 u106 106),Z7762,(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5240 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2352,Z6151,Z2352,Z2352⟩,⟨(R u94 Z3213 94),(R Z6967 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4864,(R (R Z7852 u116 116) u118 118),(R u15 Z728 15)⟩,⟨Z1832,Z5563,Z1832,Z1832⟩,⟨(R u113 Z2530 113),(R Z6558 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z7069 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u18 Z985 18),(R (R Z4966 u12 12) u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u38 Z2031 38),(R Z5818 u106 106),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z2826 63),(R Z6691 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7359 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R (R Z7395 u116 116) u118 118),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2055,(R Z5850 u106 106),Z2055,Z2055⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6726 u70 70),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4054 u12 12) u76 76) u84 84),Z7659,(R u1 Z201 1)⟩,⟨Z1401,Z5114,Z1401,Z1401⟩,⟨Z2248,(R Z6054 u70 70),Z2248,Z2248⟩,⟨Z3093,Z6857,Z3093,Z3093⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4749 u12 12) u76 76),(R Z7796 u118 118),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5292 u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2390,(R Z6288 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R Z7000 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4895,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1887,Z5660,Z1887,Z1887⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6595 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3493,Z7133,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3774,(R (R Z7487 u85 85) u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1285,(R (R Z5017 u12 12) u76 76),Z1285,Z1285⟩,⟨(R Z2134 u106 106),Z5872,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z6747,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4118 u12 12) u76 76),(R Z7686 u116 116),(R u79 Z331 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5156,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6080 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3122 u116 116),(R Z6878 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4802,(R (R Z7820 u104 104) u116 116),(R u79 Z645 79)⟩,⟨Z1786,Z5461,Z1786,Z1786⟩,⟨Z2454,(R Z6438 u116 116),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R (R Z7018 u70 70) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u18 Z878 18),(R (R Z4917 u12 12) u76 76),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u38 Z1931 38),Z5740,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2656,(R Z6635 u104 104),Z2656,Z2656⟩,⟨Z3560,Z7158,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R Z7605 u104 104),(R u1 Z102 1)⟩,⟨Z1318,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1318,Z1318⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨Z2992,Z6808,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z385 88),(R Z4250 u84 84),(R Z7750 u104 104),(R u88 Z385 88)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5190,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨Z3175,(R Z6900 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z695 u30 30),Z4849,Z7839,(R Z695 u30 30)⟩,⟨Z1820,Z5537,Z1820,Z1820⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R Z7035 u70 70) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4935 u12 12) u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5772 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R Z6662 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7328,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,(R (R Z7630 u116 116) u118 118),(R Z162 u12 12)⟩,⟨Z1370,(R Z5062 u84 84),Z1370,Z1370⟩,⟨Z2219,Z6011,Z2219,Z2219⟩,⟨(R u127 Z3049 127),Z6839,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4698,(R (R Z7766 u116 116) u118 118),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5254 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2356 38),(R Z6163 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3222 94),(R Z6972 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4876 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1836,(R Z5571 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2536 113),(R Z6563 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩,⟨⟨Z1037,(R (R Z4971 u12 12) u76 76),Z1037,Z1037⟩,⟨Z2035,Z5828,Z2035,Z2035⟩,⟨(R u127 Z2841 127),Z6700,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3682,(R Z7367 u116 116),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7424 u85 85),(R u65 Z21 65)⟩,⟨Z1236,(R (R Z5004 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2095,Z5854,Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R Z6730 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4074 u12 12) u76 76),(R Z7667 u104 104),(R u38 Z251 38)⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2256,(R Z6064 u70 70),Z2256,Z2256⟩,⟨Z3097,(R Z6864 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z531 15),Z4757,(R (R Z7800 u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5296 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2398 u102 102),(R Z6312 u85 85),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3257 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4901,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,Z5712,Z1912,Z1912⟩,⟨(R u49 Z2597 49),(R Z6604 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z7138 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7576 u118 118),(R u1 Z42 1)⟩,⟨(R u18 Z1290 18),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2139,Z5907,Z2139,Z2139⟩,⟨Z2975,(R Z6772 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u79 Z341 79),Z4138,Z7737,(R u79 Z341 79)⟩,⟨Z1465,Z5171,Z1465,Z1465⟩,⟨Z2295,(R Z6086 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6883 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4815,(R (R Z7824 u104 104) u116 116),(R u79 Z656 79)⟩,⟨Z1797,Z5487,Z1797,Z1797⟩,⟨Z2477,Z6454,Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R Z7022 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u38 Z1935 38),Z5747,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2665,(R (R Z6642 u104 104) u116 116),Z2665,Z2665⟩,⟨Z3578,Z7162,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7612 u104 104),(R u65 Z116 65)⟩,⟨(R u94 Z1326 94),(R (R Z5045 u12 12) u76 76),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2155,Z5991,Z2155,Z2155⟩,⟨Z3006,Z6812,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),Z4458,Z7754,(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5222 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2343,Z6132,Z2343,Z2343⟩,⟨Z3194,(R (R Z6925 u70 70) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z704,Z4854,(R Z7843 u116 116),Z704⟩,⟨Z1824,Z5543,Z1824,Z1824⟩,⟨(R u49 Z2516 49),(R Z6543 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z7058,Z3325,Z3325⟩⟩,⟨⟨Z969,(R (R Z4956 u12 12) u76 76),Z969,Z969⟩,⟨Z2016,Z5780,Z2016,Z2016⟩,⟨(R u38 Z2756 38),(R Z6668 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3639,(R Z7336 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3880,Z7644,(R Z166 u12 12)⟩,⟨Z1381,(R Z5069 u84 84),Z1381,Z1381⟩,⟨Z2230,(R Z6022 u118 118),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6843,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,(R (R Z4736 u12 12) u76 76),(R Z7776 u104 104),Z478⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5264 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2360,Z6244,Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z6978 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4880,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1846,Z5585,Z1846,Z1846⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨Z3417,(R Z7104 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z1141,(R (R Z4976 u12 12) u76 76),Z1141,Z1141⟩,⟨Z2039,Z5834,Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R Z6706 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,Z7376,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R (R Z7454 u85 85) u104 104),(R u65 Z26 65)⟩,⟨Z1262,(R (R Z5008 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2107,Z5859,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6736,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4090 u12 12) u76 76),(R (R Z7671 u104 104) u118 118),(R u15 Z305 15)⟩,⟨(R Z1417 u12 12),Z5144,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R Z2265 u12 12),(R Z6070 u70 70),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3109,(R Z6868 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z556 79),(R Z4773 u84 84),Z7808,(R u79 Z556 79)⟩,⟨Z1754,(R Z5307 u84 84),Z1754,Z1754⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6404,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7010 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4907 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5729,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6619 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7145 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R Z7594 u116 116),(R u65 Z63 65)⟩,⟨(R u18 Z1297 18),(R (R Z5033 u12 12) u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2143,(R Z5943 u116 116),Z2143,Z2143⟩,⟨Z2981,(R Z6777 u118 118),Z2981,Z2981⟩⟩,⟨⟨Z349,Z4182,(R Z7741 u104 104),Z349⟩,⟨(R u94 Z1479 94),(R Z5175 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2319,(R (R Z6091 u70 70) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6892 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4821,(R (R Z7828 u104 104) u118 118),(R u79 Z660 79)⟩,⟨Z1809,Z5506,Z1809,Z1809⟩,⟨Z2493,(R Z6467 u104 104),Z2493,Z2493⟩,⟨(R u127 Z3295 127),(R Z7026 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z934,(R (R (R Z4926 u12 12) u76 76) u84 84),Z934,Z934⟩,⟨(R u38 Z1939 38),Z5752,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2669,(R (R Z6648 u104 104) u118 118),Z2669,Z2669⟩,⟨Z3591,Z7166,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7616 u104 104) u118 118),(R u65 Z127 65)⟩,⟨(R Z1338 u82 82),(R (R Z5049 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2162,Z5996,Z2162,Z2162⟩,⟨(R Z3016 u106 106),Z6817,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4570,Z7758,(R u65 Z434 65)⟩,⟨(R u94 Z1549 94),(R (R Z5228 u84 84) u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2348,(R Z6143 u104 104),Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z6931 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),Z4858,(R Z7848 u118 118),(R u94 Z713 94)⟩,⟨Z1828,Z5548,Z1828,Z1828⟩,⟨(R u113 Z2525 113),Z6548,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z7064,Z3351,Z3351⟩⟩,⟨⟨Z978,(R (R Z4962 u12 12) u76 76),Z978,Z978⟩,⟨(R Z2025 u104 104),Z5785,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2808 63),(R Z6679 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R Z7355 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3886,Z7648,(R (R Z188 u76 76) u84 84)⟩,⟨Z1390,Z5088,Z1390,Z1390⟩,⟨Z2238,(R Z6030 u70 70),Z2238,Z2238⟩,⟨Z3071,Z6847,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4740 u12 12) u76 76),(R (R Z7780 u104 104) u118 118),(R Z483 u12 12)⟩,⟨(R u94 Z1645 94),(R Z5273 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2364,Z6260,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z6992 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4885 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5610 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6576 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3455,Z7112,Z3455,Z3455⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z4981 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u38 Z2043 38),(R Z5839 u106 106),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2860,(R Z6715 u70 70),Z2860,Z2860⟩,⟨Z3710,(R (R Z7380 u104 104) u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z7389 u116 116),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4989 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2048,(R Z5847 u106 106),Z2048,Z2048⟩,⟨(R Z2883 u24 24),(R Z6723 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4024 u106 106),Z7655,(R (R Z193 u76 76) u84 84)⟩,⟨Z1396,Z5105,Z1396,Z1396⟩,⟨Z2244,(R (R Z6042 u70 70) u85 85),Z2244,Z2244⟩,⟨Z3087,(R Z6854 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4746 u12 12) u76 76),(R Z7792 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2377,Z6276,Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R Z6997 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4891,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z5637 u106 106),Z1871,Z1871⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6590 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3488,(R Z7130 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R (R (R Z7471 u85 85) u104 104) u116 116),Z35⟩,⟨Z1274,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1274,Z1274⟩,⟨(R Z2130 u106 106),Z5866,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z6743,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4106 u12 12) u76 76),(R Z7682 u116 116),(R u15 Z318 15)⟩,⟨Z1433,Z5153,Z1433,Z1433⟩,⟨Z2276,(R (R Z6076 u70 70) u104 104),Z2276,Z2276⟩,⟨(R Z3119 u116 116),(R Z6875 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4780 u84 84),(R Z7817 u118 118),(R u15 Z622 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5424 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6416,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7015 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4914 u12 12) u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1928 38),(R Z5735 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2645 u116 116),Z6628,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3553,(R (R Z7155 u104 104) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,Z7601,(R u1 Z90 1)⟩,⟨(R u18 Z1308 18),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2148,Z5960,Z2148,Z2148⟩,⟨Z2989,(R Z6788 u85 85),Z2989,Z2989⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4226 u84 84) u106 106),Z7747,(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5183,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2330,(R Z6098 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z6897 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4838,(R Z7835 u118 118),Z689⟩,⟨Z1817,Z5532,Z1817,Z1817⟩,⟨Z2503,(R Z6488 u118 118),Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R (R Z7031 u70 70) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z941 u17 17),(R (R (R Z4932 u12 12) u76 76) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z1944 38),(R Z5768 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2700,Z6656,Z2700,Z2700⟩,⟨Z3617,(R Z7172 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z147,Z3873,(R Z7625 u118 118),Z147⟩,⟨Z1364,(R (R Z5054 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2214,Z6006,Z2214,Z2214⟩,⟨(R u63 Z3025 63),Z6825,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4678,(R Z7763 u116 116),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2353 38),Z6155,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3215,(R (R Z6968 u70 70) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),Z4865,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1833,(R Z5567 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2531 113),(R Z6559 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R (R Z7075 u85 85) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u18 Z986 18),(R (R Z4967 u12 12) u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u38 Z2032 38),(R Z5819 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2834 127),(R Z6694 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3672,(R Z7360 u118 118),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3733,(R Z7396 u116 116),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4998 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2083,(R Z5851 u106 106),Z2083,Z2083⟩,⟨Z2912,(R Z6727 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4062 u12 12) u76 76),(R Z7660 u104 104),(R u65 Z233 65)⟩,⟨Z1403,Z5116,Z1403,Z1403⟩,⟨Z2250,(R Z6056 u70 70),Z2250,Z2250⟩,⟨Z3094,(R Z6860 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4750 u12 12) u76 76),(R Z7797 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5293 u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6292,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4898,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1891,Z5661,Z1891,Z1891⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩,⟨Z3495,(R Z7134 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R (R Z7488 u85 85) u118 118),(R u1 Z39 1)⟩,⟨Z1286,(R (R Z5018 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2135,(R Z5879 u70 70),Z2135,Z2135⟩,⟨Z2966,(R Z6764 u85 85),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z334 79),(R Z4122 u84 84),(R Z7687 u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5165 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6082 u70 70),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3123 u116 116),(R Z6879 u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4805,(R (R Z7821 u104 104) u118 118),(R u79 Z646 79)⟩,⟨Z1788,Z5462,Z1788,Z1788⟩,⟨Z2465,(R Z6443 u118 118),Z2465,Z2465⟩,⟨(R u63 Z3271 63),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z4918 u12 12) u76 76),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u38 Z1932 38),Z5741,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2657,(R Z6636 u104 104),Z2657,Z2657⟩,⟨Z3561,Z7159,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7607,(R u1 Z104 1)⟩,⟨(R u94 Z1320 94),(R (R Z5042 u12 12) u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2152,Z5980,Z2152,Z2152⟩,⟨Z2995,Z6809,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z396 88),(R Z4251 u84 84),(R (R Z7751 u104 104) u116 116),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5212 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2340,(R Z6112 u85 85),Z2340,Z2340⟩,⟨Z3177,(R Z6919 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R Z696 u30 30),Z4851,(R (R Z7840 u116 116) u118 118),(R Z696 u30 30)⟩,⟨Z1821,Z5538,Z1821,Z1821⟩,⟨(R u49 Z2511 49),Z6539,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R Z7036 u70 70) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z4936 u12 12) u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1978,(R Z5773 u106 106),Z1978,Z1978⟩,⟨(R u113 Z2738 113),(R Z6663 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R Z7330 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R Z7631 u116 116),(R Z163 u12 12)⟩,⟨Z1371,(R Z5063 u84 84),Z1371,Z1371⟩,⟨Z2223,Z6014,Z2223,Z2223⟩,⟨(R u127 Z3050 127),Z6840,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4710,(R Z7767 u116 116),Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5258 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2357 38),(R Z6164 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3224 u118 118),(R Z6974 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4877,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1837,Z5577,Z1837,Z1837⟩,⟨(R u113 Z2537 113),(R Z6564 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z7098,Z3397,Z3397⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z4972 u12 12) u76 76) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2036,Z5829,Z2036,Z2036⟩,⟨(R u127 Z2846 127),(R (R Z6702 u116 116) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,Z7369,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R (R Z7431 u85 85) u116 116),(R u65 Z22 65)⟩,⟨(R Z1256 u17 17),(R (R (R Z5005 u12 12) u76 76) u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2099,Z5855,Z2099,Z2099⟩,⟨(R u49 Z2932 49),Z6732,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4078 u12 12) u76 76),(R Z7668 u104 104),(R u38 Z262 38)⟩,⟨Z1412,Z5140,Z1412,Z1412⟩,⟨Z2259,(R Z6066 u70 70),Z2259,Z2259⟩,⟨Z3100,(R Z6865 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z550 79),(R Z4761 u106 106),(R (R Z7801 u104 104) u118 118),(R u79 Z550 79)⟩,⟨Z1712,(R (R Z5297 u84 84) u106 106),Z1712,Z1712⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6316 u85 85),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3258 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4902,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z5713,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7140,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3800,Z7588,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1291,(R (R Z5030 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2140,Z5915,Z2140,Z2140⟩,⟨Z2977,Z6774,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),(R Z4162 u106 106),(R Z7738 u116 116),(R u79 Z343 79)⟩,⟨(R Z1470 u30 30),(R Z5172 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2300,(R Z6087 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6885 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4816,(R (R Z7825 u104 104) u118 118),(R u79 Z657 79)⟩,⟨Z1798,(R Z5490 u106 106),Z1798,Z1798⟩,⟨Z2478,Z6456,Z2478,Z2478⟩,⟨(R u127 Z3291 127),(R Z7023 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z4923 u12 12) u76 76) u84 84),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u38 Z1936 38),Z5748,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2666,(R (R Z6643 u104 104) u116 116),Z2666,Z2666⟩,⟨Z3582,Z7163,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R Z7613 u104 104),(R u65 Z117 65)⟩,⟨(R u94 Z1327 94),(R (R Z5046 u12 12) u76 76),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R Z3012 u106 106),Z6814,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4466,Z7755,(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5223 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2344,Z6136,Z2344,Z2344⟩,⟨Z3198,(R Z6927 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u94 Z707 94),Z4855,(R Z7844 u118 118),(R u94 Z707 94)⟩,⟨Z1825,(R Z5544 u106 106),Z1825,Z1825⟩,⟨(R u49 Z2518 49),(R Z6544 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7061 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u18 Z972 18),(R (R Z4958 u12 12) u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2019,Z5781,Z2019,Z2019⟩,⟨(R u38 Z2767 38),Z6672,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3641,(R Z7340 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3881,(R Z7645 u104 104),(R Z167 u12 12)⟩,⟨Z1382,(R Z5070 u84 84),Z1382,Z1382⟩,⟨Z2231,(R Z6023 u118 118),Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6844,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4737 u12 12) u76 76),(R Z7777 u104 104),(R Z480 u12 12)⟩,⟨(R Z1629 u30 30),(R Z5267 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2361,Z6248,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R Z5591 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7105 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z1142,(R (R Z4977 u12 12) u76 76),Z1142,Z1142⟩,⟨Z2040,Z5835,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6711 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R Z7377 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7460 u85 85),(R u65 Z28 65)⟩,⟨Z1264,(R (R Z5009 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2108,Z5861,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6738,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4094 u12 12) u76 76) u106 106),(R Z7672 u104 104),(R u15 Z308 15)⟩,⟨(R Z1418 u12 12),Z5145,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2266 u12 12),(R Z6071 u70 70),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3110,(R Z6871 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),(R Z4774 u84 84),(R Z7810 u118 118),(R u79 Z557 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5308 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7011 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4908 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z5730,Z1923,Z1923⟩,⟨(R u113 Z2633 113),(R Z6620 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7150 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7595 u118 118),(R u65 Z65 65)⟩,⟨Z1298,(R (R Z5034 u12 12) u76 76),Z1298,Z1298⟩,⟨Z2144,(R Z5947 u118 118),Z2144,Z2144⟩,⟨Z2984,Z6778,Z2984,Z2984⟩⟩,⟨⟨Z353,(R Z4198 u84 84),Z7743,Z353⟩,⟨(R u94 Z1480 94),(R Z5177 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2326,(R (R Z6092 u70 70) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6893 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4822,(R Z7829 u104 104),Z669⟩,⟨Z1812,(R Z5514 u106 106),Z1812,Z1812⟩,⟨Z2496,(R Z6468 u104 104),Z2496,Z2496⟩,⟨(R u127 Z3296 127),(R Z7027 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z936,(R (R (R Z4927 u12 12) u76 76) u84 84),Z936,Z936⟩,⟨(R u38 Z1940 38),(R Z5761 u106 106),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2670,(R Z6650 u104 104),Z2670,Z2670⟩,⟨Z3613,(R Z7168 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R Z7617 u104 104),(R u65 Z128 65)⟩,⟨Z1341,(R (R Z5050 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨(R Z3017 u106 106),Z6819,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4574,Z7759,(R u65 Z437 65)⟩,⟨Z1553,(R Z5231 u84 84),Z1553,Z1553⟩,⟨Z2349,(R Z6144 u104 104),Z2349,Z2349⟩,⟨(R Z3202 u30 30),(R (R (R Z6939 u70 70) u85 85) u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u94 Z716 94),Z4860,(R (R Z7849 u116 116) u118 118),(R u94 Z716 94)⟩,⟨Z1829,Z5550,Z1829,Z1829⟩,⟨(R u113 Z2526 113),Z6551,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7065 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z979,(R (R Z4963 u12 12) u76 76),Z979,Z979⟩,⟨(R Z2027 u104 104),Z5786,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6683 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,Z7356,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3974 u12 12) u76 76),(R Z7649 u116 116),(R Z189 u76 76)⟩,⟨Z1392,Z5090,Z1392,Z1392⟩,⟨Z2240,(R Z6031 u70 70),Z2240,Z2240⟩,⟨Z3073,(R Z6849 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z484,(R (R Z4741 u12 12) u76 76),(R Z7781 u104 104),Z484⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5274 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u38 Z2365 38),Z6264,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),(R Z6993 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4886 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5613,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7115 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u88 Z1165 88),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u38 Z2044 38),(R Z5840 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2870,(R Z6718 u70 70),Z2870,Z2870⟩,⟨Z3713,(R (R Z7381 u104 104) u118 118),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32715 ok32715)
