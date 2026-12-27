import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s24040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (node (lf 7181131819) (lf 1004403883919212594) (lf 7181131819) (lf 7181131819)) (node (lf 12691792317210438467608) (lf 7969840217733447778360) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8255332411)) (node (node (lf 5033385995) (lf 123157785346106) (lf 5033385995) (lf 5033385995)) (node (lf 67624059232307) (lf 1044942878508122180) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 8707854103567829532742) (lf 1827035) (lf 1827035)) (lf 3252619)) (node (node (lf 5838659603) (lf 909801897895477256) (lf 5838659603) (lf 5838659603)) (node (lf 57730333745223) (lf 1099000919121363032) (lf 57730333745223) (lf 57730333745223)) (lf 8121032777) (lf 3408193)) (node (node (lf 10478164998020038606868) (lf 882786897200971796) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1695823) (lf 7231970430594467725324) (lf 1695823) (lf 1695823)) (lf 13724936103172250681444) (lf 3309929))) (node (node (node (lf 1409359877) (lf 9150404801462079504412) (lf 1409359877) (lf 1409359877)) (node (lf 2474022) (lf 1062954527366152242) (lf 2474022) (lf 2474022)) (node (lf 1117015867454455960) (lf 8707773031077955321912) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 68727329366109)) (node (node (lf 10537246859) (lf 9150566955237920948296) (lf 10537246859) (lf 10537246859)) (node (lf 8389107771) (lf 990900782491205702) (lf 8389107771) (lf 8389107771)) (lf 942183) (lf 3293453)) (node (node (lf 48932092846101) (lf 1099000913752653832) (lf 48932092846101) (lf 48932092846101)) (node (lf 128106595147913) (lf 1099008059235991647) (lf 128106595147913) (lf 128106595147913)) (lf 16846266603) (lf 3293511)) (node (node (lf 8117414155484147122316) (lf 1044916484390510612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728595) (lf 7231952420594004721684) (lf 1728595) (lf 1728595)) (lf 8121147447) (lf 3195253))) (node (node (node (lf 1543577607) (lf 1490998) (lf 1543577607) (lf 1543577607)) (node (lf 31339772796951) (lf 1044957721445335096) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 8117450201319434911804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345131228)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (node (lf 178127595176005) (lf 990902981514461258) (lf 178127595176005) (lf 178127595176005)) (lf 7315693637) (lf 3408159)) (node (node (lf 119309428072601) (lf 909832137485139980) (lf 119309428072601) (lf 119309428072601)) (node (lf 1486237360290619402) (lf 7969840191345168711688) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16980484325) (lf 3277139)) (node (node (lf 1826967) (lf 891817740720455718) (lf 1826967) (lf 1826967)) (node (lf 133055538421906) (lf 8707854076080038838292) (lf 133055538421906) (lf 133055538421906)) (lf 66528440295481) (lf 3383707))) (node (node (node (lf 1122313) (lf 1687630) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 1044957721713770556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 8707854098070271393852) (lf 139103322218715) (lf 139103322218715)) (lf 2056415)) (node (node (lf 10182728842672787832836) (lf 666607518017028104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027736550504854511622) (lf 1044950569250971730) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7986798631) (lf 3309867)) (node (node (lf 10537361547) (lf 1062926485121916940) (lf 10537361547) (lf 10537361547)) (node (lf 15906463941) (lf 8707908112678497615880) (lf 15906463941) (lf 15906463941)) (lf 7986896979) (lf 3342685)) (node (node (lf 1324114369164140550) (lf 1062972118746890278) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8191327264458147414166) (lf 7453376411968333201450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641238713) (lf 123155503644696)))) (node (node (node (node (lf 155655) (lf 8265123213309972791320) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 1004410480989077554) (lf 15771984011) (lf 15771984011)) (node (lf 136903762043081) (lf 9002857885863061717048) (lf 136903762043081) (lf 136903762043081)) (lf 16980599003)) (node (node (lf 11476770955) (lf 8043708267617806041160) (lf 11476770955) (lf 11476770955)) (node (lf 67623924949035) (lf 1062957271447494724) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585320401457348696) (lf 8560280160873489334360) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 12282175639) (lf 972852292678778888) (lf 12282175639) (lf 12282175639)) (node (lf 48933166948361) (lf 1062970471157170268) (lf 48933166948361) (lf 48933166948361)) (lf 16712016101) (lf 3522881)) (node (node (lf 121506572230805) (lf 909832138022010900) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893198023) (lf 8560136003903971360780) (lf 13893198023) (lf 13893198023)) (lf 1675407239156768868) (lf 3244397))) (node (node (node (lf 106501) (lf 8265042150715703230492) (lf 106501) (lf 106501)) (node (lf 63225878437907) (lf 1004410481391730744) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278171) (lf 8560262128882793775160) (lf 51133398278171) (lf 51133398278171)) (lf 14020088513050675347516)) (node (node (lf 1155205) (lf 123159127523406) (lf 1155205) (lf 1155205)) (node (lf 16980091067) (lf 1044943972181205062) (lf 16980091067) (lf 16980091067)) (lf 1925349) (lf 3490065)) (node (node (lf 10330573028832560988168) (lf 860278797688422412) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128107668906181) (lf 7231754255613330292744) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787) (lf 3195211)) (node (node (lf 157236471218198) (lf 1062972117538930708) (lf 157236471218198) (lf 157236471218198)) (node (lf 63228026183699) (lf 8560117993903508357140) (lf 63228026183699) (lf 63228026183699)) (lf 16712130791) (lf 3252619))) (node (node (node (lf 4764917767) (lf 109963645616186) (lf 4764917767) (lf 4764917767)) (node (lf 30239992635415) (lf 1098983324787834936) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 7969885255928744820796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9335178535360133824700)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (node (lf 178127595151364) (lf 1044946171204460618) (lf 178127595151364) (lf 178127595151364)) (lf 827461) (lf 3522847)) (node (node (lf 7969822190145161576596) (lf 945832893937762316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14698537163) (lf 7305793433487435923464) (lf 14698537163) (lf 14698537163)) (lf 16040943823) (lf 3539287)) (node (node (lf 10805813401) (lf 945860936248999974) (lf 10805813401) (lf 10805813401)) (node (lf 65426915254355) (lf 7969822193439333613606) (lf 65426915254355) (lf 65426915254355)) (lf 66527500640313) (lf 3539327))) (node (node (node (lf 9740205143286557491204) (lf 1785946) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3825655833) (lf 1004411581708681284) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 9003074060844199149628) (lf 139103053766813) (lf 139103053766813)) (lf 2023615)) (node (node (lf 1243008891927830532) (lf 860280996443275272) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 118210990497927) (lf 1062972121699680338) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863) (lf 3522863)) (node (node (lf 14698111123) (lf 747678908379611156) (lf 14698111123) (lf 14698111123)) (node (lf 15906463885) (lf 9002677717688710758412) (lf 15906463885) (lf 15906463885)) (lf 7718199347) (lf 3473761)) (node (node (lf 1515687) (lf 860290894329774122) (lf 1515687) (lf 1515687)) (node (lf 1777753) (lf 7969822200036403380274) (lf 1777753) (lf 1777753)) (lf 9445854497302812360920) (lf 7600959361861928157208)))) (node (node (node (node (lf 1138821) (lf 100066027552796) (lf 1138821) (lf 1138821)) (node (lf 1941675) (lf 909832140035276850) (lf 1941675) (lf 1941675)) (node (lf 123709622395033) (lf 8117450199120411656248) (lf 123709622395033) (lf 123709622395033)) (lf 16846250203)) (node (node (lf 11476885643) (lf 119860189937736) (lf 11476885643) (lf 11476885643)) (node (lf 103916399648923) (lf 1099000917779185732) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821465) (lf 9003056064037875679324) (lf 17248821465) (lf 17248821465)) (lf 3211529)) (node (node (lf 12282159239) (lf 1004423672310235144) (lf 12282159239) (lf 12282159239)) (node (lf 13490512069) (lf 1098999263142862940) (lf 13490512069) (lf 13490512069)) (lf 8255283307) (lf 3227973)) (node (node (lf 121506840682637) (lf 1004418175557320724) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893165199) (lf 8560172032700990390284) (lf 13893165199) (lf 13893165199)) (lf 1135043461982863588) (lf 3285391))) (node (node (node (lf 565253) (lf 117658213859356) (lf 565253) (lf 565253)) (node (lf 133602945163411) (lf 1004413779926663224) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033349713947) (lf 8707854095871248138296) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245789)) (node (node (lf 113259295359110) (lf 8265123242996786741326) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564859) (lf 1062972120894373958) (lf 1564859) (lf 1564859)) (lf 1990891) (lf 3293461)) (node (node (lf 119307280507017) (lf 1004403881369075724) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564270217) (lf 7231952413996934955016) (lf 14564270217) (lf 14564270217)) (lf 9224444023324234301610) (lf 3342667)) (node (node (lf 1564833) (lf 860285396503117862) (lf 1564833) (lf 1564833)) (node (lf 1522279352254488594) (lf 8117414150532183326740) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 16577880247) (lf 3539321))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957927) (lf 1004410481660166204) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 8560199080687033729084) (lf 68725718605853) (lf 68725718605853)) (lf 210014909153374)) (node (node (lf 14161191059) (lf 9150593986731289870426) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 1062972121162809418) (lf 1630279) (lf 1630279)) (lf 16443613413) (lf 3260709)) (node (node (lf 1269787) (lf 1004421473555382284) (lf 1269787) (lf 1269787)) (node (lf 14698504331) (lf 8560181037701221892104) (lf 14698504331) (lf 14698504331)) (lf 3014764) (lf 3293529)) (node (node (lf 2392068) (lf 972868785353195558) (lf 2392068) (lf 2392068)) (node (lf 103367511432038939215151174) (lf 8117414160427787976742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775554793) (lf 8264843990133075312664))) (node (node (node (lf 13490004101) (lf 138552827412566) (lf 13490004101) (lf 13490004101)) (node (lf 1405189058262908952) (lf 945863686705791044) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16980353181) (lf 7969939303522319876164) (lf 16980353181) (lf 16980353181)) (lf 17249050873)) (node (node (lf 702645114753925252) (lf 860290892048072712) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 963883583378350214) (lf 1004423677678944344) (lf 963883583378350214) (lf 963883583378350214)) (lf 16577781959) (lf 3522871)) (node (node (lf 8043618171440365453450) (lf 860285395295158292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1941725) (lf 6936804511016068513804) (lf 1941725) (lf 1941725)) (lf 16443662515) (lf 3162467)) (node (node (lf 15637880999) (lf 891806191083634730) (lf 15637880999) (lf 15637880999)) (node (lf 66526426882121) (lf 9002857882564526833714) (lf 66526426882121) (lf 66526426882121)) (lf 9445854497302006923448) (lf 8265042148516679974936)))) (node (node (node (node (lf 1204363) (lf 1277980) (lf 1204363) (lf 1204363)) (node (lf 1941693) (lf 1004423675128807474) (lf 1941693) (lf 1941693)) (node (lf 1008925627905540248) (lf 8560181064089500958776) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 68727732084845)) (node (node (lf 1155085) (lf 8043744296414825070664) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029082) (lf 945864779774967878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 843877) (lf 3326217)) (node (node (lf 1253401) (lf 1062954524547579912) (lf 1253401) (lf 1253401)) (node (lf 15638012103) (lf 1062977070374420584) (lf 15638012103) (lf 15638012103)) (lf 8255266859) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 990896931314827284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1843407) (lf 8707854071681992327180) (lf 1843407) (lf 1843407)) (lf 138555110105316) (lf 3482023))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (node (lf 133053390676114) (lf 1004421476508172344) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439131) (lf 7305793462074738245692) (lf 121510733439131) (lf 121510733439131)) (lf 141304224522429)) (node (node (lf 18253709320) (lf 123159664394326) (lf 18253709320) (lf 18253709320)) (node (lf 21475328056) (lf 1004418179181199434) (lf 21475328056) (lf 21475328056)) (lf 7852597349) (lf 3490073)) (node (node (lf 119307817394325) (lf 1004410478438940684) (lf 119307817394325) (lf 119307817394325)) (node (lf 1663051) (lf 8707691939896383438856) (lf 1663051) (lf 1663051)) (lf 1639378441399517284) (lf 3539279)) (node (node (lf 1564827) (lf 860290894061338662) (lf 1564827) (lf 1564827)) (node (lf 133605361344659) (lf 7969885233938512265236) (lf 133605361344659) (lf 133605361344659)) (lf 9150697582724241866934) (lf 3416479))) (node (node (node (lf 11208417415) (lf 117661166649416) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 1004418178241675324) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 8560235109484052758588) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105567)) (node (node (lf 14161240211) (lf 860264503768612872) (lf 14161240211) (lf 14161240211)) (node (lf 12027736550504854519879) (lf 972892981051457618) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1892455) (lf 3227943)) (node (node (lf 6107127827) (lf 1044940126306500620) (lf 6107127827) (lf 6107127827)) (node (lf 1810635) (lf 8560262102494514708488) (lf 1810635) (lf 1810635)) (lf 7986913395) (lf 3178845)) (node (node (lf 19596607492) (lf 1044940128051331110) (lf 19596607492) (lf 19596607492)) (node (lf 119311441649815) (lf 9002812842170206535722) (lf 119311441649815) (lf 119311441649815)) (lf 141303956283625) (lf 109961363914776))) (node (node (node (lf 1812045835) (lf 119858981978166) (lf 1812045835) (lf 1812045835)) (node (lf 16711622809) (lf 1004421477313478724) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 8117540278809540624454) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 85772108734596) (lf 891817738707189768) (lf 85772108734596) (lf 85772108734596)) (node (lf 1646665) (lf 1062968272133914712) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 3359035)) (node (node (lf 33537050976269) (lf 1004403881905946644) (lf 33537050976269) (lf 33537050976269)) (node (lf 14832672909) (lf 8117396131735627300876) (lf 14832672909) (lf 14832672909)) (lf 16846315699) (lf 3342691)) (node (node (lf 1908873) (lf 1004423674591936554) (lf 1908873) (lf 1908873)) (node (lf 53332287234073) (lf 9003001997752602951730) (lf 53332287234073) (lf 53332287234073)) (lf 8389615723) (lf 9298086838244058185752))))) (node (node (node (node (node (lf 90117) (lf 138548666662936) (lf 90117) (lf 90117)) (node (lf 1342130966965346314) (lf 860290894866645042) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12691900407449987498008) (lf 8117414170323392626744) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 8255135803)) (node (node (lf 5033517067) (lf 9298167921729048674362) (lf 5033517067) (lf 5033517067)) (node (lf 33539064422427) (lf 1044942872669577284) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 8707908146763358076998) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 5838921751) (lf 1004413776705437704) (lf 5838921751) (lf 5838921751)) (node (lf 48933166964745) (lf 1044956072647655516) (lf 48933166964745) (lf 48933166964745)) (lf 13282196222757368004680) (lf 3440961)) (node (node (lf 10478164998020038606860) (lf 1004410478975811604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1504253957890457670) (lf 7453331359479384997900) (lf 1504253957890457670) (lf 1504253957890457670)) (lf 1675407239156768882) (lf 3342697))) (node (node (node (lf 73733) (lf 8264979100320919928860) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 1062972119552196658) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9002920936257845018680) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 10537246859) (lf 9150593976835685220424) (lf 10537246859) (lf 10537246859)) (node (lf 68723570860061) (lf 990900776048754758) (lf 68723570860061) (lf 68723570860061)) (lf 942187) (lf 3326221)) (node (node (lf 48932092846089) (lf 860268902083624972) (lf 48932092846089) (lf 48932092846089)) (node (lf 14564270277) (lf 1099008066416705644) (lf 14564270277) (lf 14564270277)) (lf 15906726091) (lf 3342663)) (node (node (lf 8117414157133615890572) (lf 1044957719029415956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 63228026216531) (lf 7453313349478921994260) (lf 63228026216531) (lf 63228026216531)) (lf 7986896983) (lf 3277173))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (node (lf 31339772698647) (lf 1062954527768805432) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 8560172059089269456956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345131196)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (node (lf 178125716103172) (lf 990902975072010314) (lf 178125716103172) (lf 178125716103172)) (lf 893029) (lf 3440927)) (node (node (lf 119309428007049) (lf 909804096918732812) (lf 119309428007049) (lf 119309428007049)) (node (lf 1486246156383641610) (lf 8117414143935113560072) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16980484325) (lf 3342675)) (node (node (lf 1564815) (lf 1004411579695415334) (lf 1564815) (lf 1564815)) (node (lf 1089990970954113170) (lf 9003001981259928535060) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 66528306077785) (lf 3441023))) (node (node (node (lf 1677795335) (lf 117661569302606) (lf 1677795335) (lf 1677795335)) (node (lf 9076653869361651826838) (lf 1062954528037240892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 9003002003250161090620) (lf 123709890977949) (lf 123709890977949)) (lf 2056383)) (node (node (lf 10182728842672787832836) (lf 1004384089891045384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 118211393167559) (lf 1044957723190165586) (lf 118211393167559) (lf 118211393167559)) (lf 6912794663) (lf 3359023)) (node (node (lf 12550643867) (lf 1098983321835044876) (lf 12550643867) (lf 12550643867)) (node (lf 13624713357) (lf 6789068428839538032652) (lf 13624713357) (lf 13624713357)) (lf 7986896947) (lf 3318163)) (node (node (lf 12282290311) (lf 1098983323579875366) (lf 12282290311) (lf 12282290311)) (node (lf 9076798002144061571222) (lf 7748542331546732412970) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641107641) (lf 136349643374616)))) (node (node (node (node (lf 155659) (lf 9298140881439586730008) (lf 155659) (lf 155659)) (node (lf 128655344099466) (lf 891817741525762098) (lf 128655344099466) (lf 128655344099466)) (node (lf 119311441666201) (lf 7305793459875714990136) (lf 119311441666201) (lf 119311441666201)) (lf 16980598971)) (node (node (lf 13624254603) (lf 8265069196502723313736) (lf 13624254603) (lf 13624254603)) (node (lf 11585104750433446281242) (lf 1062972120760156228) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 193520556818524) (lf 9003002018643323879512) (lf 193520556818524) (lf 193520556818524)) (lf 3326211)) (node (node (lf 14429659287) (lf 1004421473286946824) (lf 14429659287) (lf 14429659287)) (node (lf 57729259970569) (lf 1062970465587028060) (lf 57729259970569) (lf 57729259970569)) (lf 16712016073) (lf 3547567)) (node (node (lf 121506572230797) (lf 909808494965243924) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040714443) (lf 8707709956493916209164) (lf 16040714443) (lf 16040714443)) (lf 139104933028083) (lf 3260781))) (node (node (node (lf 4630618117) (lf 113260167282716) (lf 4630618117) (lf 4630618117)) (node (lf 1378164161762451474) (lf 891813887665029176) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 67626206978123) (lf 8707836081472738623544) (lf 67626206978123) (lf 67626206978123)) (lf 14020088513050675216444)) (node (node (lf 1286285) (lf 136353267253326) (lf 1286285) (lf 1286285)) (node (lf 139100906021021) (lf 1044957722384859206) (lf 139100906021021) (lf 139100906021021)) (lf 1990885) (lf 3522833)) (node (node (lf 84122774184073) (lf 1004393985764278284) (lf 84122774184073) (lf 84122774184073)) (node (lf 119310502109321) (lf 8707493781512778776584) (lf 119310502109321) (lf 119310502109321)) (lf 16846250187) (lf 3244363)) (node (node (lf 1319067) (lf 1098983322371915796) (lf 1319067) (lf 1319067)) (node (lf 1522279352254513235) (lf 8707691946493453205524) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 16712130775) (lf 3424633))) (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258023) (lf 1099000916973879352) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 8117459208518689669180) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884)) (node (node (lf 10134659219) (lf 8265123247394833252438) (lf 10134659219) (lf 10134659219)) (node (lf 15369576645) (lf 1044957722653294666) (lf 15369576645) (lf 15369576645)) (lf 15906709733) (lf 3178789)) (node (node (lf 7969822186296669536392) (lf 1004418175020449804) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15772278987) (lf 7969876220142187741192) (lf 15772278987) (lf 15772278987)) (lf 16040911055) (lf 3178841)) (node (node (lf 15100813469) (lf 945847187588923430) (lf 15100813469) (lf 15100813469)) (node (lf 48934106587159) (lf 8117396146029278461990) (lf 48934106587159) (lf 48934106587159)) (lf 13872496543863466164312) (lf 85772107743256))) (node (node (node (lf 10268778631) (lf 1835104) (lf 10268778631) (lf 10268778631)) (node (lf 8120639543) (lf 909834889686761540) (lf 8120639543) (lf 8120639543)) (node (lf 16980386013) (lf 7969885260326791331908) (lf 16980386013) (lf 16980386013)) (lf 1958111)) (node (node (lf 86321931657363) (lf 860285394489851912) (lf 86321931657363) (lf 86321931657363)) (node (lf 127008023109831) (lf 1099000918718709842) (lf 127008023109831) (lf 127008023109831)) (lf 15638257831) (lf 3162419)) (node (node (lf 12550627467) (lf 1004393986301149204) (lf 12550627467) (lf 12550627467)) (node (lf 1810629) (lf 7453250294686092181516) (lf 1810629) (lf 1810629)) (lf 16577896691) (lf 3490145)) (node (node (lf 1368201) (lf 882810541734133802) (lf 1368201) (lf 1368201)) (node (lf 53332287348809) (lf 7231970451485188653106) (lf 53332287348809) (lf 53332287348809)) (lf 9445854497302812360888) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (node (lf 12684976269) (lf 1004413779524010034) (lf 12684976269) (lf 12684976269)) (node (lf 136904298930329) (lf 8560172056890246201400) (lf 136904298930329) (lf 136904298930329)) (lf 16846250171)) (node (node (lf 13624369291) (lf 123158724870216) (lf 13624369291) (lf 13624369291)) (node (lf 138001394393267) (lf 909835989198389318) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272225) (lf 9003074085033454960744) (lf 15101272225) (lf 15101272225)) (lf 3227913)) (node (node (lf 14429642887) (lf 1044940126038065160) (lf 14429642887) (lf 14429642887)) (node (lf 119310502125765) (lf 1099000919389798492) (lf 119310502125765) (lf 119310502125765)) (lf 7315742795) (lf 3260741)) (node (node (lf 103914386137229) (lf 972882532805312532) (lf 103914386137229) (lf 103914386137229)) (node (lf 131405532717255) (lf 7969885229540465754124) (lf 131405532717255) (lf 131405532717255)) (lf 138555110105330) (lf 3375473))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 9463472261) (lf 9463472261)) (node (lf 102266796662930) (lf 1004418177973239864) (lf 102266796662930) (lf 102266796662930)) (node (lf 104576584825608357357961242) (lf 9003002001051137835064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067245757)) (node (node (lf 18253709320) (lf 9150593980134220103758) (lf 18253709320) (lf 18253709320)) (node (lf 1564855) (lf 1099000917913403462) (lf 1564855) (lf 1564855)) (lf 133056612319460) (lf 3326229)) (node (node (lf 119309428007063) (lf 860290892316508172) (lf 119309428007063) (lf 119309428007063)) (node (lf 15638012041) (lf 7305739390291907379208) (lf 15638012041) (lf 15638012041)) (lf 1941613) (lf 3359055)) (node (node (lf 1826977) (lf 1004400584578973734) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421138) (lf 8707709960891962720276) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16577781975) (lf 3187075))) (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669491) (lf 891816086688284732) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 8707773033276978577468) (lf 68725987057693) (lf 68725987057693)) (lf 2105595)) (node (node (lf 12013723795) (lf 105014501302310) (lf 12013723795) (lf 12013723795)) (node (lf 47834058006599) (lf 1098989372571549770) (lf 47834058006599) (lf 47834058006599)) (lf 15906676933) (lf 3309861)) (node (node (lf 3959660571) (lf 990896930777956364) (lf 3959660571) (lf 3959660571)) (node (lf 129207314800843) (lf 8707754990291166740488) (lf 129207314800843) (lf 129207314800843)) (lf 3014760) (lf 3342681)) (node (node (lf 2392164) (lf 1004421475300212774) (lf 2392164) (lf 2392164)) (node (lf 103367511432038939215151126) (lf 8560136018197622521894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775554777) (lf 9297861658262689251352))) (node (node (node (lf 13490135177) (lf 123159932829786) (lf 13490135177) (lf 13490135177)) (node (lf 12416639129) (lf 945863680263340100) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266232520860) (lf 8117540277710028996676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050849)) (node (node (lf 85772108734610) (lf 882810539452432392) (lf 85772108734610) (lf 85772108734610)) (node (lf 1035941177416278150) (lf 1044953873624399960) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577781927) (lf 3178809)) (node (node (lf 1286173) (lf 801722103908155412) (lf 1286173) (lf 1286173)) (node (lf 1810573) (lf 7231952416195958210572) (lf 1810573) (lf 1810573)) (lf 16577880275) (lf 3195235)) (node (node (lf 15637733513) (lf 909820589593149482) (lf 15637733513) (lf 15637733513)) (node (lf 48934106505241) (lf 7969876243231931924530) (lf 48934106505241) (lf 48934106505241)) (lf 9445854496202495295672) (lf 9150485864056349065240)))) (node (node (node (node (lf 80273610948740) (lf 117658213859356) (lf 80273610948740) (lf 80273610948740)) (node (lf 1941645) (lf 1044940128856637490) (lf 1941645) (lf 1941645)) (node (lf 1117015867454570648) (lf 8707755016679445807160) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 68727732084829)) (node (node (lf 1946263563) (lf 8265105225299742343240) (lf 1946263563) (lf 1946263563)) (node (lf 9224227824150619963546) (lf 1004418178912763974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 876645) (lf 3178765)) (node (node (lf 31337759301641) (lf 1062924286098661384) (lf 31337759301641) (lf 31337759301641)) (node (lf 13490512009) (lf 1099005865245966440) (lf 13490512009) (lf 13490512009)) (lf 7181262891) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 990873288258060308) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15101190345) (lf 8707908114877520871436) (lf 15101190345) (lf 15101190345)) (lf 2023543) (lf 3506545))) (node (node (node (lf 13221601413) (lf 9298167905236374257692) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376620322962) (lf 990896933730746424) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 7453367414664683094076) (lf 138003407855819) (lf 138003407855819)) (lf 139104664527069)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (node (lf 2621500) (lf 972888583004946506) (lf 2621500) (lf 2621500)) (lf 7047258181) (lf 3522841)) (node (node (lf 101715094446217) (lf 891817738975625228) (lf 101715094446217) (lf 101715094446217)) (node (lf 58829979639883) (lf 7231970428395444469768) (lf 58829979639883) (lf 58829979639883)) (lf 16980484331) (lf 3162451)) (node (node (lf 1826971) (lf 882810541465698342) (lf 1826971) (lf 1826971)) (node (lf 133055538446547) (lf 8707754996888236507156) (lf 133055538446547) (lf 133055538446547)) (lf 2039929) (lf 3506557))) (node (node (node (lf 13355901063) (lf 119860189937736) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418967) (lf 972882535489667132) (lf 135801968418967) (lf 135801968418967)) (node (lf 1567320846287716380) (lf 8560262131081817030716) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2105535)) (node (node (lf 14161436819) (lf 630578720997998600) (lf 14161436819) (lf 14161436819)) (node (lf 12027664488512367419398) (lf 1004421478253002834) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 7986815079) (lf 3326247)) (node (node (lf 6107127819) (lf 1044912086343999500) (lf 6107127819) (lf 6107127819)) (node (lf 1941707) (lf 8707836055084459556872) (lf 1941707) (lf 1941707)) (lf 8255348851) (lf 3244381)) (node (node (lf 1368103) (lf 1044926379995160614) (lf 1368103) (lf 1368103)) (node (lf 135804116164807) (lf 7969822195638356869162) (lf 135804116164807) (lf 135804116164807)) (lf 141303956283609) (lf 113259898847256))) (node (node (node (lf 2885787659) (lf 138550679928886) (lf 2885787659) (lf 2885787659)) (node (lf 136351858475160) (lf 990899682979577924) (lf 136351858475160) (lf 136351858475160)) (node (lf 778327) (lf 8560262136579375169606) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 3691192343) (lf 891787499385962504) (lf 3691192343) (lf 3691192343)) (node (lf 48933166964805) (lf 1062968266563772504) (lf 48933166964805) (lf 48933166964805)) (lf 8121032807) (lf 3391803)) (node (node (lf 51129237020685) (lf 860290892853379092) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906414733) (lf 8560117989505461846028) (lf 15906414733) (lf 15906414733)) (lf 16309182643) (lf 3178857)) (node (node (lf 15637880969) (lf 1044940128319766570) (lf 15637880969) (lf 15637880969)) (node (lf 66526963769369) (lf 8707908135768241799218) (lf 66526963769369) (lf 66526963769369)) (lf 8389615707) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 8265105198911463276568) (lf 155653) (lf 155653)) (node (lf 12550758539) (lf 882810542271004722) (lf 12550758539) (lf 12550758539)) (node (lf 136904298930391) (lf 8560136028093227171896) (lf 136904298930391) (lf 136904298930391)) (lf 16980599027)) (node (node (lf 9597722763) (lf 113263120072776) (lf 9597722763) (lf 9597722763)) (node (lf 67624059232299) (lf 1044957722250641476) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 8560262143176444936274) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 10268893331) (lf 945830694914506760) (lf 10268893331) (lf 10268893331)) (node (lf 57729259986953) (lf 1044956066809110620) (lf 57729259986953) (lf 57729259986953)) (lf 16712016103) (lf 3473729)) (node (node (lf 86322065875085) (lf 891794096455729172) (lf 86322065875085) (lf 86322065875085)) (node (lf 183624750719050) (lf 7969840193544191967244) (lf 183624750719050) (lf 183624750719050)) (lf 1675405039932162148) (lf 3506539))) (node (node (node (lf 4630585349) (lf 7600959364060951412764) (lf 4630585349) (lf 4630585349)) (node (lf 32439284424723) (lf 882810542673657912) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 7969939296925250109496) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005)) (node (node (lf 1155211) (lf 117661569302606) (lf 1155211) (lf 1155211)) (node (lf 8389107741) (lf 1004423676470984774) (lf 8389107741) (lf 8389107741)) (lf 1594336947366314084) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 666609717040283660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15638012101) (lf 5460866824533992112136) (lf 15638012101) (lf 15638012101)) (lf 15906726059) (lf 3539273)) (node (node (lf 778267) (lf 1062954525352886292) (lf 778267) (lf 778267)) (node (lf 50033618214931) (lf 7969822183543728963604) (lf 50033618214931) (lf 50033618214931)) (lf 7986896951) (lf 3309941))) (node (node (node (lf 4764803079) (lf 136351656640566) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508519) (lf 1062950674377728056) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675162) (lf 8707746011679214305340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (node (lf 1459221259681832964) (lf 1004423676739420234) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 7852564549) (lf 3473695)) (node (node (lf 6789122479188201341064) (lf 1004413776973873164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1486246157188947978) (lf 8560136001704948105224) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 1941733) (lf 3424599)) (node (node (lf 1826959) (lf 909818390569893926) (lf 1826959) (lf 1826959)) (node (lf 1761367) (lf 8707908119275567382548) (lf 1761367) (lf 1761367)) (lf 66528306077753) (lf 3473791))) (node (node (node (lf 1677795333) (lf 138552290541646) (lf 1677795333) (lf 1677795333)) (node (lf 9076653868811560468630) (lf 891820491177246788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 8707908141265799938108) (lf 16980353243) (lf 16980353243)) (lf 2023663)) (node (node (lf 1243006692703223812) (lf 860278797419986952) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 127007486189767) (lf 1062964973599031378) (lf 127007486189767) (lf 127007486189767)) (lf 16040927463) (lf 3457327)) (node (node (lf 14698127515) (lf 1098955282677751820) (lf 14698127515) (lf 14698127515)) (node (lf 15906611403) (lf 6936642381429482881036) (lf 15906611403) (lf 15906611403)) (lf 8255332435) (lf 3375457)) (node (node (lf 15503646887) (lf 1099000915765919782) (lf 15503646887) (lf 15503646887)) (node (lf 9076798002144061472918) (lf 7969903260431649685546) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303956185305) (lf 138548666662936)))) (node (node (node (node (lf 1161938600137375748) (lf 9150593950447406153752) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1548459) (lf 891810589130145842) (lf 1548459) (lf 1548459)) (node (lf 136903762043033) (lf 7453367412465659838520) (lf 136903762043033) (lf 136903762043033)) (lf 16846315739)) (node (node (lf 11476787339) (lf 9150512912042392404040) (lf 11476787339) (lf 11476787339)) (node (lf 11585104750433446215706) (lf 1098986074036666436) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 193520556818520) (lf 8707908156658962727000) (lf 193520556818520) (lf 193520556818520)) (lf 3350935)) (node (node (lf 12282159251) (lf 990896930509520904) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745161) (lf 1062972122370768988) (lf 57730333745161) (lf 57730333745161)) (lf 1117020816129425608) (lf 3178821)) (node (node (lf 88521223348365) (lf 1004413777510744084) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893197967) (lf 9002857861673805905932) (lf 13893197967) (lf 13893197967)) (lf 139104933028069) (lf 3309933))) (node (node (node (lf 172037) (lf 7896134290838605381660) (lf 172037) (lf 172037)) (node (lf 1378164162030886930) (lf 1004411580903374904) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133398212635) (lf 9002983986652628320312) (lf 51133398212635) (lf 51133398212635)) (lf 14020088513050138345532)) (node (node (lf 13892706443) (lf 8043744299713359953998) (lf 13892706443) (lf 13892706443)) (node (lf 16980091037) (lf 1062958376529264710) (lf 16980091037) (lf 16980091037)) (lf 1925351) (lf 3178773)) (node (node (lf 101715094462613) (lf 860285394758287372) (lf 101715094462613) (lf 101715094462613)) (node (lf 128106595131529) (lf 8707529810309797806088) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155) (lf 3260747)) (node (node (lf 1319063) (lf 1099000914557960212) (lf 1319063) (lf 1319063)) (node (lf 1522266157846519826) (lf 7231970434992514236436) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 16712130743) (lf 3449251))) (node (node (node (lf 9597689991) (lf 1523770) (lf 9597689991) (lf 9597689991)) (node (lf 11437512781245968695318) (lf 882810542942093372) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057755) (lf 8560181066288524214332) (lf 68725987057755) (lf 68725987057755)) (lf 1007711)) (node (node (lf 10403094675) (lf 9150566962934502342742) (lf 10403094675) (lf 10403094675)) (node (lf 15369543813) (lf 1062960575552520266) (lf 15369543813) (lf 15369543813)) (lf 16443580645) (lf 3195173)) (node (node (lf 7969822190145161576584) (lf 972882532268441612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13893197963) (lf 8560172030501967134728) (lf 13893197963) (lf 13893197963)) (lf 131407344877774) (lf 3211609)) (node (node (lf 15100813465) (lf 1004418176765280294) (lf 15100813465) (lf 15100813465)) (node (lf 65426781003847) (lf 7231970444888118886438) (lf 65426781003847) (lf 65426781003847)) (lf 13872496543863466033208) (lf 85772107743256))) (node (node (node (lf 13490004103) (lf 2031736) (lf 13490004103) (lf 13490004103)) (node (lf 66524279136281) (lf 909834883244310596) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 8560181070686570725444) (lf 15101304989) (lf 15101304989)) (lf 1958079)) (node (node (lf 86321931657349) (lf 828737104602660872) (lf 86321931657349) (lf 86321931657349)) (node (lf 118211393151111) (lf 990910678095855704) (lf 118211393151111) (lf 118211393151111)) (lf 16040911047) (lf 3227955)) (node (node (lf 14698111115) (lf 860280997248581652) (lf 14698111115) (lf 14698111115)) (node (lf 1941701) (lf 6789203536828359393292) (lf 1941701) (lf 1941701)) (lf 16846332147) (lf 3514795)) (node (node (lf 1908903) (lf 882798991828877354) (lf 1908903) (lf 1908903)) (node (lf 66526963769431) (lf 8117414167024857743410) (lf 66526963769431) (lf 66526963769431)) (lf 9445854497302812229816) (lf 7896107267041817853976)))) (node (node (node (node (lf 1138823) (lf 109961632350236) (lf 1138823) (lf 1138823)) (node (lf 15906349227) (lf 972882534818578482) (lf 15906349227) (lf 15906349227)) (node (lf 136903761928345) (lf 8707746009480191049784) (lf 136903761928345) (lf 136903761928345)) (lf 16846119099)) (node (node (lf 13624500363) (lf 136352864600136) (lf 13624500363) (lf 13624500363)) (node (lf 7010609527555859234970) (lf 909835982755938374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 17248821409) (lf 3260681)) (node (node (lf 14429905047) (lf 1044909887320743944) (lf 14429905047) (lf 14429905047)) (node (lf 110514274869385) (lf 1062977068226936936) (lf 110514274869385) (lf 110514274869385)) (lf 7315742763) (lf 3293509)) (node (node (lf 121506572181645) (lf 972858889748545556) (lf 121506572181645) (lf 121506572181645)) (node (lf 8781650092016033906830) (lf 8707754992490189996044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136355885498596) (lf 3441009))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (node (lf 133053390700723) (lf 972882535221231672) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357895706) (lf 8707908139066776682552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067049149)) (node (node (lf 2228236) (lf 9298167932724164952142) (lf 2228236) (lf 2228236)) (node (lf 21475328056) (lf 945866985240674378) (lf 21475328056) (lf 21475328056)) (lf 1876069) (lf 3375385)) (node (node (lf 88520954912905) (lf 882810539720867852) (lf 88520954912905) (lf 88520954912905)) (node (lf 128107668906121) (lf 7969822176946659196936) (lf 128107668906121) (lf 128107668906121)) (lf 8389501035) (lf 3457359)) (node (node (lf 1269911) (lf 860288695038050342) (lf 1269911) (lf 1269911)) (node (lf 133605361377491) (lf 7969876226739257507860) (lf 133605361377491) (lf 133605361377491)) (lf 16577781943) (lf 3219847))) (node (node (node (lf 11208351879) (lf 113263120072776) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 909832140706365500) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 9002920938456868274236) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2105591)) (node (node (lf 14161207443) (lf 107764958093380) (lf 14161207443) (lf 14161207443)) (node (lf 56630687948871) (lf 1098989367538212938) (lf 56630687948871) (lf 56630687948871)) (lf 16443547845) (lf 3326245)) (node (node (lf 6107144219) (lf 990868890211549196) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173398212746) (lf 7969939270536971042824) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 24696946792) (lf 3391835)) (node (node (lf 19596607492) (lf 990896932522786854) (lf 19596607492) (lf 19596607492)) (node (lf 103367511432038939215052822) (lf 9002857875967457067046) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775554745) (lf 100065759117336))) (node (node (node (lf 900803497552822404) (lf 138553498501216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16711622839) (lf 1004418178778546244) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 8560262135479863541828) (lf 1826911) (lf 1826911)) (lf 17249018081)) (node (node (lf 83572884127876) (lf 882780300131205128) (lf 83572884127876) (lf 83572884127876)) (node (lf 1035945575462789254) (lf 1044953867785855064) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15503777959) (lf 3211577)) (node (node (lf 15944730714125) (lf 1004400583371014164) (lf 15944730714125) (lf 15944730714125)) (node (lf 1941645) (lf 7748461250260765179916) (lf 1941645) (lf 1941645)) (lf 16577880243) (lf 3228003)) (node (node (lf 1515657) (lf 972882534281707562) (lf 1515657) (lf 1515657)) (node (lf 66526426882073) (lf 9002893911361545863218) (lf 66526426882073) (lf 66526426882073)) (lf 2056315) (lf 113259898847256)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (node (lf 129754989936780) (lf 1044932977064927282) (lf 129754989936780) (lf 129754989936780)) (node (lf 1117012018962432152) (lf 7969903268128231079992) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 68727732019293)) (node (node (lf 1946263557) (lf 9150548940839411433544) (lf 1946263557) (lf 1946263557)) (node (lf 1548349) (lf 972886377539240006) (lf 1548349) (lf 1548349)) (lf 942181) (lf 3195149)) (node (node (lf 31337759285257) (lf 1062972116733624328) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107668906183) (lf 1099005867393450088) (lf 128107668906183) (lf 128107668906183)) (lf 13355992207901063725098) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 1004423673115541524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1843401) (lf 6789167512429386874900) (lf 1843401) (lf 1843401)) (lf 8121147507) (lf 3539313))) (node (node (node (lf 13221666949) (lf 102266795671606) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 1044940129259290680) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7748515319844572790844) (lf 120410684874907) (lf 120410684874907)) (lf 139104664527037)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (node (lf 2621496) (lf 972888576562495562) (lf 2621496) (lf 2621496)) (lf 860261) (lf 3490077)) (node (node (lf 119307280490633) (lf 891789698409218060) (lf 119307280490633) (lf 119307280490633)) (node (lf 50033081278475) (lf 7305757404690416893960) (lf 50033081278475) (lf 50033081278475)) (lf 16980484331) (lf 3195219)) (node (node (lf 1237135) (lf 882796792805621798) (lf 1237135) (lf 1237135)) (node (lf 119861130453138) (lf 9002920916466635718676) (lf 119861130453138) (lf 119861130453138)) (lf 66528440393833) (lf 3539325))) (node (node (node (lf 13356032135) (lf 123158724870216) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 990896933999181884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067548) (lf 9002983988851651575868) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 1004379691844468744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736546106405347334) (lf 990907379560972370) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7047274567) (lf 3162411)) (node (node (lf 6107389979) (lf 1044957718492545036) (lf 6107389979) (lf 6107389979)) (node (lf 1663117) (lf 9002983960264349253640) (lf 1663117) (lf 1663117)) (lf 7852679251) (lf 3277149)) (node (node (lf 3691307015) (lf 1044957720237375526) (lf 3691307015) (lf 3691307015)) (node (lf 118211661586583) (lf 8117396148228301717546) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283577) (lf 1245208))) (node (node (node (lf 5033271307) (lf 8265123229802647207990) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 990899676537126980) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 8707836089169320017990) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 5838675991) (lf 1004411577682149384) (lf 5838675991) (lf 5838675991)) (node (lf 57729259987013) (lf 1062972122102333528) (lf 57729259987013) (lf 57729259987013)) (lf 66527500755017) (lf 3350935)) (node (node (lf 51131384569877) (lf 1004406080929234964) (lf 51131384569877) (lf 51131384569877)) (node (lf 15906611341) (lf 8707691942095406694412) (lf 15906611341) (lf 15906611341)) (lf 2007157) (lf 3211625)) (node (node (lf 127555698213000) (lf 1044957720505810986) (lf 127555698213000) (lf 127555698213000)) (node (lf 66526426767385) (lf 9003074055346641010738) (lf 66526426767385) (lf 66526426767385)) (lf 8389615675) (lf 119856968712216))))) (node (node (node (node (node (lf 90119) (lf 9150548914451132366872) (lf 90119) (lf 90119)) (node (lf 15772115115) (lf 882803389875388466) (lf 15772115115) (lf 15772115115)) (node (lf 123709622509721) (lf 8707709980683172020280) (lf 123709622509721) (lf 123709622509721)) (lf 16980599019)) (node (node (lf 10403029131) (lf 7896134315027861192776) (lf 10403029131) (lf 10403029131)) (node (lf 32439015923739) (lf 1062957277017636932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 8707908153360427843666) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 10268893319) (lf 1004418174752014344) (lf 10268893319) (lf 10268893319)) (node (lf 57730333745221) (lf 1044957723861254236) (lf 57730333745221) (lf 57730333745221)) (lf 15638257865) (lf 3506497)) (node (node (lf 103914386186389) (lf 1004411578487455764) (lf 103914386186389) (lf 103914386186389)) (node (lf 183624750719046) (lf 8117414146134136815628) (lf 183624750719046) (lf 183624750719046)) (lf 1675407238955417700) (lf 3178861))) (node (node (node (lf 1409392645) (lf 109961632350236) (lf 1409392645) (lf 1409392645)) (node (lf 63225878470707) (lf 882806688410271800) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978131) (lf 8117540271112959230008) (lf 67626206978131) (lf 67626206978131)) (lf 68726792364093)) (node (node (lf 10537246853) (lf 119860592590926) (lf 10537246853) (lf 10537246853)) (node (lf 12685107357) (lf 1044943978019749958) (lf 12685107357) (lf 12685107357)) (lf 1892581) (lf 3457297)) (node (node (lf 10330573028832560988180) (lf 1004384090159480844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 13490495625) (lf 6936606350433440595976) (lf 13490495625) (lf 13490495625)) (lf 16040943819) (lf 3162443)) (node (node (lf 778263) (lf 1062930883168428052) (lf 778263) (lf 778263)) (node (lf 63227757748243) (lf 8117396136133673811988) (lf 63227757748243) (lf 63227757748243)) (lf 16712130803) (lf 3342709))) (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (node (lf 65424767508503) (lf 1062972119954849848) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029609626) (lf 9002893916859104002108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513899808129212)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (node (lf 1459221259681832964) (lf 1044946177043005514) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 958565) (lf 3490079)) (node (node (lf 7969714099905612644488) (lf 945860934504169484) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12175328519692063694858) (lf 8707709954294892953608) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 2072813) (lf 3490135)) (node (node (lf 8191210140627507527822) (lf 1004413778718703654) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48934106587207) (lf 9003074038853966594068) (lf 48934106587207) (lf 48934106587207)) (lf 66528305946681) (lf 3506559))) (node (node (node (lf 4899151881) (lf 1753174) (lf 4899151881) (lf 4899151881)) (node (lf 1515577) (lf 891820484734795844) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 9003056046445689634876) (lf 14832853149) (lf 14832853149)) (lf 2023647)) (node (node (lf 1243008891726479364) (lf 1004393985495842824) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 127008023060679) (lf 1062964968028889170) (lf 127008023060679) (lf 127008023060679)) (lf 16577798375) (lf 3506479)) (node (node (lf 12550627475) (lf 860278798225293332) (lf 12550627475) (lf 12550627475)) (node (lf 14832722061) (lf 8707529812508821061644) (lf 14832722061) (lf 14832722061)) (lf 8255332403) (lf 3408225)) (node (node (lf 126456052375686) (lf 860285396771553322) (lf 126456052375686) (lf 126456052375686)) (node (lf 9076798001593970114710) (lf 8707773023381373927466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136904835801273) (lf 102264782405656)))) (node (node (node (node (lf 1106053) (lf 9298167903037351002136) (lf 1106053) (lf 1106053)) (node (lf 1400973) (lf 1004411580500721714) (lf 1400973) (lf 1400973)) (node (lf 136904298930377) (lf 7969876246530466807864) (lf 136904298930377) (lf 136904298930377)) (lf 16846315707)) (node (node (lf 13624270987) (lf 117661166649416) (lf 13624270987) (lf 13624270987)) (node (lf 103916399648939) (lf 1098986069003329604) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305049) (lf 9003056061838852423768) (lf 15101305049) (lf 15101305049)) (lf 3178761)) (node (node (lf 14429642899) (lf 990866691188293640) (lf 14429642899) (lf 14429642899)) (node (lf 12101460469257547055112) (lf 1098999268176199772) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1925227) (lf 3195205)) (node (node (lf 121506840682645) (lf 945837291984273428) (lf 121506840682645) (lf 121506840682645)) (node (lf 16040714439) (lf 7969876222341210996748) (lf 16040714439) (lf 16040714439)) (lf 1135043461982863588) (lf 3342701))) (node (node (node (lf 4630683653) (lf 8265069172313467502620) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 909832140437930040) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 8560280143281303289912) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245805)) (node (node (lf 13892706439) (lf 8265105228598277226574) (lf 13892706439) (lf 13892706439)) (node (lf 138551150198940) (lf 1062958370959122502) (lf 138551150198940) (lf 138551150198940)) (lf 1990887) (lf 3277077)) (node (node (lf 119307280507029) (lf 860288693293219852) (lf 119307280507029) (lf 119307280507029)) (node (lf 15638143177) (lf 7453250292487068925960) (lf 15638143177) (lf 15638143177)) (lf 15772246187) (lf 3293515)) (node (node (lf 1319055) (lf 1004396186532397094) (lf 1319055) (lf 1319055)) (node (lf 1522279351986053138) (lf 7453331363877431509012) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16577880279) (lf 3506553))) (node (node (node (lf 10134560903) (lf 117660227125306) (lf 10134560903) (lf 10134560903)) (node (lf 11437512781245968597014) (lf 882808887433527356) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555816989) (lf 9002902924058358759484) (lf 53332555816989) (lf 53332555816989)) (lf 974943)) (node (node (lf 12013707411) (lf 9150593984532266614870) (lf 12013707411) (lf 12013707411)) (node (lf 125357748953220) (lf 1062960569982378058) (lf 125357748953220) (lf 125357748953220)) (lf 15638241477) (lf 3227941)) (node (node (lf 7969822190145161560200) (lf 972854491702034444) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15772377291) (lf 7969885227341442498568) (lf 15772377291) (lf 15772377291)) (lf 24696946792) (lf 3277145)) (node (node (lf 123156108116120) (lf 972882534013272102) (lf 123156108116120) (lf 123156108116120)) (node (lf 47834326425623) (lf 7305757421183091310630) (lf 47834326425623) (lf 47834326425623)) (lf 13872496543862660726840) (lf 8043483061248158040088))) (node (node (node (lf 10268778629) (lf 2064508) (lf 10268778629) (lf 10268778629)) (node (lf 8120639513) (lf 1004413780731969604) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 7969903274725300846660) (lf 139103322218653) (lf 139103322218653)) (lf 9445859000902036996286)) (node (node (lf 702645114753925252) (lf 1004403881100640264) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1035945575865450695) (lf 990910671653404760) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040911015) (lf 3506487)) (node (node (lf 14698373275) (lf 1004396185324437524) (lf 14698373275) (lf 14698373275)) (node (lf 1613965) (lf 9002812825677532119052) (lf 1613965) (lf 1613965)) (lf 16443662547) (lf 3539297)) (node (node (lf 12416508041) (lf 1004410480452206634) (lf 12416508041) (lf 12416508041)) (node (lf 53332287348761) (lf 8560136024794692288562) (lf 53332287348761) (lf 53332287348761)) (lf 9187586568371679461560) (lf 8043681219631762702360)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (node (lf 1548429) (lf 990896933328093234) (lf 1548429) (lf 1548429)) (node (lf 1117015867454570696) (lf 7969885253729721565240) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2072701)) (node (node (lf 7453250302387237781643) (lf 138551887888456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029098) (lf 1004413780866187334) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9445746397716005191840) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 1044957718224109576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14564270279) (lf 1062977062656868447) (lf 14564270279) (lf 14564270279)) (lf 8255266891) (lf 3342661)) (node (node (lf 121508719730837) (lf 1004421474092253204) (lf 121508719730837) (lf 121508719730837)) (node (lf 1695945) (lf 8560262104693537964044) (lf 1695945) (lf 1695945)) (lf 138554908754148) (lf 3457393))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (node (lf 133053122240658) (lf 972878680957845560) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003542139091) (lf 9003074058645175894072) (lf 138003542139091) (lf 138003542139091)) (lf 141304224719037)) (node (node (lf 2228232) (lf 119861129461846) (lf 2228232) (lf 2228232)) (node (lf 21475328056) (lf 945866978798223434) (lf 21475328056) (lf 21475328056)) (lf 7315726437) (lf 3424537)) (node (node (lf 101715631349909) (lf 882782499154460684) (lf 101715631349909) (lf 101715631349909)) (node (lf 8560262138234951729288) (lf 8560117987306438590472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8389501029) (lf 3490127)) (node (node (lf 1269903) (lf 1004403883113906214) (lf 1269903) (lf 1269903)) (node (lf 133605092909203) (lf 9002893894868871446548) (lf 133605092909203) (lf 133605092909203)) (lf 16577650871) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1638472) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 909830485197799484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927516) (lf 8117513251714218213436) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2105583)) (node (node (lf 12013756563) (lf 120959097626716) (lf 12013756563) (lf 12013756563)) (node (lf 47834057990151) (lf 1099000918181838922) (lf 47834057990151) (lf 47834057990151)) (lf 1099008067021611204) (lf 3162407)) (node (node (lf 3959644179) (lf 1004423672578670604) (lf 3959644179) (lf 3959644179)) (node (lf 1663173) (lf 8117540244724680163336) (lf 1663173) (lf 1663173)) (lf 1990771) (lf 3490139)) (node (node (lf 19596607492) (lf 1004423674323501094) (lf 19596607492) (lf 19596607492)) (node (lf 119311441748167) (lf 8707755006783841157158) (lf 119311441748167) (lf 119311441748167)) (lf 136905775456473) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 9150422830154240180278) (lf 1138699) (lf 1138699)) (node (lf 136901614297241) (lf 972885278027612228) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 7969939304621831503942) (lf 794719) (lf 794719)) (lf 141304157634784)) (node (node (lf 85771907383428) (lf 1004410478170505224) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575865442438) (lf 1044957723592818776) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9076870068535266164902) (lf 3277113)) (node (node (lf 51129237069845) (lf 828743701672427540) (lf 51129237069845) (lf 51129237069845)) (node (lf 15906611397) (lf 7969822179145682452492) (lf 15906611397) (lf 15906611397)) (lf 16846315731) (lf 3309923)) (node (node (lf 1908921) (lf 990885382885965866) (lf 1908921) (lf 1908921)) (node (lf 66526963769417) (lf 9002920932959310135346) (lf 66526963769417) (lf 66526963769417)) (lf 8389615731) (lf 8265069170114444247064)))) (node (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (node (lf 2474026) (lf 1044957721042681906) (lf 2474026) (lf 2474026)) (node (lf 9150593986187843141784) (lf 8117477220718175928376) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 68727732019261)) (node (node (lf 1206980094170578948) (lf 8265123239698251857992) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094124061) (lf 1004421477447696454) (lf 4094124061) (lf 4094124061)) (lf 876647) (lf 3244301)) (node (node (lf 48929945329673) (lf 1098983321566609416) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125705) (lf 1099008064269221996) (lf 119310502125705) (lf 119310502125705)) (lf 16040960235) (lf 3260743)) (node (node (lf 8117414157133615939724) (lf 1044940126843371540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15034073288) (lf 7453250299084138692628) (lf 15034073288) (lf 15034073288)) (lf 8121147479) (lf 3178869))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (node (lf 31339772796967) (lf 1044936275599810616) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 7969876248729490063420) (lf 138003407790235) (lf 138003407790235)) (lf 139104664395965)) (node (node (lf 5570207763) (lf 123159932829786) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 1004421477716131914) (lf 1613893) (lf 1613893)) (lf 7852630117) (lf 3359007)) (node (node (lf 119309428007061) (lf 1004411577950584844) (lf 119309428007061) (lf 119309428007061)) (node (lf 1486246157188972619) (lf 7453331357280361742344) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1941739) (lf 3227987)) (node (node (lf 1564823) (lf 1004410480183771174) (lf 1564823) (lf 1564823)) (node (lf 133055269986450) (lf 8560262109091584475156) (lf 133055269986450) (lf 133055269986450)) (lf 66528440295513) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 138551887888456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925158) (lf 1004423675799896124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 8560280145480326545468) (lf 15101305051) (lf 15101305051)) (lf 2056431)) (node (node (lf 1220629) (lf 860268901815189512) (lf 1220629) (lf 1220629)) (node (lf 12027736550504451858438) (lf 1004423677276291154) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7047274535) (lf 3244331)) (node (node (lf 10537361555) (lf 1062954524816015372) (lf 10537361555) (lf 10537361555)) (node (lf 14832722117) (lf 8707854069482969071624) (lf 14832722117) (lf 14832722117)) (lf 7852679219) (lf 3293533)) (node (node (lf 6912663591) (lf 1062954526560845862) (lf 6912663591) (lf 6912663591)) (node (lf 9076798002144061571270) (lf 7969876238833885413418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745) (lf 117657945423896))) (node (node (node (lf 2885902347) (lf 8265069188806141919290) (lf 2885902347) (lf 2885902347)) (node (lf 33539064487979) (lf 1004423676336767044) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 9002983994349209714758) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 3691175955) (lf 909832137216704520) (lf 3691175955) (lf 3691175955)) (node (lf 40136939708425) (lf 1098997069152944216) (lf 40136939708425) (lf 40136939708425)) (lf 8121032805) (lf 3375425)) (node (node (lf 51131384569869) (lf 882810540257738772) (lf 51131384569869) (lf 51131384569869)) (node (lf 1062970471896088716) (lf 9002839847275296391180) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13724936103172250681444) (lf 3228009)) (node (node (lf 1400875) (lf 1062972119015325738) (lf 1400875) (lf 1400875)) (node (lf 12691900407449987498056) (lf 7231970454783723536440) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8255332443) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p24040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1374022850300d234be3c086978ec61a5a666c5530dc73334371468d89c2158c12584a503c21a343bc429b85620a6a696c2b10c160a6a695c163033d31ee25d850298eb01ec1014c6b98f631d41828c6a9a53329c19b4c7b86160bfc63d4d2787fa226a451c3f507de0fcc4514d258616348e25d82c6908b0e2c1aa47e38fc609a413788448fc71f8c13587d49a43197432985f09a3f042c1f14cbd8a3632f467e4d1d80561dd268dc1ab036a051a68cc2b10ada15c414b4cfd8106080a3bac4c105911c56260851500f600ac67e46df8ec61c5236cc1ab036a0532359c0bf005a335c66880e48d631d8c35846a78c7e164a2fac7170b4b1bf4359415188ee09f43b287690f821e6435f86e30f7e1a9c3cb821f044202d405b85510aa607fc26f804300f6007c28a84b704061b8436f87630f521a1c3ba86d9001a12940f080ff0b4a06a432881510bea0a6a245c4770915344625f8d109a2f33b4338866e8dd7121424182f6829f1ecc375414b829606b40a74d1381b60f0a680c67b0e1d0b1601282c48463006c086823104c133fe37f8cf38f821b8a678c10b029933b63038605096533a630484690c8d30b615686488f1311dc15e848b0ed71c1c36bc76d0ed51a462bd80db046d068e2b584b30b5216520d0c1a10356068a344c0bd01cd075e25e81d68d031b3433dc7b50d2117ce33d86d30d121c542f98c29099e33b233dc5f31852133c6808c0e8be719ec59a80230dae307425a85f309a630ac28981d50d9e1a043c48c2d0a71330e08c8068985b17cc2698c2b19fe30b4310836b184d17ce33d8b35181e0c2c01184b50be61b4c3448715058d17ce33d8b35004633ca2f7c5f30caa17ba36bc6d717d30d5c60746dd9a121b3a36bccff057e13e41ad84d68d0b188429c467b99fe30b425584a7146a1a1400a801900ee330c25084a30aba157c6128be919e2303c6748c1d012a022c5ed8b77005233cc365867b0dae1b7410181eb04fa2f2411d823d03c2012c60b831505ea0f741ed826299d31a146788ce9181d340e38c870c99e30afc67f84f919e2135a661ccc3185633c625a868509a6303c67882c10e2a1a243698d0303a93446311853899eb129c18d82f2998714cc3428cff09f2135c6748c1d1a221a140458b77005202545ed8515096a137c5d2c1d50d961dc633d877109491a1667f8c2d096a330c67a8c0f09a600dc615801b1a262e940168d1703d62f2426f8cf30d961b4433d86850ee21e8c68a8c271a32144c2524d1986be307268bc55d0abe309406d8be89a2b18842c34d13998633fc6168cf5181e00dc00d80bb096a12a40678be90abe074c365867b0dd608b413e8d1304162f6a689ccff185a330c67a8c0f006e006c0678be90abe12d42698c2b03a61b2c33d87710a2a129426f8d1183d62f22687c02903b1343608c807499eb00c467a4d0b99f20b22682c1c90291330e682802916ee340c6158cc3042e3002681c4d30062303a661cd0317b634140298c1709ba01445e4803f002e14540018cff185a12d425581d30d9619ec36b86dd0dd607841018cc3047a09f411d8be89a07341425a8031181e134c6158d0303a534263d487889a0b33cc00b803f00a6305c6858c0f09a630ac365867b0ee21b5c0288bc909ba33fc61684b50956078411e8d0917b6145468284a49a171b4c3448715096a0bf41634d099a0615146154d0399fe30b427c84b50a66340c26b4d078c46161a682c55f046e2fa2681c6cf0d021e241068c0106ae188c36d8c1c9a0300c46794cff89aa303c01884b519fe0752678c2f919e133fe36986890e2a1354676cc0f006233b267ec2030dba19ec38682c899f716dc08a826099f31c543448cf78da60762678ccf119eb33b438a86890da633ce25a81d699e328d451c802b005e00945bb8ba5166a33860438ce099df1b2c0ea4ced896a0b22675c02b05911c9e39387b30e1933a62698c2b0a26135461684b5095601dc00c836b184e188436d87870cf61c9c1a28423084a0f046124ce782f6027a672c7270f661b2a671c02b09920752670c0150022021403a8cdf826a04ac0e34cdd805e0b2266dc5790c2a08e266cc0bf01cd335e26381d899ab16dc08a83e299a7157405f83b099a31b44357c7910d5d1d560d487550f721b0234dc7270f661a6a667c5d10bb219ba2e7c5cf0bcb1ae43b687ae81f3182422240f381f2004c07945d78bae179433746db8a2614e2325c329059d0336259854d0ada19ba065c0cd0196071a324c6490ca6192a346c68d0db51c863b18720996f32dc36e4ccd8f821e4a665c7b30e4d1c6633d8718998700146614cc98f661b72663c6270a7132fe28a8cbe998b042c0e347418d0a1d023bec5030cff19fc3be4cc384fe157c116471b8cfe1c6a660c72b0f521cfa65fc7870a7132f61a1872f0dc132ee19282ce997314e43938cb78f661e1a65ac0cf01ed1cbe344872e99671ecc36b46f38dae1ecc37946ed8dda32c63d486de995f1da4656c7990d4d32ae087811300350436088810d003504160838105003532a630481650889166606782368b2716642558592994f0bd41cb82f6994b033c651c571046d32860d681b5033d327e0e48109029932760d781b7033d2d3e17e830b060e2d3a64dc4af045e079a64cc0cf0035325e02a8059038d325601c80f6964b008c01680291649) (q (ReplayFast.packedGroup 6 0x370e2bc8dc28c5b17f43164e2f805a0742716c1cd0216125c715c65507c938a608581469c4f01a434081d89c4b05bc30a84449c4719d42f64e218cea233a6bccd7905790a2e0a985fd0515386623586730a8e0aa43234d278b6a0992467c1cb092d228e07e859f07a5093e13680fb0b42093a406c3f511712016451880d0fe20fc440248a39146349c467489d9c322002403c89d07f2201a70fc11507cd1f4e22687d2913b387c44e83fb0fd9387e1f683ef0fe5201e1fb83eb100d38762cf85cc81ab036406a81c69c370fe444a4e1987ee1faa70bc451068937961588163038d374e0b1829a9b9f019c6e94c9b9936373a6c0c161015a3602380c03d01e90a3614686fb0e0134b66f282c68c070aac69644358c0610d26d4c4651b5134ce0b18d329c2b15c42ca4e13827e04f40fe4e1188de072c6954e0f843e33cc37f82bc9c1b1aa405a4caf995e02d2705c7410761382636280b48f8f11dc1f780fd0f8e1232701ce0302d208ca703c4d10b21381602181e09c071a4411a85790889336e32e8cdb04c1380601a80749bff02ac1538d2a9bfb001c04f4dfb815606626fcc0cf046537de08a83e48de3042c1f2424d849a1bc43c24df586a205b42234df380ea37c600b80ee9bdf1b0c39c4ded8cfe12926f5c387070a13746dd83449bd3055c1454de78d461c5a6f2c5031bc719fc3874de18cc6191a6efc03501e9377601a87c500351ade35b8703057936263048d889bb70594231819e9bb312a425885949baf13342ca41838576060c35ec6bd0e0d37560af81610035374e07d81289ba315bc69a4dcf84ae08da362ccad0d8934b60b18d2c9b9b195432e86469b971a8c3c74dc9841608726e3c6730c16191a6e2c5af0cdd370e2ba866e9b83140c6dfc67f0d9936f638386d7091936ee39786c69b7300ac04f4db78c1211843234db58cf233ba6d9c2a5057536761528d9c9b6313541674cc5890633123d1c2bb0c5a1e8c3804daf81da03ac00d47778e6e1de21eac7770e8a0f526d6c40719e136ae03380b68d3b027c281867f0d3936a630481651b1135b66b685509b4f1b5438b40b980ce0fe405c8da5995e12326d1ccf30d4936860e684969b3f04341314d9d88a635d26cdc6150891366608482609b2f0e1c18285529b2b0aec6bc80b49b270aec6c8cd6f0aa110d60ae84349b1f04241314d8d82ca111a6c5c4f505e936261a484469b0f130c6c2cd651b071b7429c4d81869a025a6bfccf3043d35f60b78615088d35ee33283e49af31aa43834d778dae1b9a6bac2bb0ed6122a6b9c7970aa535c630484469adf1c243ce4d6d9ad2123235cc6b90e0d35ae2458d698dae1e6a698c7b9016d34963a087129a2b17ec2194cbd837a05323b3c7a30ecd1f262458caf016d1f1e34587648f8b013402781c68f871a1c36347c183521de23dfc0b50aa21ee6355879c8f6f13146ac47b588a612223d9c0db0af608e23d6c00f002e03da0a8c2b102a108c615982308f530c146984799897e3452342c4bf0d091db60128d248ec7020c65e4757805a335a344c02f0d111c2e01782c2886b11e421a438588fa0e12361c70b0d851c2638587088de31c2c37846e98e161ba235dc70b0d751aae38586aa83531db40d446bd8eda1af239bc76d0e6d1bf63b687568d531db435446b98eda1ae2006c6fd00191b5637e86d48d471bf435146998dfa1a62343c7630d0d1d7e3b1875e8ea31d8c3a846a18ec61a823cbc7990f2d1cd63cc87348dcb1e6437247458f5a1d123d1c7b90f6d1bee3dc86fa8ee71f043b9468b8f821a2a399c7c10e651be63e086f88f231e443d1475d8f221d723a7c7910e9d1bde3c886f68eb71ea43ad472b8f521caa34fc7a90d3d1d363da874c8deb1ed437a46798f6619e239dc7b30e7519463e286508f0b1f2432847798f8e19423bbc7c30ca11dce3df86508a3b1e1428e44a58ee61292364c77909491b1e3bb84a483531b1c0d446c58d8a06a2361c6c903511afe36181a88d171afc0d4400d8d160032343c68700191a0e341800c8cfb19f400646798cf200326b3c38906a910ce23c843287a311ec1e843d388f60f4a1eac47b07a90e0e23e8382870f11f41c340f9890203e268fc4831a3d34ce1588d3299fb146c67e4d138af6344a6b2c4c31a1d33d60298cf48c97133c3254ca988d232a21cac48507291106240844084bf0acc12f42638566098a132c2b304c90a5e1588296852b0ac414a43e789060f9a1f2c48307c90f8e24183e284c30acc13043df89060f7a1f0c48307c1125e23f849688931204224444589021112221c4810885111e24084469a93102c6a44cd58906335267dc2b319f5358e26685909ac3065c07946b78f5a1ada360c6c10351357e01782c69abb12bc2c847478eda1d1a6adc163033135662c282c70dbe1e926abc0bd0be93556028805d066d354e02e84f505ed122623b84889a93042c6a4448d88ee12326a8c037059d353e241847f082d0976159810904b91eae3d687aa9a9b195432e86408beb00bc07285f5058d351e2bd8d469a97058405081989a93120c2d982e707c9351e06d83be9a8b1dac15d4d4388fe10440e68673092d0a6615882989a8306ac0da81449a7f06cc0e081449a7b03441e04d3b890611fc20d4d398902120c1dd44f389e613bc3374d378392051269ac0d1077d34ce30582989a63) (ReplayFast.packedGroup 6 0x10b404083449d973b2466684bd03aa333425e832d15e61b4c36f88f991f20b1a764c32d03d6008c014803111e60dbc46c4aa780462a9c1634ec78986008c0ea4ccd999a0882762c5150a2627ec7468ac69d870c8c167405180a23ab2760c8f3008a2992743c8f3060a2992370c6e10d422702553ce87065a2bcc18582ff154d3afe016802311bd3af62b783be8dbb188436e4ebb84fe27aa75cc5df0a193ade03d807d13d63a345354eb58b761432759c0250e2e1c3c34c867f00d209b463d4eb1897a13245404eaf819219e211dc2b10566033c11d4ead806a04f419880749d5703f470e85e58bca049a754c5510dc6088274dc0311d360762753c04500d13a962e2886c9d4700b408e8e269d4316ec3f1827b1449259e08c89669d3f003c00b80f49d3b18f42cb4e9b8d9a19fc70948eb83d623aa748ce9103a93a6615882b31d2f08d411984af002e079a546c2b105662a344ea8a0491f30bf418588f89d2b02241054e9383d623ca47cc1eb11f13a4618286d30dbe0b12747c6cb03ad3a361588e8b8a5e02541054e8989ba011428a81d50d961b4c36687190ee21a5c33f82df0ad2159c2b180690a06228c3a387789bdb37b42814e8783da0cb2742c3fb1195390625c8e409d070b7c25083ae9b8312f46e081d69d030fbc4684e418abe390258dc4c7163539fe34386d295e70acc524c4f500ba079a51eca3d14922bfc2e28af2949317242e38b1a947b28d451e85c3149126e6016811d13711b7626181d90dba1b6a70bc07d1c2e027a73ec6d503b11af636a81d283031af40c04e7b80fa39e63698e778d42027a73ac3c7117539ce25e8e7180620c1c7184e6f89ba0b62736c3d71cd7014c17a4e618106146c1a24e4780fa027a722c4d51c870c9c6a84e418b8616122c0c6d10f22160263ac05300e9278e2b7858e93bf0ac415989d981b615ec11d464b807a192a4eac5710469273e14f8852938301ec04f49bb8c2e165a4d8c27f11cb145463a46c58bc609ea196c32d03ee0cb472389b10566276425e86c5137600c40eb86d30da21b7c3c882c7060e0c2c4e788e5028609ec2dd85e31c92278a494c19519291b1619689290d8a0be44ec84bd065a0acc01181d70da61b3434b867f138216ec13d811913a9270617c850309ba27024eac069008a270618889c0903f06640bc881390260a8440f49c982f6039a4dcc0e519a2075a4b3c5bb04f51b1619686c5125307d447246c5865a0acc362827b13b212f472389b1036206e401181d70d961b4438c8791125216ec4b389c913b2196c33484d509a6278c2f489df0abe160472086210832123c4ea49678ad2259c26a8e4492cf06c40dc8929859e00f401d896712520dac4ea819b02f62062362c9d9065a046413c886d0d8a239401181d70da61ac472189e309aa164c2ca82cf0ade00f401d89c912ce24a405f80e102f205ec4dc863f13a9390e4ec827910da04642e189cf027e390a720c3c507ae27044dac30509ba011416f46c5828635444e784d50b86278a196c9b5065a1b144dd8e6110da39044ec81fd0b8a01cc4f18e6989aa3542720c1bf0362390403983290299399e0168e6581ca398e66881d89cc339842858e41899e06fc0d88e409cc3196c3348e5f8bd617c472dc7d703f91b161968119099200c40ec86d30d621b14721c9671c860392709c2fd09ba31ea362c0310992076436986df0d96053c19689b51c8e26c43628e131cbe278c2ef84cd10da16542ab856f1cb5397e1968e471362132401881d90d961b4c36f86d10d8a04f44728e130f22053c4da855f1ca20be417f89c11cbe16ec2c24e5f89d221b428684ab0abe396472dc9c9019209ac1154e5987ae34d2728c031058538fe27482f48d8b26d432d8669139e1b144f185ed0b8e21b2362c1bf03620534035806f00e6273c4da8e3f10da17244ec84cd0b2a12bc36282c69c7f06fc0d8814d0cb619a40fc85f08d8b273c0df8663037219a417d89c105ea0bcc1f183890ade034469e859701ee11a4223432d936a06fc15986690fc6394419686c50a16177c2828e59139e38fc4dd84c906120bec0ec88e513821b4c02982f50d620f8c72d8967006a397606880f49cb7390c72ac12101c938fe15987e30bbe273c2858e3f11ca234e09187dc8d8b0acc4da87e31ca20cb42dd8e471362196c33489d90be207f40eb86cb0da61b340a786b10cfe395436289668faf13543eac32b1aa11b1672180610566234c1588e5b0faa1f5c0708241016e054c3624e5b85620acc134883d045618042b180b70ee61a9272cc2b31caf20fc13487d89cab00d407a80171ca626ec03a82f9063e31ec26e89c09ca700d426a832b059d0cb632d8669003a008c01888e513761354167832d065617c2728c2b3136a1f8c32d86690bda17ac728801d0062192c4dd4e51936a278c15987e31c8e26c42af84c70b76393a723c2b1056608d41198df90ae202ec4b389e3005a131c0ec86d30da21ac43c880e51c8e04642dd827b0fc626d2727c1d90b0a1e443684e4d82e60aba725c32d1c7d39262af85849c8f0ac415982350aae15c4722c58513c5390e15882b3017602f411989b09c830b3c71f803d028938fe2678d509c7b15bc69e48a387ea228a71dc5fd0ee538e60d781b71bf538de15088489c6b1c243c24e33806238c667c82c0876f12bc17983b707cd))) (q (ReplayFast.packedGroup 6 0x37c0bd819b1e6310944194ce796322c746738b0706ee2a142638029059200a42638cf89e5f185c796c4731e5705cc04f4f2988fe120445f86590cce2bdc2f483ed1181339e58c8ce713fa3ca47908acb163a01f41b68a85098a0b2438b86a3013e05fc10a8a609e5300ac1b68a8499cf2c747908acb0052339c3678cd699cf146c03e869f0e56385c5718efd1346009c6734f279dfa268a792c4b107853c86790835d12b920e623f84811072230c22788c69e433c8c1ad8099043a00a41ad8b1909863c8c4fe807b1e4205cc67b809e9e433c8c79089fc9e471204242852f812a14bc1aa4f2186b62c6478e85150986347438a871104fa342429c8617055d3c7e2b882389e3b0d5c5424f1b8c2e11ca1e7c3cf079a1f0278ccefd15c53c5e241848505f20c241788053122d3c5626082c90e22342436d4f13890612046894f118906120424282ef05e212b400a83549e1f033c07a480f8a8e191a405cd3b15ed1f3e3e7880f1012114c405480f889e114440747fd88fe12043fe87ff089e1f32786c1eb04c53c2e18f8ef69e133c2c2408483116e11fc45c86610cb206cc0dd8b071e12113c45e88311e1a2b2c2128ae31a723bf42b7819b06ea1902786cb070906120445b847f1172113c4188f09117a06cc0dd835d055a067a785c44b090611fc78088b89e13120c240844d116d22f624188bc8e9b10043a6870e8f8702fc2ae87c29e0f3bec5714f05855a191a781cd7305793c062458d699ad2154a6b9cd730e093bfe23f848500d20be41cf47bf8a661efa77ec48309023be277dc56f1a713be606883bc9ab311fc2418d590b76106a49fc93f1aa624aa77bc05305e13bd6339846f119d3bce41c844d1065362e30a816f05351f4e24c82c68acf159c2fe822c8fa301746c547cf8f9e1f4c3e84ef184e6098a777c30709763b2a126c1e10b42093270bc07d1c2d3bb625183b09dd713a41794cf78d4233da774c609088105060bc8a0280f3031c03c86788267050409981c69dcf10842d584189dcb01f428983429dc71374182804505b931f61828c7c9dc3137c7024edf89ba0c142814edd823210621e2c55d017e1acc3ab81190d961b4439d8791075e16141e285bb0839387e2db8e1e997301f42898cb9068538461558e10965300a40118b289db708140b582949da703241168ed303b13b6669282c89daf00c426482c89da304f421047b185721ec42e640b9817223ac7684ed5898e157c0ec822b1da7053c3654ed1842e24d2475c4c911d53a4e34586fe9d2313240188cf89cc71b544f44a638e260b22501ce6301cd089e064822693d31324499c03103a910b631f82ae844f15a41d840b9844602e45268933006213240ec86d30dbe089c3ba8a62844f00c42648a0303b21b2c216822713d134462688596844f0cb415882b3108221341138e92817306c40dc80b9033234420efc32d0562077a688c819053e0ac442641df83be077436486790a1e01dc10540b9844602e44bf8223140a02f401688d5065a0ac4159820f13d609fc41e824903ba38bc365867900fe38224ddc23f04e125b608f806881730ac405c8971109a09fc4b640b9899200c415881b10372213414f82a103b2206443786d3033a11bc35886df10d603a405c82c69357178c2c9496d899200c44b6842d1d22269428784a9096207643678d091a2214e44dd89aa8f631c243d84ecf8f221e2a63ac03318e93b362e687b10e120af2764c2b1056620f414f88109d830c642864a7b823a0c2c2fa4223844629ec26484c7151929ee4758a7a9d5312bc255850c9d33132c2864e9585620acc4ea4a7b9d2a24d44bf821b150e29ec10b8a4c94f700b44ef8a7103b21b2c36986cf19921ac46848cd902fa29ec1b38a6b1d32083c4f54e998a2a14e41518cfc9a0f15746834e9585620acc6fc4e9383be08043b84e7d9cfa1e9a748c2b11d293a2619681db03f93336021806895e717142c24aa783b601840fe4a0b8026005c03a48eb8062342a292c6d30dbe0b22216c2b10a4a3a52196caa711d6008c2168ccd097a0cb45798e8914163a445024aa791d6008c2168ccd097a0db41b7835706d63a24510892d1422285c289807d03aa1b2c36986cf19961a846848aa69d133a641964e878a2a1a12475c32d1d3223aa70bc42506892a860bd89c091d710b4475832c91f30c2c163442d885a0dbc47c4a939cfa1e3a47ccea9085a3b2466684bd065a2bcc1ab836b03aa23e436586d30d9e24ec5498aa119961a84532cd0914c92a9e1a2809f08a21b6a47cc32d03d63aa47648ccd097a075447c88d90d9e342436986a10d96332c216836b06ae3b2466684bd121a23fc532c6db0a26385a47ccec9199a12f40ea86cd0cfe1b3c68486d30d2e1b2c38c84dd085a0dac1ab8ea9060a0114753850305be04641fa85bb078a11ec74488f915da2aec4fa86db041a189c52d48f9885a0c8c20e442d885a3b2466684bd065a2bcc47c806103aa1b2c36986cd0e321a5c36f867f154e235453289351d823a1c26e8ea71d6e0b7c28180fd0cf2031406487498d861d2445148f99d92333425e81d51d92333425e832d15e61b4c36f88f91d260cb2765c5c90a0510b6764832d1d963a4c666832d15e6299426e88d5013212f4182804503aa1b2c369871919961a5c16f8ea701fa0dd41ae8373150e29ac53d8e090a26) (q (ReplayFast.packedGroup 6 0x1cb406385651c151d2623a83c7079a2bf424684b70a261d9439987730aca37aa38ac07d1df62bc456f8b0d12222a9425b8513003e011426e83c705be1c8c38e87210e560d1436383a900191ad623f8481117e114c2a388c28d133bec04c81b3037626744c6819b06fa2642341c7d71e7205521bec42506fa26a425b85131c2e1cc4219c6d51a1d0df61be817f043225f21bec48110650da625e8d0e86cf1094113433d8ae20b56067823882bb00a40adc4bd19f104964e08de70ee9040e081847f090610cc45d410388fe120c0bb40e38206049454284d501c6268c01e82cf02b60c8c57b415b82ba2c1c07189a30206049454284d5007a0b3c77d8ae302b60f1c1888aaa82b7040c77d8ae3024a2a142418481116e109434440e38206049454284d501c6056c57b811f1c86245a0aec12506cd056e0928a850206038c08c847f09061f5c20d89170bc604745204125899200c41be81031df62b8c0718119058e1c5c36a8125017602fc4d180f50072338c4ae41258e2a0df434182c70e1a0cf43a48aab090612042428125114e22dc16b867902b601fc040836882b712042418755116d049638a837d058e1c343a48aab024a040c77d8ae30d5a0e8c16a41258e2a0df434180e3020611fc24181190836178c5208125134604741988916824b040c77d8ae3090a120c45280e301fa1c543a48aab07d211d406f815b008a049435a868b08520574583415b8e2a0df434182c70e1a0cf433c815b0f8d0da61b48aca8f8f121424188a50eab1f1c071474986fa0c5c341433d820611fc24180e30232106c2f18efb15c6120424288bf117222a41d283a305aa2aac6a9831f03f90b56240848505ae0b5433c877100ee0cf4287835515951c5638a847f10d51c5657b80e307de1ab624188668d07038c08c847f09061064447889307de2bda1bec0e3023211fc24182f919ce106457b410386fa040c1b78a8488670fbc462437d82062a144ae837d08662bdc46686830d130d5c56546838d060dac583468380fa0c5455580e3090612042128ae31a263bf450f89a3017a009c0bd812101ce29043568679009607bc4ee443381c6046423f8483065610621bec37d1596040c78e437d922e040c54280e302320df458381550865159e3a086828867038c57b88cd023e109478a415588fe120c0aa437d82060d9e1b58a8486cb120c24083bd1a72005c25786ea82ab0c8c20c410380622c7426282c90e261e440aa855d020616120aec43102ba2b2c791836506ce27f458c871512b90da679189fc8207038c58e81550aba1314164870d0e76040c05f83af0232202a081c0e3023211fc24181030b7634ec57b817787f62032081c9a3163a05542ae8103098a0b2438987910e2e1a8c07181190afe05dc58383691632188c6b08a6086d3268c58380e302320da40b980f286d30df41b2895d1c8e2b2a0bbc481090a1094228862115962c641b4852306aa257403b809e82ab040c58e84c505921c4c3c8870d029e1c5c071848308ea12045718d13143e3c9c2af85a5098a1a2405e858702aa159c1158451086603ec3aa4103963a131416487130f221c5c2d2870d029e038c241848110f22b8c6898a1f0abe331c5838efd13461a2405e858502ee08ac08184530b0d040e23f848308ea120446581030e911afe3a286be919b038c32c847f0906199c2408af70bd23a1474088cc9d0b11fc24184811d09331e58e87130f221c5c2d284c5198e185c7834e8587ea3a12783c4830902344c50f847f1dfa11cc4d181730d11331e58e84830902344c50f855f01c6046423f857f0b7622dc20d8f28901716ec1fa880a90f32c7426282c90e1a1cec2ae83b1017e031c07183ab01fa046432c847f08ea199c24088bf1e520fbc69d85eb04ce049c34586b481c73c8456588790a263c1c5428f09160e3cfc5718425198e038c58e855d0762002c00283451e831c9c3ba4cc78a261cfc3a0872b0e260d14001877481c7038c4d18f07150a3c245838f3f15c63c84565842510f2130428980310eea1c343888ccb0e7634241a282270106287c4fe8571019e08e41478cc714c1038e7838a851e122c1c79f8ae31e422b2c21288790a2600bc05f87750e1a1c5c66585a51c2e0d14071895d010605f44fe821314c13cfe43c8f07150a120c2408d13143e3bf44d1802f017a1dd438b85a501c93c2623f84811e1211cc0b98f07150a0dcc4ae802b1e422b2c03e88790eea3c6638b86a3013d3c261b98f0912b93c5678c89a29e13185c7838a8500563c845658f1510f13c1e1b58f0915c63c1c58e88790a663c8456586610cb212045838f3d8c82109479dc62111853c2677e87dd0382120c0d98481077a34e400984ab059e0c9c19181469e0f3c1c26a87dd1e122bdc3ea8f371e7334fc2f183231a9d3cde26a8f35807a3b0a784c4d50fba3c240e081b307d20f1c5558315028e00f478bc311059d0c5624184850629339e78b82fb155521e643c895d06ea2c6243ccb191e422b2c3ee81c10906199c240848519ce13441b88b0706da2a140158efb15c6109479989a31e6a04fc09e8a41122e3cdc17f8aab1aa627741318ca510f208fc50f4f379df62b8c24082c311221c3420a873b1c2a089c50f4f35890211fc45f8f090cb2199c57b83ed118217c41338f02862b014c18a82f09e6702640d981bb0902) (ReplayFast.packedGroup 6 0xd0c28e84750e1e19fc281859d018503164c381b303760264080819906d6260c07180c511c60e9402982dd0dd626b425384af0c7e165a062c02b0976121424189871aa625ac03e851d08ea010c18580c5058e26b4386870f1df632cc66586790cfe26440f0834501fe03242818eb30a2e0932080c10106d6260a080c0e30202265c03e84bb00560c1c163870d19960d14289822713510b760718997060e121424189871aa625ac28e865908ea199c240857d018a170c2f488e306362282113c99701c6196423f8667090211cc31d89ad0bd2170c4604101890a120c4c38d5312d601f428e847f08ea12041d288e3003e0dac4c1830b018a12ec16389ad0e1a332c23983450c760e8a062c4b90086007c03e830b058e1c343878cb3199619fc0f083450682140c2d0851701871ddc1c3400d8132038c24181b3037611d424280c3001a26744c6819b135a01f425c8227130600ac164870d0e2e1c3c6598ccb0d3219fc1de83e90a3a0b741a28517018a261c6a983a512d6238c021830b0cf231ec03481e101fe16f42e286bb024d03164d6899d130612e401582c90e1a332c03e8099036606ec0cd83e905ba0d0428e87190906120417e8101018a0b7c44c80450662238a062c2fd097200ac164870d05ae031433c4101933a02640d981bb03360df2062c1010a3a12e401582c90e1e19fc2418475090226446898975018a0cec2cf8c7a86771afc1e942dd8a3a12e401582c90e261e443868719090611d424084250856264468989750abe39242de877106761de43a3861b07a20f4c17e804905b9186e23f8483090a22bc227882c8a3b120c24284df09ba25ac6a98986877b26b44ce80e30cb211fc33383bc844f26b4071865908fe199c11383bd932e17a42e186c9118a113c41b42278972089c4c8855d064614744c384dd07791476241848505de13641dec61b06da0e8e28989a8844f120c2408d39077a12ac0098ec2801b030c00683a3044e14743a444298cb211fc24186671a9e10a420c47498cb2199c2f486610cb211fc24088c1118a1134464836d0c81089e00680c307461d2477e851d08fe120c2408755044e2c023aac0e30cc2196424085c315b610941b686411e762bf23a4c0e315ae1d543a485c50b8628c455f877d827e34ea3aac6590cce14742f4474981c61d2428e8abe8e933bf455c8749112a0c341808903062a2a5a3a4c483062239d454b472f8906121426f84dd138e354c54b47158b76384a35dc6bb0f090e9624184851e150e8e061800d0e2a0e8c1d243d59b4a02da1d2cefd01c629bc5488a75097215741ea8567074a186e6dd8e168acf120c24284df09ba136e4df8d5314d10e9623a80e30b7a0e921eaca911dfa29d42ae80e309720fa423a856707aa127c289851b151627bc26d877d0f41136e2bf8625042a29421eac4250aba12e470b872d0e5e1e443a086c70afe0eac1d884db09ba186c08083d48acf3bf453a842501c601f432c866705f21b242f5874914d20c1447b81ef137e012c3aa8a090052159a3aac035027e02640d981bb019e03bc0cf82a704ea08ca3a4cefd14ea01f4241848505de0bc4257803f00a623dc00f8567141209d42cc456786ce03242b34715801a030c07186590cce17a41d18a6f152229e42e186c9084a3bf453a46c9890223021d1c3a301c51ad636a81d68d1311fc242839e8c53120c24289d31aa62a7a1d2c51b0a2e1e14374821e844f2bac21288bf07da22da0aec483090a27946a98ab2801b030c0148b131dfa2b7c2ae80e3079612e4562807d013219642418667090205741bf8b0d0a2614742f48af10b8622ec46083a5078e1b24113800c8a3b1964333832302aa353c214c13f0bd505760ae836d14fd057625c815c8797120c24284df09ba0f264eb8d531549089e1138aa48187038c34483c9018629fc1d1c02b097605760ae82c8844f00fc24184851aa60bc44eb831b00862442063c47f090604f41988418818702641bf822700fa3bec061842514ea12ec01582c90e2e1a8c04f817302fe114452c863d1071030e113807d1df6030c53a84bb00560b2438b86a30746027a061c09906fe089c0d981bb0902030c063819f14a205fc41940c78902120c45b8485114e134403e863d0b2e00a4257857114120d9c0648743001a00fc16b86eb14d1030e240809906fe14cc113857d036606ec23a84bb00560b24386871319961cec3ae8e170946145c1d880c3018e0e8c419845b033e0a7431481a90f750e8e04c86b506fd089e77d8ab914de12ec01582c90e1a1cec38a8ad109a20e8c1138a130ae2151c2cb43a3958a3bec55c8ad1005612ec164870d08fe120c2428429084e1d2445c88a907460e941e58abf0eaa2a5c26e82d70ee219e403d83850e6e14723aac47f0906121418b82f11126014c1858902879711fc24288a9090622e423a83cb078e37bc1c14749958a113439ac54710dd1c5604c853306fd0f2677d80e30cc2196423f84830902135401e82cf05f20db4191832706220f2455c8abf158a2a5c1e388b9116e113422788bd1e0a20c21e4cefb0e2a0f245748adb120e2a6c25b801f008a137439a871d0e920b7a39ac72b0e691d26349877f1dfe0fd428147358d3e29921e4c07d08fe120c23a8481090a109445f88a7116e1d245588a9f070e144c1e583c90e721cd470b86c30ca2)))) (q (q (ReplayFast.packedGroup 6 0x2fc05e83c30eaa15ec120415d938613f43bb8023097a0764366867f0da21e4436986df08fe120c4dc8e650d92046437582f9083e16ec2f1815d07961612375c0c508fe120c1638503137e16ec189841e8acf008c0eb451d89fa1ddc18685670a3a1b222b3c4bd13720024751451d89fa1ddc01181e9138611fc24281d70da61b7c3b689bf06220e7a27ec4fd0efd0f0e2418481017602fc1e1875489fb0c6c2de43cb890612042ae855f0eaa344c12043b1817e3952120c483090a1baa081c0df0d05031626e84df09b2090431480c50ace0ec44e181e902050ec6241848506260bba062c3cb005e126408184dd09be090431483b102ba178c71884dd09be09043148103061603143bb43b1879600bc24c83b08797137426f82410c52040c24c84f901fe17fc018815d076338c424c84a109fa393a120c47f0906090443583ef10cd090612083b109be13743bb830d093213e401181d90da61ac434b806900120f2c006836f0d8d0ec608184dd09be0ec21e5c02d01c90ec618a81ef138509062b384991ce1040e26f84dd0f421d5436484f90a3a03fc00686c70072090431485c90cce19642f88499094239c42b383630e5e040c0ae876b0f3e1e9c39d86d503b200141d8842506f20f2a081c1c1036613541678103100201cc0a647a189f2147477e80fe8dd7283c6a989b28a3b07040d9824101be052426e84df0c521b24090866709f219642f885c91001090626f84dd0d9212641208f130a3a1ddc37580df1a7e1d543d081550acd1e8605f8a7a8eab120c24289cd1aa62a6a375c6eb09be1374364851d0eee090424c86610cb213e400680ff0d8e1d540678ca50072008c08c823d01ee07640c981950da21bdc13885bb0b26149432346eb89be1374364851d0eee12640ae802303b21b443c8876a8a3b1e84375851d005a126423f848309f20cac2b387bf0da61b7c16382f908311efe016849903b11eee23f848308311e861208f1309ba0e9454d86eb0a3a00b405f849909f2046407286af0e260cac16485668ed712642508af286570cac32c86670fae17ac6a746eb827a1d52120c76b0a3a00b43b5851d09be1374364849909b2120c24281d90da61a5c1208d53074a239c08e86ea8483137c26e86c90932076436986b10d96053c3b5851d094211d450780bd045a08ac12087a10eee04740708153053e3a4c15d47a189be13743bfc1eb13851dae0e0866704c2137c26e849909b213e406f800d0d8e1d5408c813d0eee008c0ec86d30d2e1bac4e1877f06161daa3bfc069007e079a375c483090a0bbc37582f9007e01a23bbc483090a23f46a988e68eab137c26e84f901be0034363847f09061d5420c87770062008c2b383131ca623f23bbc2f90932076436986df0fa61dae1b785668eab13e432c847f0906199c3a4c5eb08351b262418485145a354c4db46c78906121449f46bf8046010c71346bb807203d234cc4d11d3917fe2f1877c8b7b120c2428ef68a4b00343df40ff801a038c4938525135212f407f837b1c66260a07fc0ff06f6260a292c0e3001a249c29280ff0bfd149635d85bd135a1494071851d097a1b1c36f86990582260a34cc00d06de249a2dec00d124e038c2de80ff0d3213544c145bd8d76038c25e85bd09aa260c018815b058d1aee2898515131a3c8c4b7469985f203fc4c1861b80760b3a2dec00d124e038c2de85ff86de260a2dec4bd0a3a00c4163870d0ee2155c387867f18f616ec2ca4525890612042ae855f1322344c4ba451786020bf453c442b82fe027a1e8cde318f50ea6310857e8747007c3d443658aba1612006c00d01c60d941d189a9097a0ea401481d50da61b7c163835715150ef600c80ee87530be47888ab1060a0c0448e80c715f903fe07f82fd130d0e8e1d1802901c612f41d48cf713810ea600683a30a2a00a407184bd08fe1204242835906ae0ea429c837d0da61b7c1cf82f9058e29fc2288453117d0ea601484bd15250e8e00683651e46038c1ab89ff005212f44f7852506f90d961ad800c867711fc2408f2c85bb033c077422799963b92061c3c71459003600680c3044e0b7407184b700520d9403e8513074611fc24086d30d9e1a8419d43a381c60b741bec029096e07521b2c02901c60b7425b81d50da61b7c68e836b14dd0cee684809f0a7205cc78d42dd8052038c0ad82dd123a2b440718e8f067601f425e867903aa02ec36986a106ca00f447c8a8a86cb3cac07b42dd81c63a3c659814f06ca038c0e0866703ea07ac523826313c20b7465284df03c208fc51143659dfa2ba40e08667001207d452381eb04c6278416e8ca5144615a411f822a8677120c242804500862ac46a989e085bb291c07186590cce2c8c2f58ea4849b0c2c759422786e200320a1c307058d040615e876b0911030e006898d01860dac4c1802b01c612ec17e82c706e226a403e87111a1211fc240810102e611cc30b86da8203260c01580e309760bf478c82c6818b11fc24183310286107a061c98d001a038c4c380c50186260c08083771351040624284831aa625ac18a88e30086007c1b2899100fa147425b851319de19e41d48770818700344c683711352144c006898d018a261c071851d005612ec16486df0d8e17fc06180ff8906121417c830b05e2014c47140c38a3a00ac25d82c90dbe1b1c3868ccb00fa) (q (ReplayFast.packedGroup 6 0xc3459d49cd98860c245a249c798b630fc1858b4093870fd444748a191420fcc1fe88ba9143228440049bf8a52082a448c44f112126a627682ee900f129c4d44805900e20124dccc7919120c145ab4231822208c24d4c4a90a9919ae336865f0cd6195c4d449b7810e02140e349b3801e004405849af80ae0bca4d6c2d3070d26a627981e693470fb43fd447388e623124cbc5c51915264639b87068b9b12bc258854c8b4303ec2d085cc931b167c71a4987862e0f9a4bec59f1c75152e272850c8677152c19d4975807203c2089c3e307be044c179496f8af612ca4b5c50b0be125762b78594929705940cd49458162071a49fc465088d245e1f2891707bd17962348d8c8b9b17942e6492b8032005c0584927822a099248bc10f0781240e5da8bb905fa2efa33ec67b0cf90efe223844102d20efa41ccc6b107123e6171854c91cf18643b9455b8ab61dc2471c4e305c123360b781670781230e08a8262918310142f848bd8556191a148c0d7052122de672834491430fc43fd489d809e0f9a44cc4650c8121e62d08e348b9f16842e78dce908b103c208827a90732d645a78b4a87b3016c1ec82f485230a4411c483388e622723fec0110ff920c620386f0905b032c07742b99b7a0ae2406c5e30841202e19080531dd51eae68082c48f2b1eac3ca47fd802a01d23e9c05305e51f36073800b013d1f1e2b48ed28f7f0fd475547a18a4e21123cfc07b08550ea625f83a8828300a40a0477f80b2326a28ec4e50a391dde01681d881d312ec074476b89be3bba3aac4c10db511ce1fd8e1a82230444239474982123bc2397c03116511c862038e2c85170a8c14547158c163862387c1cb1bb51bae2328d888d8f07346d646ad890232a2341c07d00c619e2314c0cb01ed16462db8df68acb0594222456180b60bc22a4c1b5035a066a1dbc017021e0eda292c52706a9147628f84cb096513f627682f289b7015c0e3447383c6098a217c8c7112e0fe440144259b8608e21e7c7070e0a1aa439b87971b2e02da19dc5490965084e657848a83df195c32f864082ab19c42f441038abe08aa074c2fd1abd00fe01f81031df60554074895115b60dac27c800d15e23ccc1ab8abe81d3040c77d80e903de0dac56f41ef82ba050e1e386ac81d305740aa810309f203a41e3844b090606cc0dd81431062066c06f800d042610941ab894482870f1c23f84830426113c45c40e98896055477d803f028606cc0dd84f91296003406f819b067603a409081ef146503a60aa84f91df6252c006817b004e03a435786d106d10cee06f81c10366051c483811f0ff9084e2418481078e22da0aac36f0207040c0f58142820700fc0ae82d109f20cdc34440c7911e0fbc4494081817e399a01fc4f902aa040c01f8a8b0a4a040c0aa803f151612f477d8a75017e00b404089390282294431e80c7042509062b88590842700b450140c788fe12040b9817b08e629fa040c155020600fc1ba8a8a807f055408184bd1df629d40ae8081017e00b40ea86cb018e27bc109893906ba29bc0418679007e011447b803306623434732421382aa040c0ae84bd0102031c4f7802d1df629d40ea86cb017e11fc241807b0cf2011447b83311dba3992063c02d1df629d40ea86cf1a121b4c35086b10d961cec66580bf1e4629bc28980c71272090403e853914fe185c19d40c7805a3bec53a80bf04262944073817d06e629fa040c4bd1df629d427c800d01fe24e41ae80c714de23dc01181d7008a0c1428980c508ea1b2c36987190ee20b7c2b283a70d0e02041e741038206135427c8f3501fd0cae779883482ab057417e84bb1c65050e0a189d309f2055407f800d12563bf44e684bd02ba10bc4f2832b0aba046426d89bf05fa00c46ac44db93ca3bf44e686610cb212041b1837906f6271c4eb8f3d13c110be25e815d085e26fc17e8e32885f13e40aa814313a603fc2ff8e5a8657050c4e984f902aa03fc25e815d13ca10bc4db85c51d3626fc19581fc885f04fc3ee415582ba13f40aa89bf09760bf42fa815d02aa26fc17e803109760b1c387867f0286274c08c87151a7509062128eed1c2d055606f814313a61a0c0a189d30cb211fc241866709f20554191841704f217aa0a1c15d038206cc27c83e90602050c21789bf0a3a037c26d88e7028e090228ec00d0c5110be01884bb028605741808483058e1c4c3c8842f139a0f1c44744fd8906120405f80bd139a344c4d9443180020b1a0a1c51d137e12ec27e89c702ba0c042418481028624ac1b989d705821c4c3c8842f139a0f1c21288b6885f120c2408430828714744df84bb02ba13e427e89c70602031424184750902003401381430e1a1c4c38c873b0f2210bc4e684319a263bec4d98e4113c910be05f83c7116e0b7c1d78431085e01242b087c08a3b1474314c36f125514761f481c1036606ec27c8099001a037c1b589d703360c9c0bd88e7028e047c3e644fd86b213e41ae892b001a275c79189af02ba0c041ab89bf097600bc163835d0e2e24ac3518aa089b700dc0ae830107d2196433384f91b6217a444a89e50b86274a1e5c7210da50f0e32c847f0906199c69f87488483047c3f5415d82ba13e400686c707860dbc12043c389fa1ddc0adc02302b61db2120c483090a136a0aec2410a3a18a427e8777137205740f486c88483) (ReplayFast.packedGroup 6 0x130c1b68b0c8093255c03e82ab1222198453f8315154a00a40ea899d13ae2c4c6cb802903aa1b443c886d30d621b2c39d8cc900fa11fc23a84851b221a1c0a08e6701ce161c5df804b0092297c0ba868b0d8206a43b286fb0dde1ed41278ed514320a2c7898cfd15be27e41d7828f05ae21fa4ebc6d3062a2a944ce8d910d0e012c4eb8af2933b392c006466192ae0f2601484c91a150aae4ab802905562c4c26383c9158a075436986df06ae29fc6cd82c687930aac58984c712ae01f41e4802908fe12140ea8da50d9629fc33c8d911b4e0032155c2ab0793120c2428043008a0f22155c9570cc206ec65d8ac51e4627e403d8da514fe135477d8adf1b5a02ec6c880c90556267265dc95700fa369453f8dad1b2232ea155ca19007a0cf42b880f705360aac2cb4dad805211fc24286870da6159c0718da7864a0e7a65dc4d512ae2674006803d197536962648d9b1c65275e0f989d69b370be4241848506160bfc07183b515492a5e2638e7d152d364605f80bd1b21365e2af855d1b2328647898ade9b1312f42b38dbf1dbd35e60e68148876b13a4177416d82da0ed255cc10b0392051a30acab908ad146e306851b088d0d4e30684b306a6111a2b2c56d0ade15920b7c16f0c2a0a626b7c7bd0e120aea6b5c4e91cd5146e268851a876b05a400d4113876a16bc08943fd84da0ff26b0c16f1b35184623c8477117d183630686110965357e2638625152d22ce20488b29ab300f41674d4588fa11e445343bd80220ef269cc4e70b5e12ca699c47d08ee22a2001c47d08f2000a3a9cce702f61cb43ae84568a471b543a9451b8a4612ca1a3c71b19ed0c7e18f8e6c810711f423c80830a360d1a171c47d08f211ec23b88cb05c622c2692c1eb1379346e10c8a4e995333e465484549a271b546b24d0d806a04f403a40038e3a1c64395870d0682000c1634ce788fa11e46734d0788f211ec2ae83aa9a0307e447a445588f211dc310845499f311f423c8513067d33de23e847b1cdd33be3a7840099cf01f41a04ce39a4a331a668c17b08ad331e23c847b017e0eb2657c3411953332c3ac4c9b81a2006a64bc04505b501fe664807f0406055c33c4b0188e22c02647c5130689322e36a8566849b137c021870d049a32cc7024c7f8b16163419d45cf856616b433743fd87fa173a5cbc05d18fd2e4e64b81e6971f2e3c5c982fd172d31fe27a82f298f716cc1f24c6b90da0ff43ee4bbf898e393a2b9c5770ae619ba5dcc5af0cde15dc1f34a398ada15ac3374a35947228d40e34bb58b52169c25947b9816e1ee42a94b5984d21adc6e749ff8a7a27fa5abc2771b1d2d3e6bc80b6969719c43204b458b560f92583c03b135f133c1674917894e12ac08989170782005c179488d89e219ba42ccd1b0335212626982ce906319d420984968bf7129c16743a3839611b405585fb111a37fc1ce8399092e19d477a81191092067c14e8831135e225c42c83a2935f17ec0e5846d0156223477a84970cea0e641ce8dff109220c44becb4510d920c60e5846d073a0e6424b865b0ca6195466288311a3e26bc02b84af016237d469e487984e6327a424c88d036a05944be814d04ce09cc424886d10b71404781484990da217c424885b107e0af42fe847910f125f60b0806b1b5d22360cd8549160e346a2fdc0ab08da072c2fd86731c220ab42a38647033e181c0b08dc890b338dc42c45fb8822101c20980ab023211b40e583991bfe17ec14e8b4f12fa2d2c1d1c88d1b2a364c15d85370e0e1c1435487370f2e02dc1c383a30aa525f6209840708222d3c5a288598576212442c897d0dfd17ee208840708261c3c2fd8b4f90da219442f89ad10e117ee2fd886c969722ac4c6c3cf057517ee5a28e3710b6216415d84790bf62632371c2210dc6270a5a2c86110ce26b62808553135a1e6a594cd790169172e28085ca964704240a24b1d805a076466880e0935b1cdc4d64b19895e1432583c1f50291172e2e5855296030ab457bc5470c912bce01f80e295e313240404aeb80862ba673f81d08f2b323c1828c7e8b971e542e54ae3897e341a3bfc0d30efd13be29484ee876f16bc1db45e58c121792461c5b711852b6e1558d328d07007c341489d80a6227256bcd69091913f61c784fc95a3369c6b249a382ee268c4624acb912622541f6888e957f294461f44e589ca153235cc4d31aa104a609486b905692ae63ad8710956335ac2a84aab9b220af2277c4ef0a992736276838f0a99271e4e689c68beb02fc2fa4aa18abe161a54bc55d0b0d2a4e082814c93fb00bc3db457b8af627f2542c4c303b126a645089a894f735cc15d4a65865e07f2530c40b19e1168613685a094b312342808d68938714042a949a98fd6270c44a48338cca13b408989a888e720cc23987fe94a313247194a4787ca2012520cdbd057928c66a2848c934722ec1f788009107137c6e0454f8a9e35bc15d417782ee268c3ff482391060a8415288229107220c14f883a9447134412048f989da23e250fc1b5037a025c0824a138f66387a507c04b03c11ed61fd87b4940706b424b45a58b4a1e0a403c5cd100e16524ffc543096527f606d83c093cb118432048e38096238a4f0c03300e911ce08c883308e60ff444949dd840a025a078c0d101e11d8e13f876292fb11ec4be49d38fc617ca4e6c9cd060e))) (q (ReplayFast.packedGroup 6 0xf1626383c4846316c41184a8184de0fec5204a7f8ce636da538c2bb19fe08821e7c3cf1b651e8e312841c8bfb17f43d14a6b85a61ccc1c34a5f87ae1f4252dc5d30bb619ba52cc4df097a140a526c1bd015a02bc0a6828f0291289643782a510311ade1e782bc824f1adc0934a19898a0b1a4a2c413128928561828c0a94272ccc17e8b36941f0bfc1858c18928b11ac4a24a05872a0e7a4fcc0b71b46088237ac6f50d9925ae33a840f12d527d60ed822093d716b413147ab804a1eaa2fcc5f90bee12924eece1f082d1d9e32e86448c5b18b43b384888cfb19f4034415982b234524ebc675092d08b62b4822c939f07240cc89b1836a05220c0c18105751bb601884c91db20d9a13fc5ad04bd08b6064827f045a1bb467e499d82c60a524c9c6d30dbe33aa1d9c47b08f20eca4bfc5bb1375255e014807d1b69207e26185131749204e409881e929b085c1bf494b94a231ca126c24d0ed9251633a8da0858b130416249359a060b1a3d5c7ab00d124ce32e86530bd9138e2718a0e924f17ac488c65d0c8523ce20c8ee707cd23561fb8a5890630734418487f8bbe375a429cf1f0f66035c07c483d83923792409c2a51025207e4e78812901f07244a544e18cde10ec27047c7854e356a2dbc26309e216dc73547b582d62772316c2a10c591bee33884190be11bbe04983548a3f147c290866e8dcb26dc4a2451989a21462370c5450a7e12ca360c6710be11af62b783c08d67199432b85f08d1b162c2c684b28d1713c42d582f68d0f16ac1f142c189820b02330c0a1077919463d98cfa8c77042c2d5840d07c518962db89268c470c2c1e8c3d10ed9179637088e48b7b137c76543a7808a1c6433c83a71369161e69785028ac70e245cb44e18ae60f0223accef0e3d11161c482f286f716b45ab4361853e0aea18ac2691555077e29c8cb719f906765098cfa817302e452d81df033a00a41b089f500f639e418a8d6515f10d8605c820d14b50c5605c8474833b02e452d84e10172296c0ce81df842e25320cec4c3056202e452d8173055e067430b8d84833b0ac428a851313ea3a2c55d40b991d6011c0d881b9053a02e44c9819d03be05e40be894d06f22bb20cec19d06f206620efc315053a198c32d81b103be125c323881d0a6635b20efc31503be02e44c9829d11d6011c15883790c76253457c8027043a359474586d315761a8472343158172264c14e88eb008e0ac40d881b906c20de418a43618172264c14e82b1036206e4576819d02fa204a0efc0b913260ac41598aff005a131c1bd81d90d961b4436a879106c22be43118ae310a6211c56c89df142a02f42af827f03bd0d861bd856306c10dee331829d0cb6190c32288eb06ee011a1b0c0b913260a7415881b103720c5640f894c844b02ac0cf40b985620acc6fc8a1511d6011c05c822515da0ddc1bc835f15f2253455d84c300520c52112c8eb008e02e426a829d0cc606c40dc844b044a165c437856f0c4e2b642228af906f60d844a6819f157605fc7984225853a198c32d880e81730a74331865b15fe02e457686450c4a21ba05cc8eb008e161c56c80d115fe131c15882b31bf228542af829d0cc6196c1bb892915f2190c4a6862310a600a466b80b9108e089436586d503bf077c4fa458795fe0a7447580470cc6196c2c38aed06ee2be4321862310dd161e6af84c70d7a1e9a2b1c8eb06f6011a215c07d085514662b7859689c3086457c44758432296a234c4c112650d1615882ae817302e44d8431580fa144c6b28d850d961b4c66586a1068a027c21182a31c7a1f1c56c42d789063712155c4c919d50a3e01a8c9a851b03ec361428b853e0aec0a9828c85130d3c1df4287894e12bc2cb428182ca11a4674821b033d092e2d685f0849315ec70f422b83ea3c32111c4bd03a5080628285090965077626484bd1825055e2d68260818314546b286cb1992080c0a784c30a2a0a1c144855f047e08ac00480c10d1a1f02023c32d11aa0ac41598223008e20f411f824b0492077451281f703ea3ac447981d300460af470786cb0e0e1bfc0d487730a3201fa05cccc90d963592023c223017224d401480468173083c10b828a808f088c158804704fe27ac7458211041e29ac54389350a26130c6b28eb71b0a1b4c1518e76808f02e419688d50446011c5128a4d042e24d475b828e81730cb446a8223008e289405c822902ae29341068217043227ac49a8a870402130c6b286cb0ee2137c0fb8a8082af088c0648a710566089433182b10cb60a7413f82a11d9227ac4238e8b0422179471e8642808f08fc0e886cb1966053c023822b0012055c06081e103521b0c27087070f0a0a0415d4047894218042b181e10ca21dcc3c2804705ad02e6111832d11aa25fc05c80bd1d6e0aac512823f1c5e1b2c33c814f008e08ac30085630ee619443c282d78dfe1b9436182bb0506087a155c0b91d6e088c4bf80bd051f0a3c196422385620acc5028a8d13b2088c6fc823514e200a44bf85570d6604647508bbe851f2bac0fa88f285173aec526424f8712202a0bac02702f2027a0a0c0cb006a18a407a818919bd039e28a85388093039c53f836f0091039e0738da51221039e264803101ce038c0ea86d30dbe0b1c17c82fd0b7a2a92073c47f090a0ccc1cf40498cc229fc0248357158901263308a7f0092) (q (ReplayFast.packedGroup 6 0x145c06189a300e62b2a061ccef14f2038c28b80c50b762c4a024ccef01862bfc00680270091030e03e807b177d012677d8cef14ea02fc01f83a514d22bfc579804b01c619e43658a86807f071402482f9018603fc01f802304ce196423f84830cce105c20c85bb0bd634fc60c8efd0c962acc26381d90da21e442c28a090aba0bfc54d404994a203fc0118aed009211fc2408cef1522131c0ec86d30d420dcc1b8835912722a2c53783c300fa3cba061caed0092030c1948a5102b903fe07f8cef03660ca45288a7883672bb40248373007e06cc67780df15fe2cdc0068938836703fc01f826715da01240e081b3028a0ddc1b5833486ef11fc24182f908320ca219aca5101fe00fc1338a7913060cd408e868081ff0fa406140e590060a843f3403f81ca00fc0e280ff06ee056c071437795f2008c2dd85e701c603141858dc081ff071401180e5007e0f241e880e301fe03142ff813f1a760ddc21443d18bce23f43be898287930ec4072803f038a0f24576837100910f26576804907920dac49c43c995da01241e4836b15150f26011847f0906359436986b10d420f240b9809f0016038408c8067083616ec2f380e3018a37021e4caed00920dac576804908fe120478d83c39aca1b3c68484c301ce361c4f785131e4629ba0e2caed009207141d883c911b90ec6576837300910dde17c85bb1b81039607283291216008c576804906ee13241b98371058e25445688afc86ef2bb40ae80488653242c57680490762038c185815d86d629e2072c03f15da0124061815d01ca07161b588f682bb057449083290b7617840718af3018a29646e0878300621b541bb88f682bb07040d981c5028e05721d8ccef153d0716263857d1dfa241c2ae81c50b0a1e9c36a837711ee03941d8437795da01241bc837711ba359448e43b191ee00c467f40e5857e0bec44640c381ca030c194c86d038b11fc24181bb90d60fb443340c38a16030a0aec47f090621ac43383ef0fb9030e2dd80c301c603140118dc081cb215c061caed00920c0c1b5888c807f07140e0865908fe120c0d981bb0cce23bc28380df028a00fc17c87bb146a201418185f1196e28b201fc1b30382141c06f814511de071424181bb007e1eec51a83b116ae3bec34087ed146632dc061403f8366070428380df028a23bc0e28483037612040728b57146a0c8c514803f066a292c69d85bb02b900fe06f80e3007e0f0a072c023038a07040d981bb07a228a42c386950cf61abc366856701c60ca451a85a5146602fc07245a58cb211fc24186671df62c322c3c023199a3a9c36443d1899217d45198efb1e26292c1e88a008a0f23bc0e281c108fe120c0d981bb0a0e28d42c384170ed61694514468181c62bcc34085668ed725e457680490c960de400689308b4b0be4528458792f23bf451980230b76161c2ef8c190c96292c5168a290aba0bfc3db458780462bb402480e3001a03144988dc106f20c2c51445078382196423f84830366199c1f4814d134617c46778a29153e29421e8c4c51aad0ec60e281c10cb211fc24181b30376199c2f68ce8849b141c259415d93fa155c2ae83bb146500fe0d981c1028a00fc0628efb08fe120c01784bb02ba0ec420c841b05f2161a0aec4bb036607040a280c509f211fc241830b02ba093420d85bb07a109360e281c1036606ec1268a34876300bc477890712161dac2d283b0953f0be465b8a9e997f12bc2ca4a9f997e223454f4cff91ee1edc49048fd88fe120c2f38329082d223617c851701c632dc47e830914d1145e17c83070a2d1a063408ccc8b0f16ec696415d81c60c341f4815d018a070423f8483036603fc0a3888d02ee161a666c023199933f60078df099df2bb41b580489567248454882ff156533a64028a3499bb08fc2714cbf997e242c17f8a78997f0c0c17d88f699773c941aa4cb7890612141da45178a2e120c2428a7914d20c3477b88f69937344c3914c198906121418e83b49543131c5504bbf94de3c8c4f74ba5897633725abc11f024223ba59bc0e3049a2bca576caed08fe12044358869089e2062589c02d1b810cd60e081b30bbe34ec6a7833502890fc61f888b8961b17b44d14aff8bbe2be61978d4e95db12044348af910de0ab45764af988fe11344354aed889606cc0dd822482bb010c022815c8f0f1e1c43a478d808a1e32504c55d0abe29d47898a0892cf11b4710489981560682439c53b0a822ed23c6c3c7023e02fc200874b0e321cec74143df87be043c1f04787903a114443945bf8e0a1e5c6ce85510b7e154a39cc60911311a762d585ec8cff159c01186cb0da61b3465986970cfe3b8411e8966851b11dc39c87330dd21aac3b28793043e088405b80b5091a15442a98043003e145425b830d0a721e1c3c68cc919661a5c35088e51dc201a44e08153051918767308ccb197d16fe29b84770e0e1bfc36b86a919e6123424580b7016a087c110861d003e0c3403d84df0ee616fc34e49678a06259c0344ae9817a2ba2575c105028d2b8e266859689b7016c26d4adf839235040cc40af815e006a1efc3df0b2216bc11b4ad9833a2e5c4614ac58cca195c2f54abb9a62270a4b6c2ad03412236010896c89db13b4446468589461a121d4ce871d9e0ea2089c4af022524fe304893e954b00a466b4a8d898a33aa543c4bd0eed) (ReplayFast.packedGroup 6 0x36ba242c4850af501260248aca890b362c3d942e78a7e0b9c47c83350dc10fc632e86650cd20b5a024c04907e110e621c89d8832335dc110418b8322062c2424bdd94622172509ca1315bd11263068448979f065c6a64bbf90da09ac4214bb990da09ac4204b9d811a04e2591c1cd1645190e6768642807f003407f803f015a006a5c9c00d01fe023400d4a158b62363a509c0a70142041469b44f3811a13ca41fc86d04d620fa460c5ab11811a2e178868b1181283e50a8a0f1425296e52d8b351726303a07ac017016203d2172c2e505d610625c9c2ff182d2d6e44a826f0fd528566098a1516612d5e436826f0fc12d4e5288c109497395c1f58a4a95ff029c0508d9e94b72bfc52d8b308baf175c61f4561972e15825a4ca5117fd2d061868b488b7318cc2dc814285ef0bdc19b4b37836206fc0a64b33835e32f258cc4e911b906ee0dd886c8ac3230c177856109e2098a589cc8d18fa2d6a586c5b104bd14b625d84c1186914a6294852d0365196601e89ae8b131c4c2e186588b07162424e858287f70fec43643f98bb217441fc4aff86120bec59943f983820f2457143eb87d60fe43ef40d781ae0a6a57ece3710bd209e44b82a5104d1eee5a581ef0f752be62638c9291ef14f447b422d97e631c4637822d17bd29a60da8a6895e719a432d85e895e308e42e683ee918b006c07ac0d31189032e06580f495db19a432d85f095a319d43398592849719d41254ab98cd2196c2f54ab38ce217aa54fc5970a5717341e445278a4e14aa54dc17b1bf9031e06387ea8a4b17fc29283b0820304044354a918b1a07022eec52d0a521772212cd7b08492a2e338864494f306bc1ca48918566224247bc5430ce223da53acc8918e60bf463c44f78cba197c27b4a6f817a255a534c1ad033129360d78a4c824b00ac0924321864235aa35cc3270d7107160ed81c490b3072442c481d816203fa06ec57101b9098643a82a510390436086826094bf16c41314a5b8606302a52cca51181d291e1f48a4694971f84134884294731a342f648c581ae03fa1f8c3f111890ede11983b70469220646382a1110128d64df80150cd528ce5198b4287ef32ac1f140918122082a024c3f7009128ce62f8d89189528b62d586c085af0b5c0a140dd8ade037247bcbb511ee18bc0a14a2991d630fa511c65f0c8d071619681c48cdf067c0d080351ba918a60dc866e82cf0a6c0b38629052d2826159810d003603fc06b82649403114c41340fb81f604a2212c42518f612ca4fecbdd02f62e721dcc3b901f127be346864285ef016c08582f6936f17ac3eb85f09307129c6ae4979820a006c065814892a301140218bce927331ec0f349318b620982490c03d10910fee1fd886a923b16c4132490b823a2bc2483c6650cae17b2309c60f0c26080247ec669037e0f9247bcbb50bd123be1e48e068ca3194466a48dd801a0bd245bc019016116e61e48595094e16e231cc6350c7122462d881428817102c55c43df8d220f7a290c5210c1e12ca16bc2d70b6612ca136c7e104da210a31cc639028520de46288c908a620da2dac4ed05e516c62da85b1096514ae29581428bbb17542ee8142911b0234058486797fe0c1c60047c58f8a219c63385c718b5219e2e285c918b920f60e48198905b1714623480b9016310c1808c3890170bec1838c4c90070c045a947e79126224441347cd976a17aa09cc12f027203fa3e2cc09180a170c60047bb89ee33b23dbc65d0ca617aa3d3c1c919891df65da81c08a3b173428e476b9baa03fa372c4bd09862e6a366cced0c811b260828d048d5f06e40d8819a8d2b009c35886a10f991a262b8820114451a06013817b00fa39e40e8467b93d6098c273850c8cdf198c22346678986131c5e346598e9e0ffa325c513116d18a619a8236818301ec060443f887e17fe295835483bf14540ef45f58c1a111a1a8c16d06a2025a1a2c1430c820d120b5c16b0bc3059c00d45d796820bfc62445cf8566042407f427784ee16b420a850b0d811696056839e8873362c2bd44378ce6118424b43db87b610dc21c8143001a13f22c3c67308d6125a2c2c31714bd016602c805501fd15ce013817b19b1147e4618d468a2f006407a4507874a061407f410f87c6347c08780f489e7024407f44db9632163a0e9c4c303a5003600684da89db003427644e1801a296a242c00d0dc9120e006851e89030034270447f801a20f2214c00d0bad04ce0068132828300340a04425801a2ee21f7c00d08490fb600689b687a300342b943c9801a28e21e1c00d17250ec600685ce874b00343144377801a337a19ac00d1b850ca60068de481ab003406a42d3801a37720e3c00d0f89071600684f28383003468b41b3801a333a0aec00d19c1033600680cc819700340654143801a19ba07fc00d038d038e0e48549029103164ec83571af9030e0068185105900fe00684db05e5003600682f90d1100365288cef001a29e401f83310d11003600683e9152200fc0308aed0cb211fc33380c301c617a42e187c91189030e01f8483090a202c534833310ae219c23f848507d60b4c454404987d622ea006ccef001a0ec449c400d8092030c0068cef14f23bec53a8485007e202c0a18a68818733bc0248a7909063bec53a8485007e030c4058a69078e219a061ccef14f200fc23f848301c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c3388547055a0244303866e81230504318860b055a151c0558090828304343f182ad0a8e19c4337410d8dde098c15686710b5a17ac2c6810d0c6233b40f285ad15fe32844f5410d84c619c42d685eb0b1616342a382b3055a191c0a1833b028213bc301810d02ae3c7c00b818b0439043612b821d014e028408641418b5a0acc57f89eb036a06b40de814103f91bbe3ee826f10d90fee2a380ab055a261c580803d055a02ac2388c9d0c863cdc1fd46438ae20b5478743fb855a2b6c3b382ad043a0fec6e682630d82177404845098ce21414284864284c72c0415686ef0a8e11c40558ca112da373428581f703da098c6528adb0ecf376404846ef8c5a19c42a382ad099a1414676866f88e2191a322c655122102460d0821d0122082c0e4851688df182c45e41c5838a11bc1568898850319045f38c10838b07141ad82808a7b0e642974281838a0ab477a84930ce611bc140864706ba181c0cf83990ddd08960568138838b02ac0e282ad1dea124c2378e11033e05842a38c2e838b0ab477a846f038a02ac5ae41c59dea104c249846f0a7a162c2ef8e9f055a0894339862f13fe071410d866f03f914f677a846f055a1d9c11286730c9219142f5853d17c9089677a82250bc62c02112cef5055a124c2378225055a11bc0b0818502c62fcc617c6491bb237223b3c5d30ecd30463db864097cf181c5f2c60504012ea62b08e1e94c71d7400e8a62973b00a473d8d0e96bb192479b837e96a3196c331864495f31a447128e0295db0fd42cf826f1d9916e62dc859294d7019c1378b4e94cb02dc53586a49473097c2b884b284071454101453b8ce221cc29d8a38808f23ac0234a2391d6303a32bc657144511162748319088928ce03586d893df01d444e89a9083a02e24cbc0231c4d147e07680eb003637545ce44398a3e10e24c3c471034102c602680b092d70bac1f248f786120bec5a8441b8842261c20d48c98e760eb2457c07d00f62f9a0f0c4df03c121ee39c85ff0c8121d62ef862c90b3061c608485183ee052a2cbc5ef0d82165a346cae30c6206ca33fc4ed05e918b67548dd68bf70bc4177800f0bf517f603e8c8e8493092467d45e190f609ac464457f83fa017400d454d89aa356228ec54d089a297225cc3590a6112162538cbe877f18241df443d87e20f9a1fdc65b1bc1024e06c8093087a32ea1efcc2f175205ec5bd43b98b92265a19ac4b906690ade15b85011ae50d3e0ec8a8515f10cd62e1857e85ef081408242e78a2614545f2424d869e12ca118c59107bd08b623b847b08fa22ba036c21900d906660e281e682db0a5476d85e0819b14f43be406d97e601b2038c4bd0cfd01b61b6806d187e0662036c19909a214fc5da896b045a01c4036850b019a2bb435988f7042214cc6888519050e34641ad816d089a2ac42fe422d8a1607f40668337149213d46aa8211090a34a20ccc547019a08c41fd80730a8a14fc108819903fa093459b82f9073a0d6c1cb83190cee147442c833507a206ec11642318a1617ba0ccc0cd03b607b40f5832d1aaa17bc19b83fb09ea292417b853f0a8a066469482e71b3103361188a65187e076c19685db0ba6120c066862f038a1a32066c48309a20a1c1cb80cc84630cc410d8231081e0ee41b8831708a6142c3db8a8b0b76289451943b9843608c41b8850b0f6e08446e98a8b081e0fa4299835b1b1a11341dc85fd90ea214444085fc877321bc316884c818706e406140a3814636020b4c1690771230633a88c0887f024c21f451b864a1962283c0390a0d136e26684da818706ac061447f89a2146a12ec67113dd03ee13480fa84630db4118415182a2122a118c37107f601cc11882f917e60cbc2a38a2508fd08c65f985450a662b7c0e480ed194237fc0cf8b5702c208c46fc825d155511fe23f886c889b113443542318a7e297c11881e50dc10936265824c905b1fd44548a8111550fee1ce836d17e620b417c853316ba0e741fd4b5d8b322962290c5211ba511fe5a48a5108fd2d5e6ea819e94cb0cc453240d7846e035c11a482d873a0fa42998aab0b3335b45ab447f905a310a16ac2d50b32042423f43fb87f61f7212ecbb903c609721f8c65507e123e6290829a882330cc61385c3185d0bde20881cd07360bdc0a64485890a33ea45bc1e504c51e560f281fc8b5f073471443a5874a327402f44f18f2a2d72087c5af021d11264758c4082db05b422442d780a60c6c27e41998caa0b5c2788ca6828305040cc48599a721bc202bc05701610e9647c885881ef1eb41d288b701ed316e0e5846d1bfd02460cf8d2b012114ae295859498971f4466a8a48989334d477c84af0be9207615c886a84ab016412a881c835f06dc0d781988a9b0ac440940af8a9a050a056c0ad015d273624189cd0285311e5288b808ecf19543b3422d957e29441164c3f8a8e164a3d1c7a304f530661f883e2982304b407f418f831e062407f4485890a335228bc0110a2d15360e2854c8b03131c2c081d885cf19dc1734bf38a66099c5554bdf8fba2a0443545799bf216642bc8dd2862b210c18a87e0959732ac0b8801b07ce015c07f4735881e1014178444d90de1134434445390d620642298734919b042c1f1865505ad15de6c5857b052e0a542bb88cc940b059422149d986b6281216bc65d0cca0b5a47cc19f02c2) (q (ReplayFast.packedGroup 6 0x19041a2862906561ad21e3c303078e1fb22b9cae51612257c2b989a482ef07dc34084c30d4e1bec0bb8d650d961b4c66586b10d421afc32c865f0e8e05ec3888a3a8e8f266427289888e23130c353832d02f605e44868ac100863a8c4c68ee48cbf00a404f8b9d001628bc4c4865f11fd19661ab804682ef1a040bb805f008e24bc388865912451c46353817711b2130c08e8e67017a02fc49689df128d1bee1b580468d7f017c32c80468d0305dc02384cf00be1afc4af8d5906ae0dac4d28acd0d022c2235fc36d008d1a9e725804682ef011c267861b00bf017c3348047062206fc19183e501720c9c19282f906da0e741b7836b06ae05dc37d870080bf011c192832705f20ac408c82f700da017c10e8e8b06d61afa02fc06d008e0c9c19182f7166e09e408c832505f2017c35383570d7f1c0419684bd0d7e236447f891909ca2432380cb1512b22c0c2728ac68df712f419684df0a061e0c36a85671a1e236202fc20d00da06c40238327064606fc0a382f703860cb40ed831100be198c336865b037219a41b58357068a025c6d746f580d601bc00d46e38dea26ea360c8f111be23fc0bc8b9c8d6b0ac45a8881314b91ab636986df1a391a7e1eb8ebc8d1b23ac5d6468b977605ec5ca46678cce2ecc5b3817f178119be0bd8b5e8ccf199c0be81791731199e5c5817b18c119966a68154863f1f54253831e8cbf0474070450785ee141a272c4c309c9030e17b80c28cab0c0c3c6415d85ee0572300c6730c0114a618d85288123099c04845b38b6625aa325c05511190e960e483a484ab0acc12a46239dd61a2a0b3c2b102cd0d4600a8350884b23f421243f9899a0fe2307c46b15ed15862b085908c0318244f245a183922d5a2bcc2790bdd14c669086b30a6114be64587168a5b010c260876d0616137c38687ab0c4632cc2d08ee089df13bc4758bb68a530e243e944ef86ae2ef41b58bc306da2f1c1b78b690cce139603e8d650c96144c5ce84511b0d134e35a873088bb31dc5aa83051909116e09f880d01e607144d54433949224e2213c337073d106e18484c10f5507066e686570381104e32a865d0cca043217bc36f008d0a667628b148453282c38042258c0208a46f4420583ca2852087c1c9021e089413c814903920a9c3e38d4b014e0412087c27900b303b4075822502c60ac40e480590162043c1bb8085054e3272087c10f044a327c1538412821f07241588163044a03ac076820501630b4c549405981da03ac1128163056207240cb80590826109c14c8691194a08dc08785ef120e02c4056839706522c64083841b072902c60cb841301da072405882f7065102c6599808d0161109e158865f1a4224cc307868c8827058c2bc829480b303b4075822502c60ac40e4837b193e173c02c80ad111a07cc6908dd2844b058c1588413044a07240b182a71bf5104e20a8413073d089607580ed0449108e29483f9071e139220dce8d012a23121fdc5010f722a9c37143f783b6230a1e9c2010f6d0f3624282f2876f13a41d7c4cd1d710e0e01485810946361a172c4d30fa90b5e17286d30dbe0b5c76b8bf485af0b5c1c18bfd09860b943678d090d96332c1ab836b17ee2fe403e86db173a1144647438386da0e0c10d8b6e87072fd41088bd905ca1b4c1c1821917e10e0e01886a10f3e0dc45fc42e585ca2dbc01481d085cb0dbc4f48bf485af0dbc5b742a3806a04f407840798e8e06a403c83d284fb09f4726428f897a0c140228996838f16b455940c399fa013400780c3031a071a12bc17b1739068e03d8cb10d3e3424472809f0546039a0c5c7b30c49055e3d98e1f076d050628a851317c504360a184e11bb2068a050c0ab07f6151c048810d182a2df40158e910122098c2a383fb021a30542968a43186a028458081c50eda0b1c59c82f905fa306c7738421073e0b5c1728a90821b050404883fb01562dcc0b98617055a151c5808263182612dc10e802902ae0be405081c51a1e1b4c08686ce82af02ac2a382ad043a151c0488b0101420504055815707f62dcc1318c13096e0ab40e2861702e6343c36986cf005204363508d09013e14e403b807d0a1e3034238839f130e37346508da90219055e1fd8263182612dc2be82ad0c2e055c29c849f08e20cc418b81a11662302c06f85671b12011436589970e321efc16f415787f62dcc219878e828302ac2a382ad043a024413185470a5a185c0a085391cc61e3a0a0c5130a1e050423880a1160202442a383fb04c60ab40e28dcd1942068460f8095021a3a7c3568565051e39645078b528283024413185470a5a028458083fb055a07142258dcd1942068428b8141021a0dfa0a0c61702e6108c356845b14c63972086ce3d0a5e359c20d839707ce1bea050cb010122151c1fd82ad0c2e05cc0a08a371856303c26080a101562ddc015810d08e2307461381a11ba21ab46128d1d024a1c3438b87130e222f6c39d86a30eba3424297809f08b6117429c83890016123421384a3182e1d941d783cd0ee5028613185f3145a02841318a2d0be60ab42388dcd194225741f140a1814e02846ec8595034615bc1fb4141815602442a383fb04c60ab40e284711b9a3284360847313460dfc1cb83e506720b4415e87070e6e0e0c416410d80fa1d546e58db88123151c13182ad021a1f8c3388927021a) (ReplayFast.packedGroup 6 0x383c42d83a8882709943d18a028223135426784ef09da0b3416586730a8211ac60886410c1635340888413164614741cc849315b2228437785f28a3b11ac3398497083a0e6456c441383d6104a279c2750f6d13be165885689db0b340e280f3039a0e6407b44138e9201d2023c0470825108e02384228197011c06540b1808e02c20e0c0470381138602384f28907011c2dc410d808e0432240c0470cfd111e023851e885b011c2954429808e2162066c047019902be02380ae831f011c0c743f9808e23321f9c047159503de02380f687df011c4e643ed808e2e4a01fc047007d0f6e0238b1887a3011c1fc43c9808e17721e1c0470a4d0e0e023897886f7011c31c4377808e23721b3c04711dd04e6023813886cb011c2da435f808e1e9a1a8c04707b50d16023877c801b011c006432d808e13b2195c04709c10bde023848285af011c24042d3808e10a2099c04702650ace02383ee8563011c1f642a3808e0f2214cc04707850a2e0238cc484fb011c1bb40d5808e0352120c04705a506ce02381b28287011c0a140ff808e03fa11dc0c70ffe0fcc45c4227808e17341e84169803237642ca816906a903d60238af1003203d20ecc0351969070e0f5837a837f011c0e4876a8373011c54f41778c2e09f2070c5d701c20c0c17d8b3a81c330e41848b3c817b23ac5d680bd17660dbc1ab836b16ca2ebc2728bb08183089c36540bd86da1a3205cc7e5054a1f2a038c811054a211a02fc06b00de05aa023c04706d602f4038805f008e038401b88490cb20dbc05c8a43145e139449740b9808e017c05e80e1006e212432c836f017205dc3808d51096a03040dc8acd04ae257a0dcc1b115a613944b141b1950e1b443c885c50c42160a05cc0b90b862692070c17700e23a22060c07102ee017c023832d03b606c205ec07102ee017c023832d03b6038405e80c1036339a40fe40bd817226640388177008e0ac432d82b30cd226dc55c890d017a162c11a40e182ee01c4023832d03b6196c3348e5f00be011c06084d5048239a4070890c818305dc581807114763a9458740b982ee01c402f8047065a0ac415982f70a9a35644908ab9095608ec05c81b114762c0c4a988d7161e285c58485c50706030411f861910ee0a2c41041b18172011c02f854d0cb6198c490864100e205dc55c803d065a076c0d8866903fa06e424b813d054627ba0dcc07102ee011c02f854d157220dc7688a3c817301c40bb82f7065a076c0d881b9033e08340fe804700be3564255807102ee153455c803d05ee06fc0e1866904520e8c09e80b9009201ac1f18daf06a234f20bac6d10f220d92038c29900e2011c02f854d09aa05dc1588e690c36244c75f88d9097a076436986a102ea23a4745820d0d8105d6023805f0a9a237c158807b138205d40b9817b11e210b4486429980e23a54023836b01c3011c26a805f0c3603842b386d30d42008c2a680bd1246266432c89890b8610ac4d2821912f502f602384d500be186c07085670da61a8425e8023056202f450b892d02f627045ce89e71d16284205ec5670d961cec02380bd06ae011c26a805f0c36254c16780130cc606e44a084470d7a0d9c4a340bd817a159c36986b1097a008c196804312ae19644e48ac081c3008c023805f0a9a05dc158899f1436256405e81d10d961b4c35886a10df62c0c0bd89c101c21a0c4fd8e8b158d01c616b807106be2c7c17b89630532011c272836b161d0a66023835715a501c619582d702ee01c40fa891300460d7c58a829903aa0cac3678d0902ee011c29c862106d62c0a038c1f505ae0bdc03888d90052335c3678d0900be011c158884906d6246448684e51d0e23fc74588e880e30bdc19582d7004613bc03883050a3a0d140ec86d10f220d941af857300be011c33181b9059e12ac1b58357088e170c09f8d3d0abe2ad42728adc8b871d1c491457380be011c4d28aad15ca35642558e58868b13bc2b386cb19960d122afc05f008e24ec4a383d708320e642fd434584ce019c2af82bd15561c1c35483450169157e13c886c868b2fcc06f805f008e198c32d81b103720d141cf836b06ae0e040cd8641088e3b943e78ac0868b2fcc06f81b10372123c0cd8659068914762808071865a010c26f807089df008c196804309be0cac0bb82b301722bcc18685c30a061e0413d869719850d7e02f8849008d0cae0bb84bd16350b5e1958bf30a3a19644ef8047006e00ec00e832d09de157c1af891f12c62b4c16b804300fa2ba22afc047006e00ec0bb832d12be2c5448c8a21159a12f40218a6e86bf1d5c3678d090da21e4426389df008e00dc01d801302ee0cb42af87990ae625644898a1b1606010c05e835f12ae2b1a2afc9df0946155c2af85390782188422f8a168ae70cb426f87570da21e44023801d0f32207c1b5804706ae2b02277c047007a00740bb832d133e13bc4d2897109be157c40f865913111476023836b008e00ec00e817717e60d5c38081d70da61ac401e85730a3a254c4b186dd12811476023803b007a00740bb8bf303620d5c38081d70da61ac42b981b903360d1632d86630c820ac43368669068a1ad440984e514a90cae1958173008e0db402386630cda196c334836b06ae0d1432086290a390cae023803d00762fcc195836b0d5d0cae02386630cda196c334836b06ae))) (q (ReplayFast.packedGroup 6 0x391449b8ba50e1a1cec663894907ae3bdc1cc88b881d311ec23b894f055624dc01783a912b612ec18382c701d21c4c49e874f0802047c46d831b06d10ea64a783a906660c6446d847512790ea60fc894f055624dc06f847b08ee236c184811f1126223c2d787ea855707ec23d84771c8a135446d8475023e24f4188835712860db41b48961061a33e44ad872d09d21d3c75a840284ff0bf4074c42d01d107ee13f81fb0752133c4b082ab06d60d5c4aa8ca9128511d623d8477023e0c0c23a84be899f0dbc13f44bf88fa11ec64b427f84fe07ec1d482ab11d624dc5448a7d19520d7453644558116022427943c7804a00bc47043479e8233e213fc1fb07520dcc1ac8961126e09fc4a14335868e1ca20fdc335055607ec01584bf1a150da623e847711260e64442433583f60aac267851d06ae0dac19a80df078d0cd615581fb099e14741b58357158611543af87a50eba1e2c31085271316146c1b48ac9157a1a1419a43c79586262c22a83c70ead149e28e84cf03f60aac2938ab71a0e1cfc3ad845506d62b0a293c3570a3b133c53681fb05560d6453e84550ec21b5455244ef8606340454144cf85ce07ea262c399114d128e48281f915c1127e23e847b11c50da60fd82ab0c42112c25f851d013211f424f84a3098a0d5c1b444c588fa0d5c6ac84ab1cb232e454a44a38752299c049837e893f1884014847d08f635946c386cb093e128c38c858105b20b840228aba8797014447a43699972262a178c07d08fa11e465784ee83f70ea40fd8a8906ae2b3c1e584cf162e0da417886ca879701f41d481fb1512147423e847906821cb43ae8d59134e13bc1a7c36b16150bc66658ce683f714741d482ab098a00ac1788afb07960d3c58b8acf03f6117622e8aae83f70ea415583cb162e11ec23b82fb14321c3438987190e9e0d441ff891b0b8e07ec522445d88fa093c1c4891b06122212178c2ab098a14741d4845d155e149c5738093069e2b3a049c3d707120bc4116809309260032293c2ab1a0e1d043898a8c88bb0ea422e8b1705562a34386871906a207e448d445d80561174155451f86220c64541451d88fa11dc1ce83971151143e1ad8ce714d913ce4f68083810629b2278c9bd03e623d21e5c47b08ee0f2a277c47908ee3342276c47908ee24043a9890e869f0d3c673445d85fa2864216cd0319ed0f2e183858914310ea610d83a905550f1e36a8760875308441ad836d075223ac49b43a9805223ac4f68a6d0752335a15bc2fd19ed0aae15b8b2106da2a3c1ad8ad506ea25946738ccb0e1a0aaa1dfc70d1ca10ea6672808286a311f423d804505fe0b6a1a7cccb0e1a33aa15bc2b712ca0d3c547836b06ae2c442728ad4869f0adc4b286ad056e35944b2404b89ba11f423d804b03aa0f2c17042e788fa3b946898730856f0adc1b78a8e856f09fc1ae8ad484ff11f423c8513067e398c3984269880e347c37881cd0cea0d4441841c1909a0a844374199857a26441c341718392352c575415781da04ac0df414180de01ac0df41179072045c18388f6822f045c18183011699045e5a08c6c8223003417840af8ed232b46d5409f8fba09a4420401188d6055c008839d0a8e044431684f90a0a0704023c29d14f500460ab8111069e0e742a6861b1cd20b3c009814111823af40cc83571182004c008800f0b160e744a287150a8e07142358673077e0e6424981710c46011c0098f1f0022003c59285bb0c2e26cc20980ff021a045c4df827f015e143c17383a9115e07441d486cb0da61a8404f82b7078e36240228c871d5e2fea1e3c68b19010ea65ca8b2b1b122e6a173cb2505cd06661a781110282151c23586730be20d5c6e68bb5041a14c20a0c1570e2a0d3c1ce8111059e004c008800f1cd2186c2a689450a8e11ac33984870bc6125c1cc8357035606b449f86bd0d0e17ec2ea85e30b76185c13a84130c8e050c0cc89bf0282127c1e38d8707510f1e1e384df09ba2f5a0a0cb2502820f1c6e08b13061a200a173c4c31b0607520a0c3a905ce361c289851502822e7c597865517c10b9e1738d868827181c3198dc8878f2d846468bc5190e320c08f83c687531b941d4853901ce144c1068b6a87531e3c36a81d503ea2c921a7c15707320444339842c82af11ac3398157039a0e744a28399092e101c4be885684ab075c1a74157873a215c08881c508d619cc17c8157059e0044009836d0e7219040f786cd0c160acc0b88255035a079469342558ce611ac30383a90c16125c1cc84f3083a147412a8624875313ac48e8625161a06b424b85e708390ade596866f1655055e0ab81f708d6151c6a682b718d60bca15bc3a91c45055e23586730a8e1904303860f042e08346a68111038a185c0ab84130f9a1f8c436845d056e14045bd42b7856e30c40bd8baa88bb29ac3e542b79b0e14544fe415785f23564088c46b0ce6133c2a084d51a9a13bc08882b702ae104e13d85e907530fa4179c7dd16b221020abc649053a30443f18156859b1c143cb89c310d90ade23584d50a8204443248217041a13bc27682cd039a25141ab8bb9143e0adc0a28061169d0ade4a2829d04ce055e15b886c8223150423584d5099e19cc32084ef0c16353416584ab094e044413381f504ea07a413984130472005c1cc82f30f66055c450841d162613c422e89b90aba) (q (ReplayFast.packedGroup 6 0xdf4187804b057e0bac1bf83c303f615bc69a8269072e039c1d9847706570d4c41180e9009600ac2158a5685d707ec1be83b30a31039e068856f08ce05941c9837f09a2039c23f8ca1193a0bac19543c384d234ca1d9c34f061e012c15f84650a8e0dfa1c9c35f01da02b21bec30f069e012c15f81fb06fa3ba4220837f0ada34421bec34f061e3584134847708ce20d41a9c44b01be06940c0834f08ce1194134847710450d3e134861085e33304064426983f611f423c847b069e07341cc82691c7a22b431d84070b0e164a134c39d03f60d3c0e682f10ade34d42038269086e164a178c1fb061e0d3c1cc837d08c20d4c178437d88820bc432e84071a3d0d4e2c982698b5609a21a7c47d08f20e641a7845f114d0d3e1cc830f00960afc0fd847d08f211ec1bf834f0c7a039c56880f30b262814467840511590d3e1cc847d08f2229c38780f2861f0c3c1cc830f06b207ec23e847b065a0c941a780f30e4222921a7c1fb06b20c3c568847d08f607144678593080a218a196c7ad07463a7a192cad1064a164c4188735119e03ca192c1c501e620c46a183cc861f11f423b88a906921842116c47908f611dc116834911950bc623e847b11490b9e1cb8d3282fb07ec26884cd162e0c2c48d41778c8632d2073c56f0d31012e07480e7009605f40fd835706da0bc472281fb05f215340bb898b05ce269a0bbc36b09da0c3c0bb8b0a861f11e423b82e70ace2b0c369817b0ebe115a178cac905ce2c5a0bec04b06ae07ec07382f90096153407482f102fa0dac18789a7159e199c013842a861f0db4025417d85e2012c07380e903f6135417c854d06d60b9c0f681fb13162b0c52b89c5004e05f41be87590ec21c64351849f13822a544f984e908461432178c04b1c9607ec26a80e705f21534074847908ee2c94178836b03da0b9c4c58ac3138a05ec6b286cb0da61c6439d86a10ebe127c66389c108b22a5455b89f30c2e13a421189e285e307ec2a68219069e269c0bbc2f1159d012e07382f901d207ec1928a7d00962a0c26681ed137a05dc5368ce70e621ca4351871b093e299c274850d084600a41a989ed07662a220bbca7d02ee0c3c10c8a88861f0a1c0f689bd09d2299c64d849e850f07ec26682f90a1a177c2ec85d103f229dc1e188f5060612cc1e88a670ade0e4c4194177949e0d6c544837d1a261d82025c177151203a402586d11ac9012e3ae8741061e29b40bb8a89065a0c9453e80e701d210ec47a828714ce137425b847d08f600a40eb804b0d961b4c4de87190d4201441708a9b13010a1e0bb8286887713e417c81fb00c20c145338563012629cc663898108b607f2187c0e902ee0b9c5444177864a29f4074830f11ea007c0bb43b38f3e346a187c0e9065a039c1878a67005212f40258d24861f01841f482d1061e1c9435580b6865b03a419687590ec2332c36a850f1aca2a22196c0e714ee0c3447a830114ce0ecc143c32514fa03a40fd8a8906fa293c21d8529050e18cc31b832c887703a41a98a88850f07ec143852887670c940748a7d08f211dc10c8a4f02fe115a192c32501d20d641a9c2e714d90c8e18084ee81cf0da41cb843b01d2039c191836906a60ecc4c081fb0afa193c23e847908ee22c423381a1101e0a743fb82bb0e0e1aa405b811f023a29dc3d888b288770e741b443b393020e7423e8477072e20bc0fd857d02f219340bd847d08ee29f4527863f116a0e6e31587bd0e1236ca1a9c369073a146a0cdc46302ca072c0cd432b86a60cec25685b3072a10f4210843b06550c8e07381fb08fa11e423d847709aa0ecc23a844b06ae0e6c191889f1116226c2b2816506a60cec0cd82eb14f10c8e225854903f60c4419184cf0a370e5c11644cf89aa133a1cdc3b30a9211f423c847b0396066c0b284f306220c8c1cd88cf1c5622b2279c47d08f20e6444444cf87c22d144ae447581ce0dac1d9817301d2266c0138357158610ae673869b1c8d0ece074835706d610ac26783b302f62b0c67387290e3612fc23a8aa2876711f423b83b3073a0e5c41744cf88560d5c4c58ce70e521c6c25f898508eb0c441b4442b83f610ac72288e088570dac1ab81fb1c8a13b21d9c47d08ee20941cc882881cf039c1b4432586e22a220bbc4cf19ce1cc4351842b1a35039e074832501ce07ec19a831b11ea159c28f40e783f60cd43658ccb076629b43678d090da61d7c3508cc9063623d400f851f097a0d6c1ac8a8914fa0df4527820d13da01ec07389c102ee080a19ac3110a990c960fd833514ce15341ab8325064e2a5455488fb19ce322c398437d88f211dc0bf862708b10cd619a837d09e21c8c36a8d6508ea2a22278c49f097e13c21bec33509e60df454444f3866a2a0c67b847588ea133e1ad8a6c88eb1c743958ce686fb2a0c67b87230daa0df21d9c47d1dca01b4544433583f615341ab8325064e0aac391871d0daa1cac6738ac90ace2402155ccf7097e2452074c1fb01d22494475893706da15344b0835705f20c441928943127a256c19a8cf8819315a406483b284ff0c1c69140e983f603a413f895b065e21d213fc2ab127a11d413f893688eb07ec23e8e4511b60db41ab8ee312c2250c1d4c71d0e5633e2155c2ab11b600840748317075224dc1ab836d128625842698cf887530c2c1b442ab81d20c5c0fd847b08ee) (ReplayFast.packedGroup 6 0xeac24e82c6800f00c40038307097611ec23b81190e9a0b1a003c007005600e40618307000611ec23b807506363944389874f03ea0ffc2e48a2a800f0c1c015847908f611dc00389051ca21c34389873b0e9e0eb420080bb02321aea003c307000d012e1d680bb0d75001e25d80250a5e0b1a001c007009606941688051022e000c1554051800e037c073811300a1037e06f80508007014401580e906ba000a089c7190e1a044c17d8e5082270144003804b15ea037e17e80de81cf127c0f589da80a3001c02581a5150629dc1808cf70e3a1cac0af4007809606940038a7702be1ca438d8178800f00ac1ae80e90096001c38e872b00060bec57d8cf91579000e38c870d00a21c74395847d08f2000c24d833e80a30b04567400780560d7427c804b08fa11e423d8351093e039c17d82db05b2001c0008499058e1c346658341120207cc4e2404b83f6012c2b7887f024a00ac028821b034a0602028c19b034a014453683a902250146092819b05fa13045648cf90e621ca436a871b0eee01420c0c1811511012e09281a5009600ac53982fd05fe2b8448280e903e62b9c4e5849f0e3a1cac67c835d156d07c60cd8ab703e200ac10d8ae683e333e43938e5083370d740154125834a294409288f5097e1c8c36a80e91d8e2a220afc02b06ea0d745448cf914d9049652881a500560dd41ae8a8914da33e4394871b093e33dc0af89bc81bf0adc38c83be809700ac1b7804b024a037c4c04125809602fc663873d0e36127c4de811303e603a40f888f51512289c08e84c31ccd044e24f89bd08fa2a0c77181eb11e9037e089804b14ee0e84168802b06e6037c064873d0e36127c4de83cb03f611f423d8045097e26d417082f9150613641d740df805600e406f81fb08f211ec23b8a07194a033c19e8cb51c3e049471283a31195044e0cd8112834b0dbc015419b8e7a1c6c025802b06de05e624f89bd02f233dc2788a8282f30c0c18088f502bf07cc5414113809607ec23e847908f6331c1d683ab001202ec25082e10e3e1d3c0af82f902261534191415f88f611dc2008119024904a67708968824b00ac35d811380560dbc4c0404b88fa11e423d811305f604941d683ab000a012a092c47d08f61cf43a0871b0e260b6416d84990861044e089870d0e2e1c6439d86d506a2127c15b8cc70249044e23c847b02260eb41d58005093a0b22089c7430e7a1b5438d8351093e044c15b812581ce014615b849f024a07e44d0805113b504961a880e908d2246a089c7430daa13243bb40e986ea00aa073c90913a207cc57a404b8012127449a82da8057057c1ac815f01ce012c116802b132a03a418382fb061226844c2824f11c103a607481a509e604a2074c0e70056057c02580e9024a26841ad89a71a3a1c3438c811304d22612089c1fb01ce00ac09289a1099a0694116815f07120ed427481130499049602580e7005608b44ca81a5060e0da2015c1a5025208b4073804b01d211f41cc802b03360da40bc882a805704a41cc81a5005608b40af804b01d211f423c853d111204940bcc17902f629ec1838aee824b012c0748d1d0e261d7423c847708ae04944fb41a5873a04a2015c2c300560d6c0af402b845a03a4025802b08f211dc5858afb162e069430a827e858708b40af804b08f211dc1ad8b0b15f6069422b875d0e261c2c17d845c845b057c074804b005611e423b82eb045a0b5c0bd84570eb21d7439d8713198e347416182f906b6057c557809315cd0b5e1f4815f01ce012c0fd857d130a0c5c2b1835b061e25a44d388e10a5a0edc4d0422d81d2012c0af80e7045a0cac4d0835b134e347416b870c865703a4025847d08f211ec23b817b08ae1d643b0875d0e321a8c3898ceb09320b840038db8861f0cc4094849102be07ec1c4805309fa33d439a836505463514304858e85d7039c4cd804b09921ddc074899300950b5e38c826986a2127c47081f312d108b602584bb01d200ac17e842d058d057e074815f19ce332c3868ed70095057e0af80e7009603a423c84771586262c0bd84570eba069e3898ed682bf04a422f812908fa11e4262412988f211dc45f80e903f615f4326847702be112c1ac837108ca04a446381a702f20e6a094c12908ee20d20d3c0e701d2012c015898b068e269a0d2c0e7034a03a20afc15f069234ca0d2c9a702f62c2a0afc12900960afc23b837f1afa14cc2a388231b2504a6073812906e20692094c47908ee04a423388be825334cc1cb80e700960afc0fd847908ee15241bf838d07120d24116834b113e04a41f28b450b220fc4468887d099a14041fe811702822022094c4791a6611dc1a48397113e08b41c4838d0716039c2a481fb0afa193c1f4812902be069c2e588d0834f16ac2ed82d707cd04a61f484791a6611dc1cb889f01ce068414e81a706be20240338b59025221f41338248834b08640d0418185fa2c5a073c34f04d20c3c06f804b057e07ec2be864d06fa15bc69a83b307860e5c07382eb06fe112c195829d030235bc3154181834a11dc0c0883a86570c3c02582bf05d60dfc0fd8269069e0df42b78d3507860e5c07383b308ee0d4c1e6816f06550f3665285910b2610340794353869e0df4187804b057e07ec134856f1a6a0f0c1cb80e7076611dc72c835302de32d4571803504c2271c5284353869e)))) (q (q (ReplayFast.packedGroup 6 0x2060018e0880b7000c0d4405980061b0a028c0030f09012e0018778807f000c3b9403b8c6e18cc0a1402f94d218fc2a4402b8ce20a02012cbcf0c8900860278e00803703b40df400b9126280444b400795fa26744134005899a0a8c259400383f6001c266800309d223ac00585df063a1432001c003000e001454e81fb0bbe133400d895d1531006e0018005153a001c015836f14ce07ec2ef84cd1dae1c3439d80c91c2a2832003c0030056006c003800300360144554401b8042001401d802f007e00ec00d802100c20c5c06f805b160a2b84040802500962b22012c02b004228fc48589a10072009403081fb0dda0d1c50e817d067a32d478780591c29020618b836880b700ec028c15b0041012e2b181fc807f006c0108061000a00fc0288a36807f00ec010800503f600fc34f802e807f00ec010800501a2036c4f48a510da20c2c37b8af5134228742c2803f023a25fc4ed403b80360084030800b0076012c53980518b0a07f2025c00b00762a0c01084bd0036289c028898100b6033c503804b0191016e005803b130200ac01c8a830042006c03085670d96332c22a857e80a30474040401b804207ec00d800b0bc600ec541831708b6260401f8a73198e012e6458742807f037c18b81fb0ade0f5c34f80930776005c06c8d7113060bd201dc02b03f600ec1898db080370084002801b005f056c57a401b83f611f423d85e3062e116c00d89a1005e2b841eb869f114a107406c8391026500be6638741034d006e0fd831708b6178c010830b005e012c00d803e8097008418581f0805f0c5c23e847b07ae221c1cc8416804323ac00181fb001600843eb8a6700a6057c756873113021b545438a828043000c01581fb11f6016c47a400b800a07ec53b84d50015006e671876c80170014001802b153a014453b4005805e012c0418005003607ec23d84770992008448a808511da048400585bb0eee148c2014085804200bc02581f7122900be002801b005e09fc38b86d509761dda025c02b06ba07e40158083000a006c017804b0232030c1838ac9068e086c58b40838006020c01088fb00360c1c0fc8aa88107000c01088fb000a006c061812103ea28aa010c00500360c2408f80c28037000c01580070036008447a800503f22a0c54386cb1996057a010c01b000a00ac0fd8021010e2a0c26684e90112086c2118a8913da2a14365808519960a1c0414089801607ea043c30d0ace0216002811f08f611dc36987510801006e015805b03f50016001802b03f6001400d8981130a016e26a80518622186a00dc00500560144042818d00360ef409a808908aa23d439880230daa074200dc02b031a01440fd80e9005606340d58051007207ec0e680df0116006c06880870a9a0d8c02d408b80a207ec19a805103f6021c2b78d3505d20bb41cf4085800a014401580cb010a022c0c2800d1b5d022e00280cb005600e4042805103f60224043856f1a6a0344073801b05da34ca043c02b007229cc0af872d0e82032465a8a06810b00ac0fd80850116021c2e7828b194a3744077837908aa29cc1788a0681df11f423c847b08ee110c45683991195032e02881fb019603a619a802b0072397416e8a73140e0bc40af40cb80a200ac01c81fb08fa11dc0c28195001a032c1c883251151022619a81fa80b7110c1714051800600ac003c36f14cd0016001802b03f600142b78007007234d4028805b01ce0ac4044810b07ba294c0c980f081cf00ac01c80d1065a006a044c02b03f615bc69a8039000611f4042808b011205dc15883dd141a27c43b18a9480b707340e580f080a300ac068805b00a2063464a40df86e600aa02dc02b01a200e40568d3280a300ac02881b50a0d014601581fb0ade34d401c80ff051619846554007800e0e741738007800e2384184805100b611f44428003130a0e244c58bf3134e0b143938cf880b7268447083e908f611dc0a58977024617243f687f111821fca028c00711c20c24001898503f60fa423e8479099a13a418c885103ee25dc09187ef0fd218341c781b30015001e00381f91341001e183802b00062614025811901850016001802b08f211ec23b8007131e261402d804b0232037c4d0830700a2100400288c90e95037e0018985063613a41278321131618ec01883471d32269a02dc007131e0f1c470805b06122684028812303ee25da02dc00711c20f1c4c7830700a200fc091897680970c6c63a403f83f611e423d876d0e1a32cc39d83ad019202ec4b98ca3047a0944094400b899a012a003c1fb000e133406f800b06120464001847b08ee394438687130e761d3c1ff85bb007e2a64025c4e91d8100fe23c847b075a0eac05d8557005607ec4ba82631ac5001e06f800b06120464003802b08f211ec5708e510e1a1cec025400b800e000c02d803f15522b8418d800a807f016c00380df02320ccc01f405b800e037c08c8003122a23ec18c803f8062000c01580e7122a23ec274803f088a016a073c0031c02014c0058a9881bf001c06182f90612128c005803100560d7402dc37512020d1c48d403f8072005c077805b002e00e40c2818d007d002e015803902ba000c015847d08f211ec1ae8ed70e1a332c39d83ad001602ec1a0801b00a62a52061c47b08ee1d34728405188f611dc200847908f61d2c3a7873b0e26) (q (ReplayFast.packedGroup 6 0xe8c092412982ca058c1f483a3089a13e44408d69091104962268448804709d401140d984e60362091cd4d0f7503e665083a4819b150c06640c1826e10a2048cd7510b900f62ce803e807329440ea8c451702030461d401d807a00d407680f9007202441338123003a047a091c48704ce044c146810d07d210bc05b850b066e048c1cb82d1070e1fe2089cad7091a13e40898764803b00d413380ed007204340b9801d054202d405b88d3091a35b43b285e51afd00e601c803501da0244133810d023e04946d5886b053a0e74081c10315f9049614e80e502061f8208fc2bb14f61bfc27c811399e627d40fe410d8d4a1aa4679879b0442076c0fe84f90aa5040e0e5846d1a5503e607686ee81e30a8c68840ef8fa2045a073c12d026e03fa06ac67110e6050a010c12b004102ee0fa81f9158900de402841f000500c611383c0804f24ac06a4009864e07d40788037109200241b5836f01dd00261b58e691c96009c3db8037059e12a4253884904ba00c405d8c5f0012300a05dc62110dd002607880bd005a39a401b8849059e12d401385bb0062075c0d880e70d96315c0f58bd1017600245f6403198d20dac1ab836f18c631542728b8c804f0dbc7348037109221b401881eb004e31a46048bd51aca1b2c65980f9189e09ac27140f99cd23024725886d0f8a00dc16784a707b216dc5dc4027806e2124725802718ca3a9460340279cd2392c078886d0f8a03e4752802681f303c405e8e4b180a2f4c1e28d6518b21b2c18f80bb1966313466e8bee81e300dc7348e4b01e237cc09d813d01d31f1407440f1815600dc114806b06d61682077c1a10cce2062073c1750ead00c65c580e701de2e044f486d30dbe2e040188775171503be0fc8b89097a03bc5c287d7171a074c3678d0906d62e1c31086db06ae2e0a077c1f91cd22e245b885c907d203a62f7886c81cf0c9c17c8c468013053c659823f020600240f0408987060e7c1a683948067052c4e780330d9102060908e6680ff38e40df40238a16071a001c02300062cd435c8a22800701fc0018c2901022c1c511408181d2022410d807f96ee007c011836d181e27a436986a1043230041088bdb16ee1e7c1b88c2680470224511400381e230ac07380ef0622305c0118b77003e137402284b70ace362414786cb0e3226d42cf80fd00061ebc0258e1d0a22156a011c0e701de0c4460b804501e230ac04c820f17b6008c2b3828f0a2a1b2c38c807f136a03f404040e985f22962073c0f1185603a45e485f301f20c1418580e7182e303c60e8b970c360e045bb8ee5003e134a07cc0f101122962078c36d01df303c1858a5881d313e455340e786162fa2044c36b06ae0dbc04440d194b2034408f8a511661037e1ab833681b710144b340c594f62b5c130408b82860a4c15940859892110a013c36b06de0214068802716f22dd40458e4501b502160688027064e07ac72586b91cd2036c04280df0da21e441b78b790c422a845b6857b1a8e230c06240df805a0952042c6b906de2df2013c32703d6392c35c806101a239a406d836b098e0d5c0138c3104ae3082013c0d10eae1b4c34a80d1004e02640bd83df1796307c26f8513103e361c2ac80b7010a1a9206dc36b18660dbc5bf835718460db42728c3681a3034406d836b1741034606880df16c62e9c1b68bab09ca0d5c5d140df86de034206dc2bf01a1036625384ad040903464758ba08197019c53240c98c263482061c1ab136102ee6a388c30d21024e5188786811700b43ab86d30d621b2c39d8a9719a6114466c4087839a173a03cc89d13c1015602a82170ae20aa411a863f00f218f41bf8397010d01e62b8863f0c6e18f431980790b1a022c1d8833b055208e40438013059e253203cc0790115023613d89d280f315c4148863f011a38546a380f909aa133425a80930076096412d825300f218dc31982ad05520cf411c80bb002e120410b80c3023205240e6804901921f9c4a540c9971e29d4481817b1639030e50581fc812718f402a8217011a15c4148863f1a8e03e4154823900321e841bf408d80f2335415487b280f318f403c808b8552275203cc0790b1a015410b863f06fe15c4148808b0dd60e5c1cc83890af62772045c055042e18fc1bf82a9010f18fc31b85710472214c043407980aa085c31f837f0c6e18cc2b8808b011a01e41cf8493055203d2046c055042e18fc1bf85710c6e18cc046408b8c7e085c02a837f0ae218dc319808b011b08dc57c80190f420432045c055042e18fc1cb837f0ae216542b882910c7e18dc2048d4701f2021c1548f1e80ab18dc2b882a9046a18cc26a80550762165202ac571055208e4009823509aa18dc02a833b01ea0b3c2ca82770022073a044cc2718562ddc2728c1c810f00641aa8525095205a203cc33b0696224202ac2ad00aa0cf4238889880ab0154133860303fe383a02ac1630c0601e426680a10ae2072404380cf05aa03b40468c99048201540fe4087841e20f203cce15005f151c1568671005e11c4237402f80f202ac043802f014206bc0a08ade810f02ac03c858d014208740e480eb01da021c2e98bb51b9a08240c480b0810f01e405081c90156087413186710b1616342cb812f09c226fc209814280f309e4055821d0792082c28b89868007000c03c40858006239a041c0030f81) (ReplayFast.packedGroup 6 0x377c10c802106e22262010c0031416084410c85450a8e07ac2c9800900162fcc69080211e3e14fc0308533102600b404040218a8a14fc5da8d19052e0a6c3708237036a03fa001c5470a8a14fc10c800917e60dc402681f903d617bc33b8003113203a4239886d104e14040624003804200d47008a5f00a61f8c0928002809b00245f98371043602ac0fc857908a6020c436400986e20022014c5331ada21aa004c219005200240268d0c801300242a383e91132013c44c82110a8e0b941f480611b16024a014c0090a8e0fa410c80291c02226403f8d108127043c049844881032fcc2998b0d1ada0c5203fc2111a32013e04081068053151c004804f00a600a4688404d80fe02ec026805313b101fe2108009826201ac10c813d00de01fc2298008810710441dc8c910b8e3222040c86b091a1da45188a41195a02dc08e80b880eb020c06040298ade23ca004c0610f9221aa000c1eb006a031c004808117e6000417c880b060e219c0108053179a17242db80750436329408c80290dc62faa000cb49097a17247398bcd0b7a220c3bd80011966078411e823f194a2faa05fc37113ad00b6095802d017a07d40638009010204b45ff85c902422a1c36886f703d62f344dd80bf17d504b673980c6817f084421c40819ce63112016c12b03ea04ac00480c7025a00b406380bd017e12f4040402d817a04ac0048bff018e219c72887170daa00b40ee81d4825b39cc61e412b91d62cec095836d168d04ae4758b3b06ae2cfc0958b27025a13945a1412d91d60dac59d412b86de23ac59d40a1804a0282094c00b03f9031e063812906da3192094c36f06d6317c5c4835709ca3142063c8eb1885020e11d83eb018d014602880830dd2090c1104125900a1ff46558424805327a40e8822300522e42087c3d504c104366ba886a80b7054c02d4107855e204c05e40ff84ea22da07cc007104e2bf43bf8328812f169404b40ef85721f82076c24b0b5a002c71140eb9352000a022c51309ba12dc3b88045199619e41d38159191d039e02d86e70441038e4f1858f0ad60f8a005c1f9001607dc27c8553021a1e4c05a8cf30132087c0ff80470439037e1548dc6807731fc01d40c18832000a056c0c117e602b2060c02f08e203041568a8a8183181c30283d2815b11c405640b18ce2142449340ad805e30b2006c00d081500ce73586d906ed002e10c800a803700340e48d4b0065002e036854709b6176426681b9073201b42a384db0bb2177c28285d105ee07dc2668201042234640f68a3903f215b4344836d0016006c04883ef03820382048ce57000e2d22005c81307de038400580908157003407140a7873a0e6405380611772099c05583f713f102ae0558801117622ac0658894815709bc3f587fb135a1fd2053c3991772018405b8cad0e0a0aec354879b0d4a1ccc67985530442087c2a884b703b61d242cd804b0c3e0a140ef83851156270c44240a3821a02d204accb5001a3c3a044c29b09ee23e2043c4e91d3102162738e98806309b44364027804e00c201cc6d91666021a012c00d1425006e00681c9028e05c40538a68801b03ac076801b025a00940c780ad031224a4006813b027e00e41d181c917e608741f6836b084d009600d800d025a04ec09f80ed03922fcc6ff80ab03d2087407c84e11d16082c1bf84a91e2d003600d80c1030e0724012800d1b5e023c07680eb015a064c0cb83a3073e0c44036837e804b006c07580ed018202b409d813f00720e8c01280df073d0096156801b032e03ac07680c1043209e4056818703260a74096813f04ce0e8c1cf837f05960214012881c810b02146a485f4804b19dc01883e10375006e00d8039011221bc0178ab310e60092044c09501120fa451880e6812b006c0878617038102260738617003600e40b98d21011235d4150848b04261d943e48ab119e6007c2f2821e811303ac07683a30392112c22681651bea02c202ec2991466079a00dc08900360174073401b8036025401c80ed0392053467880a3066e02ac1ab836b143e083465040e7874621aa02ec3e903b60644246401b812a00e40e4801b14c2039a00dc089003603b40e4810909ea01746ea829881130254044401b81d603b402e801b1aa5028e05180950746105c0248879107e000a051c09500720be405180e783fa1f4408580e681470be404a83a30146105c024887900ed028e17c80a31ab212a425380ed1092025401c81fd039202ac0778299030e05840b18dc881df042c07581e3049236bc66d84671be9028e04a803903fa0be407583a30392028c507812f082e2ee40f1819d0492387c6d784470aee336c0cb8df481cf03ac076805d172e006e056801a81470be467880ee812b0e8c039806b1b5e16940ab4089807207f203bcbb9000500e601c81c900e607dc530807710f20e8c28584f90376000c56b8bbe80ef0cbc01cc12501da26bc07583a303920e7c05580ad01fe041405180950072065c10a837e80730e8c09281c90156067c1b880eb01da0e7c05685cf01fe041405180950f6a039c1c983db0272041c0448a3500ee09f41c08263135e05cc08c872f0382038401c849b157e04a41a187310d461b5472389e9170104a659f8c531876254420d412584c606dc0da814102c203b40e48125025207dc549412581da05940c38189135e))) (q (q (ReplayFast.packedGroup 6 0xac377829d073a215c15a8001059900e621f8110806f3b3443640138026014200ac6370905003e007801500d62a4a012c6ff0df21c1c35480b7016a00946c9403584de0fd407e8aed11461f0c093403380061992017c18b19a900b62038da0804b145403d801f00d219f4347869319921dc40d182250405008e153816e8003008c012802f00022fcc133803303ee000c0aa8d4d08961e243ff402384f2000600084f9008e0082000c0010046123c33880030bd616a456280cd1a99008e01180008057000c01540018006000433889330c8200b4225894500420a74086402d800619c42f685ad1266241c34e82f9005a027c03a403380420a74018c2bb0e0e1aa46d5402f80460096010829d05f20092016c0030ce211ac06a86408053000c33887388047008c1f48021053a2f741f4800700420a74001802d005200aa016c021005a0dec2d4863505a6001c001820d06d6135c25c8344805b0fa4010829d000629ec27c8ac50053099c13a827901de02bc033848d01f6210a011c41507d2000c0118029013e0402014c00700420a74001844b0056099c40e4021800600841338bf304ea19243228509089605541f48029108a0402014c02100062fcc13c88570c8a14240aa83e904ea0bca010c003000e02c2001c0210b1616340178671103200a414e829f109a00c419d80030c8e112c38a802c80630ec40a18167040e2ed2016c15110d500a601788190042162c2c686710c2e00a4003886b1aea0aec225844f0e0e1bfc382864710d21cdc6798797005a00ec4308d930aa60e1425b861d043d00b62d58289176900a61ce802587320022010c02f0c6218cc305862f0c1220644268869053e0094435883101e61f7405e80210e0e1aa437e802902f60e7442b8067016500a614f8153030610d404c833900220dfa012c02f1032182c426829f0c1221a42278d74804320641b0884c80370ab40504013848a091c0734007800e00041f4802880172894004c857131a2182001c003000f14cc2a38d93144a316c0e0400380da0e7a000c06d0026002c265800317e600040f680071d32152c043808504be27640de8b3318f6291c01b81130061001e003801300122fcc499890701aa0844001800104320a5c299800b09f215543cd86a917e636ac010881300360392010cbf3023d001e009800917e624cc48380d5042200040018219000e047a009c00900262fcc71185a90b4e1b82009c01300062fcc005806d03da021412f81f9010e084410c8547005a0084329829706da296c07087e3004a204a009c00b00da000c10c821109f214cc009854e805b002c2a3800317e608640fc82110356072c14a8813023d002e03682190422000c0048bf301d2002c009c547000d002e0048bf30bde0fec43640098a8e164c0058bf30d6600240018211002601b410c8001025229241b689d9022e2ccc048401397e61acc33a80f08013000c5f98cfb09a201b429f8b0d12621f440d681bd0b2601b45f980bf00161acc4ec400397e600243488013046e08cc6518575000600cc0368e2303da00b41088039043206d41b683e30fa206dc0d581eb0db2045c07c87e3169100b601980030012004c11b84af17e600b40e6805c806701b4004801319462fcc11b800303da17bc0008233006600d436c8039895612bc02440338006002452482308007002400982370aea12ac2578ca304661a445f980330072000c2f7853b09f20864108852111f201b40da83e3009a292c062404d97e600240098237095e12ac01c821104660864019806d0d2215d447c81b507c601d2001c0390012004c11b84af19462fcc03680031d3207f201cc0330012004c11b8575095612bc65182330d222fcc0368e231d32084410c88f9036a0f8c01c402d8012004c11b8ca317e615d4711806d095612c434885870ce606b460c802c8067002400982370aea12ac25884af194608cc3488bf307f201340368e23039a3a6401981fd00be12ac1088219011101360048013046e08cc25584af17e601b400086d90093084410c88f8806b1f8c01b4013819e2fcc0698009002601b401a814b002e079c74b866b086612bc27582110a8e086406b865301920d9c01cc5ef0059004e03680131092033c5f980d300da00d401c81fd01a6033c0368035002e00243488bf30092296c04386871c7d01260678bf301a601b401a814b0012027a01cc0cf17e6034c03680350296002472b806d019e2fcc0698035029603443f5403597e600046bc8a0a801301b4004804917e600d41258495073215840168039074604240ec814880932fcc01a824b06e20e646d08561005900d65f980ed1d320364043823117e600b637780ea80430dc424b400980122fcc29f85450b6200840f6867b1186363c0da81ad037a0f6c016890713b100b65f98533006e20142cc40218a8e151429f8219001200045f985ef00420794370896f045e312c1b6811715fa1f14436402197e600040fe400980022fcc00585710f2a1b82000c02100122fcc03785450a7e00b45da80030016086c108835b143e000406180970dea03742cb4001804200245f9821900de08440358003006a32940b686b90036151c409800b0a6600045144035805a070c010402d97e600842a2853f005a07ac50a402d80122fcc03b8049001200842a380030a8a042c07140219416) (ReplayFast.packedGroup 5 0x1dec01f87190b460b7a007c0030002217c0028119074620544138db31b261c1c29b86a90e6e38341cc809d10aa02dc1c387a914f500160018001000e003c0028855002204641d18815104e36cc53d8d931b2a1c1c04e809b0d521bf439b80b7070a0e1c753868f1996011422885fc8023001c0028855001e16ec5ad87d9057a2d3c781819915562ca438187070dfe019403184ff09f614d43a28737070a01f401a89b50e3617e401e84a4800b001c2dd8003000229ac00287db0d6e26344d682670fc60a7405c80e50fbe2ea408a81cb118615dc3258328800b001c00183a3000a000c00088610d6e26341358070800b000c1d1800f0a02001c0028011135a205c1528a7a8023218c1e7881a801f001c2dd80030002225c4328a6b0d6e26b43f285e1000a21c2006cc5b15f9002662d80e4800f0e64001400584e607342038cd50d8e1584328800f149a01bc0b585ce800721ac002886f1b3a16fc40c82bb057a0a740e080030896113444c8023003a0252002c86b000a21b45ef88d510ae01cc0038819001a006c0dd82671481001e002886d17be21ac46a885700e6001c004829f109a00440bf8150802301cc59482670145002646a8a8114620aec0958a7b14e2010c2e484fb09fe0094707400790d6001443688d515020a741548a31057629ec42687070b9213ec27f805b1c1e2d3c0208024800b21ac01080ad053a20646ba886b000e3674227886f005221a2001c48b0eca33cc36b876f15623c0410987c9043e088400f85e505060a1402c804b0026046c2e082710de63b82000c46b001200442a3800114fe001410e80a9014a041404c800309260e6401081c51652099c07b80a702890026000860f0006124c2a38dcd0ce629fc38a8399073a00840e2841d001202940548cab002a009c1f3807907e6015c094801714121b1200acb97004e0f9a004c0110a8e000453f821d000b14f4107837e800719cc24b81ad1b4200042a386470c0a181c6e6865714fe183c1cc839d0022008400184b3000a215c48b89a905de023411581168007000430780210909000610c800103d200240018b4b0c0e181400a82010065005600480010926103c20285e700220e640018b4b042e135c1bf8039024500261ce80010ce600241cc801509261e8c02a86410c1603d200ac001001209ec00a80df005d00560008009002219cc24b81ad04f60e6400a8d4d03de0994045801910f6253200ac001001219cc24b89a9035a09ec133857d00aa09942cd8036801319cc6d08001001219043008399002225342ff843f011e04ca004c3990ce600040168273100e0052000c0010732350c14e80088003)) (q (ReplayFast.packedGroup 2 0x213a008c00318b6212a005c0310019001e00380030002002a007c003000221ba006c00d000e2152006c003000200342a9879b0f3a1aa438480b50576026414e8103104d003600787d90006000442f800500220aec006882680231c1c37f87050d521cdc3cb80b7070e154403184dd0a6e14d46f685030bee) (ReplayFast.packedGroup 1 0x41ce80028003000c000800d000e0e8c1cc80050fb600244c6400580060014436800701b60e64007800d00160a8400880cb18b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24040 : (runProg 6 (evenMask 217) (s24040,get4 s24040 0) p24040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h42 h82 h84 h86 h88 h90 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u23 := (R (R (R (R (R Z5424 u26 26) u42 42) u87 87) u90 90) u106 106)
  have u32 := (R (R (R (R (R Z5535 u26 26) u42 42) u90 90) u96 96) u106 106)
  have u56 := (R (R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106) u120 120)
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u16 := (R u32 (R u15 (R u8 Z766 8) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u55 := (R u63 (R u56 (R u23 Z2815 23) 56) 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have good : Claims4 f s24040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5040 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1038 23),Z6404,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R Z2264 u42 42),Z7638,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u1 Z212 1),(R (R Z5689 u42 42) u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1454,Z6558,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7792,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3322⟩,⟨⟨(R u15 Z525 15),Z5999,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1826,Z6688,Z1826,Z1826⟩,(R u56 Z2664 56),Z3615⟩,⟨⟨(R Z694 u16 16),Z6131,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1977,Z6982,Z1977,Z1977⟩,(R Z2987 u26 26),Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5125,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),Z6442,(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55)⟩,⟨(R Z2294 u106 106),Z7665,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3194⟩,⟨⟨(R u86 Z281 86),Z5781,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u32 Z1504 32),Z6586,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u49 Z2515 49),Z3378⟩,⟨⟨Z581,Z6028,Z581,Z581⟩,⟨Z1854,Z6711,Z1854,Z1854⟩,(R u113 Z2731 113),Z3649⟩,⟨⟨Z722,Z6159,Z722,Z722⟩,⟨Z2083,Z7108,Z2083,Z2083⟩,(R u63 Z3025 63),Z3843⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,Z6484,Z1344,Z1344⟩,⟨Z2342,Z7693,Z2342,Z2342⟩,Z3224⟩,⟨⟨(R u1 Z420 1),(R (R Z5845 u42 42) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),Z6614,(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,(R u49 Z2547 49),Z3462⟩,⟨⟨Z610,Z6070,Z610,Z610⟩,⟨(R (R Z1893 u33 33) u38 38),Z6834,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u102 Z2796 102),Z3703⟩,⟨⟨(R u79 Z753 79),Z6258,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7168,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3080,Z3881⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5559 u26 26) u42 42) u90 90) u106 106),Z141,Z141⟩,⟨Z1390,Z6524,Z1390,Z1390⟩,⟨Z2377,Z7728,Z2377,Z2377⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z480 u26 26),Z5959,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1791 u33 33),Z6663,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u49 Z2609 49),Z3524⟩,⟨⟨(R u79 Z646 79),Z6095,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1956 102),Z6881,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u49 Z2926 49),Z3749⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6288,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2237,Z7453,Z2237,Z2237⟩,Z3112,(R (R Z4975 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5047,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1059 86),Z6412,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2276,Z7642,Z2276,Z2276⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z226 65),Z5763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1465,Z6563,Z1465,Z1465⟩,⟨(R (R Z2477 u16 16) u64 64),Z7843,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R u79 Z544 79),Z6011,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,(R u84 Z2688 84),Z3619⟩,⟨⟨Z704,Z6138,Z704,Z704⟩,⟨(R u104 Z2004 104),Z6989,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R (R Z2991 u26 26) u42 42),Z3813⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5153,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1254,Z6456,Z1254,Z1254⟩,⟨Z2302,Z7679,Z2302,Z2302⟩,(R Z3199 u64 64)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5819 u42 42) u106 106),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1535 86),Z6591,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2526 113),Z3397⟩,⟨⟨(R Z590 u16 16),Z6038,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1858,Z6721,Z1858,Z1858⟩,(R u113 Z2739 113),Z3663⟩,⟨⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31),Z6164,(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31),(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31)⟩,⟨Z2102,Z7115,Z2102,Z2102⟩,(R u127 Z3049 127),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5522 u26 26) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1355,Z6490,Z1355,Z1355⟩,⟨Z2347,Z7700,Z2347,Z2347⟩,Z3228⟩,⟨⟨(R u1 Z426 1),(R (R Z5852 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z6619,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u49 (R u18 Z2551 18) 49),Z3467⟩,⟨⟨Z614,Z6079,Z614,Z614⟩,⟨(R u102 Z1899 102),Z6839,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2846 127),Z3724⟩,⟨⟨(R u79 Z785 79),Z6270,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2192,Z7338,Z2192,Z2192⟩,Z3091,Z3886⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u32 Z1400 32),Z6536,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2384,Z7732,Z2384,Z2384⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5970,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1800,Z6668,Z1800,Z1800⟩,(R u113 Z2623 113),Z3543⟩,⟨⟨(R u79 Z657 79),Z6107,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1960 102),Z6900,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u49 Z2932 49),Z3761⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6306,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2242,Z7573,Z2242,Z2242⟩,Z3118,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5102 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6418,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2286,Z7648,Z2286,Z2286⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5769 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1479,Z6568,Z1479,Z1479⟩,⟨(R u104 Z2497 104),Z7850,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3352⟩,⟨⟨(R u79 Z555 79),Z6016,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 Z1845 104),Z6699,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u49 Z2705 49),Z3635⟩,⟨⟨Z712,Z6148,Z712,Z712⟩,⟨(R u104 Z2010 104),Z6998,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z3013 u90 90),Z3823⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5172 u42 42) u106 106),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1277,Z6464,Z1277,Z1277⟩,⟨Z2313,Z7683,Z2313,Z2313⟩,Z3209⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5828,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6596,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2534 113),Z3418⟩,⟨⟨Z600,Z6056,Z600,Z600⟩,⟨(R u104 Z1862 104),Z6819,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2750,Z3670⟩,⟨⟨(R u79 Z745 79),Z6242,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2108 u33 33) u42 42),Z7124,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R u127 Z3057 127),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5528 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,Z6496,Z1369,Z1369⟩,⟨Z2358,Z7709,Z2358,Z2358⟩,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z441 65),Z5864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z6624,Z1765,Z1765⟩,(R u113 Z2572 113),Z3493⟩,⟨⟨Z618,Z6084,Z618,Z618⟩,⟨(R u102 Z1906 102),Z6853,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R u56 (R (R (R Z2883 u24 24) u40 40) u55 55) 56) u64 64),Z3730⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),Z6275,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2210,Z7349,Z2210,Z2210⟩,Z3099,Z4917⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5576 u26 26) u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6546,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u102 Z2394 102),Z7754,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z507 u106 106),Z5986,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1813 u97 97),Z6676,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2634 113),Z3579⟩,⟨⟨Z669,Z6118,Z669,Z669⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6971,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u113 Z2947 113),Z3765⟩,⟨⟨(R u84 Z1005 84),Z6315,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2250,Z7587,Z2250,Z2250⟩,Z3122,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z6436,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2290 u106 106),Z7657,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3182⟩,⟨⟨Z247,Z5774,Z247,Z247⟩,⟨Z1496,Z6579,Z1496,Z1496⟩,(R u49 Z2509 49),Z3359⟩,⟨⟨Z565,Z6022,Z565,Z565⟩,⟨(R u104 Z1850 104),Z6704,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u49 Z2718 49),Z3642⟩,⟨⟨Z718,Z6154,Z718,Z718⟩,⟨(R u104 (R u102 Z2058 102) 104),Z7032,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R (R Z3017 u90 90) u106 106),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5177 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6476,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2328,Z7688,Z2328,Z2328⟩,Z3219⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z5839 u42 42) u106 106),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z6608,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,(R u49 Z2543 49),Z3437⟩,⟨⟨Z604,Z6064,Z604,Z604⟩,⟨Z1871,Z6827,Z1871,Z1871⟩,(R (R Z2778 u22 22) u38 38),Z3688⟩,⟨⟨(R u79 Z749 79),Z6250,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2128,Z7140,Z2128,Z2128⟩,Z3068,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5545 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z6512,Z1382,Z1382⟩,⟨(R Z2372 u38 38),Z7720,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z450 65),Z5954,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1786 u33 33),Z6654,(R Z1786 u33 33),(R Z1786 u33 33)⟩,Z2594,Z3501⟩,⟨⟨(R u15 Z631 15),Z6090,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6875,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u49 Z2914 49),Z3742⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z6282,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2224,Z7422,Z2224,Z2224⟩,Z3108,(R (R Z4969 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5633 u42 42) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1440 84),Z6552,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7787,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5994,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1818,Z6682,Z1818,Z1818⟩,Z2647,Z3589⟩,⟨⟨Z688,Z6124,Z688,Z688⟩,⟨(R u102 Z1968 102),Z6978,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u113 Z2956 113),Z3774⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z6336,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2260,Z7629,Z2260,Z2260⟩,(R u63 Z3126 63),Z5035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5041 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6406,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2265 u42 42),Z7639,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z213 1),Z5704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1455,Z6559,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7794,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3323⟩,⟨⟨(R u15 Z531 15),Z6000,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1827,Z6690,Z1827,Z1827⟩,(R Z2671 u20 20),Z3616⟩,⟨⟨(R Z695 u16 16),Z6132,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1998 u40 40) u55 55),Z6984,(R (R Z1998 u40 40) u55 55),(R (R Z1998 u40 40) u55 55)⟩,(R (R Z2988 u26 26) u42 42),Z3800⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5134,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1235,Z6444,Z1235,Z1235⟩,⟨Z2295,Z7666,Z2295,Z2295⟩,Z3195⟩,⟨⟨(R u102 Z282 102),Z5784,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1510,Z6587,Z1510,Z1510⟩,(R u49 Z2518 49),Z3380⟩,⟨⟨Z585,Z6030,Z585,Z585⟩,⟨(R u104 Z1855 104),Z6712,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u113 Z2732 113),Z3651⟩,⟨⟨Z723,Z6160,Z723,Z723⟩,⟨Z2095,Z7110,Z2095,Z2095⟩,(R u63 Z3030 63),Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5517 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1349,Z6486,Z1349,Z1349⟩,⟨Z2343,Z7694,Z2343,Z2343⟩,Z3225⟩,⟨⟨(R u1 Z421 1),(R (R Z5846 u42 42) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z6615,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,(R u49 (R u18 Z2548 18) 49),Z3463⟩,⟨⟨Z611,Z6071,Z611,Z611⟩,⟨(R (R Z1894 u33 33) u38 38),Z6835,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u86 Z2797 86),Z3706⟩,⟨⟨(R u79 Z754 79),Z6260,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2135 u97 97),Z7169,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3085,Z3883⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5560 u26 26) u90 90),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1392,Z6526,Z1392,Z1392⟩,⟨Z2378,Z7729,Z2378,Z2378⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z481 u42 42),Z5960,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1796,Z6664,Z1796,Z1796⟩,(R u49 Z2610 49),Z3536⟩,⟨⟨(R u79 Z647 79),Z6098,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1957 102),Z6889,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u49 Z2927 49),Z3756⟩,⟨⟨(R u84 Z951 84),Z6290,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2238,Z7462,Z2238,Z2238⟩,Z3113,(R (R Z4977 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5050,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1075 u81 81) u87 87),Z6414,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2277,Z7643,Z2277,Z2277⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z227 65),Z5764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1470 u31 31),Z6564,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z7845,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3327⟩,⟨⟨(R u79 Z545 79),Z6012,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1834,Z6695,Z1834,Z1834⟩,(R u84 Z2693 84),Z3620⟩,⟨⟨Z706,Z6139,Z706,Z706⟩,⟨(R u104 Z2006 104),Z6990,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2992,Z3814⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5165 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6459,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2303,Z7680,Z2303,Z2303⟩,(R Z3200 u64 64)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5821 u42 42) u106 106),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1536,Z6592,Z1536,Z1536⟩,(R u113 Z2527 113),Z3399⟩,⟨⟨Z593,Z6040,Z593,Z593⟩,⟨Z1859,Z6729,Z1859,Z1859⟩,(R u113 Z2743 113),Z3665⟩,⟨⟨(R u79 Z742 79),Z6166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2104 u33 33) u42 42),Z7116,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u127 Z3050 127),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5524 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,Z6492,Z1356,Z1356⟩,⟨Z2348,Z7701,Z2348,Z2348⟩,Z3229⟩,⟨⟨(R u65 Z434 65),Z5853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u102 Z1750 102),Z6620,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2568 113),Z3488⟩,⟨⟨Z615,Z6080,Z615,Z615⟩,⟨(R u102 Z1900 102),Z6843,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2849 127),Z3725⟩,⟨⟨(R u79 Z788 79),Z6271,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2193,Z7339,Z2193,Z2193⟩,(R Z3092 u64 64),(R (R Z4907 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u32 Z1401 32),Z6538,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u102 Z2388 102),Z7736,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z486,Z5978,Z486,Z486⟩,⟨Z1808,Z6672,Z1808,Z1808⟩,(R u113 Z2624 113),Z3553⟩,⟨⟨(R u79 Z658 79),Z6108,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6938,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u113 Z2940 113),Z3762⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6310,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2247,Z7578,Z2247,Z2247⟩,Z3119,(R (R Z5014 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5103 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1110 86),Z6420,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2287,Z7649,Z2287,Z2287⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5770 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1480,Z6570,Z1480,Z1480⟩,⟨(R u104 Z2498 104),Z7852,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3353⟩,⟨⟨(R u79 Z556 79),Z6018,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1846,Z6700,Z1846,Z1846⟩,(R u49 Z2706 49),Z3637⟩,⟨⟨Z714,Z6150,Z714,Z714⟩,⟨Z2015,Z7004,Z2015,Z2015⟩,(R (R Z3014 u90 90) u106 106),Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5173 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6472,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2318,Z7684,Z2318,Z2318⟩,Z3210⟩,⟨⟨(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),Z5833,(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6600,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3420⟩,⟨⟨Z601,Z6058,Z601,Z601⟩,⟨(R u104 Z1863 104),Z6820,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2753,Z3680⟩,⟨⟨(R u79 Z746 79),Z6244,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2109 u33 33),Z7126,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3061 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5531 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,Z6499,Z1371,Z1371⟩,⟨Z2364,Z7710,Z2364,Z2364⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),Z5891,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1770,Z6626,Z1770,Z1770⟩,(R u113 Z2573 113),Z3495⟩,⟨⟨(R u15 Z621 15),Z6086,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1911,Z6854,Z1911,Z1911⟩,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u55 55) 56) u64 64),Z3732⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z6276,(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2212,Z7350,Z2212,Z2212⟩,Z3100,Z4920⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5577 u26 26) u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1428 84),Z6547,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2397 u106 106),Z7759,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z5990,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1814 u97 97),Z6678,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2635 113),Z3581⟩,⟨⟨Z671,Z6119,Z671,Z671⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6972,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u113 Z2952 113),Z3767⟩,⟨⟨(R u84 Z1006 84),Z6319,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2251,Z7592,Z2251,Z2251⟩,Z3123,Z5019⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5109 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z6438,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2291 u106 106),Z7658,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3183⟩,⟨⟨(R u8 Z249 8),Z5775,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1497,Z6580,Z1497,Z1497⟩,(R u49 Z2510 49),Z3372⟩,⟨⟨Z573,Z6023,Z573,Z573⟩,⟨(R u104 Z1851 104),Z6706,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u49 Z2719 49),Z3644⟩,⟨⟨Z719,Z6155,Z719,Z719⟩,⟨(R u104 Z2061 104),Z7034,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3018,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5189,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1287 u81 81),Z6478,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,Z7689,Z2338,Z2338⟩,Z3220⟩,⟨⟨Z406,(R (R Z5841 u42 42) u106 106),Z406,Z406⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),Z6610,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,(R u49 Z2544 49),Z3439⟩,⟨⟨Z605,Z6066,Z605,Z605⟩,⟨Z1885,Z6829,Z1885,Z1885⟩,(R u102 Z2787 102),Z3697⟩,⟨⟨(R u79 Z750 79),Z6254,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7143,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3071,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5546 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1383,Z6514,Z1383,Z1383⟩,⟨(R (R Z2373 u38 38) u42 42),Z7724,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z452 65),Z5955,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1787 u33 33),Z6656,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u49 Z2596 49),Z3506⟩,⟨⟨(R u15 Z633 15),Z6091,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6876,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u49 Z2917 49),Z3745⟩,⟨⟨Z917,Z6283,Z917,Z917⟩,⟨Z2229,Z7429,Z2229,Z2229⟩,Z3109,(R (R Z4971 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5637 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6554,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7788,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨(R u15 Z518 15),Z5995,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1820,Z6683,Z1820,Z1820⟩,(R u56 Z2652 56),Z3591⟩,⟨⟨Z689,Z6126,Z689,Z689⟩,⟨(R u102 Z1969 102),Z6979,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2958 113),Z3793⟩,⟨⟨(R u84 Z1016 84),Z6338,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2261,Z7630,Z2261,Z2261⟩,(R u63 Z3127 63),(R (R Z5036 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5043,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1057 86),Z6410,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2274,Z7640,Z2274,Z2274⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5761 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1456,Z6560,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z539 79),Z6007,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1828,Z6691,Z1828,Z1828⟩,(R u84 Z2682 84),Z3617⟩,⟨⟨Z702,Z6135,Z702,Z702⟩,⟨(R (R (R Z2001 u7 7) u40 40) u55 55),Z6987,(R (R (R Z2001 u7 7) u40 40) u55 55),(R (R (R Z2001 u7 7) u40 40) u55 55)⟩,(R (R Z2989 u26 26) u42 42),Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5149,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1247,Z6454,Z1247,Z1247⟩,⟨Z2300,Z7673,Z2300,Z2300⟩,Z3196⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z5817 u42 42) u106 106),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u32 Z1516 32),Z6588,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3392⟩,⟨⟨(R Z587 u16 16),Z6031,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u104 Z1856 104),Z6713,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 Z2733 113),Z3660⟩,⟨⟨(R u15 Z734 15),Z6162,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2096,Z7113,Z2096,Z2096⟩,(R u63 Z3031 63),Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5519 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1350,Z6487,Z1350,Z1350⟩,⟨Z2344,Z7695,Z2344,Z2344⟩,Z3226⟩,⟨⟨(R u1 Z423 1),(R (R Z5848 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6616,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u49 Z2549 49),Z3464⟩,⟨⟨Z612,Z6072,Z612,Z612⟩,⟨(R (R Z1896 u33 33) u38 38),Z6836,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u102 (R u86 Z2798 86) 102),Z3719⟩,⟨⟨(R u79 Z755 79),Z6263,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2189,Z7170,Z2189,Z2189⟩,Z3086,Z3884⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5565 u26 26) u90 90),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1393,Z6534,Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z7730,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5966,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1797,Z6666,Z1797,Z1797⟩,(R u113 Z2621 113),Z3540⟩,⟨⟨(R u79 Z648 79),Z6099,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1958 102),Z6890,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u49 Z2929 49),Z3758⟩,⟨⟨(R u84 Z952 84),Z6292,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2240,Z7463,Z2240,Z2240⟩,Z3114,(R (R Z4978 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5052,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z6415,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2278,Z7644,Z2278,Z2278⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z232 65),Z5766,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1471 u31 31),Z6566,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z7846,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),Z6014,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1838,Z6696,Z1838,Z1838⟩,(R Z2694 u120 120),Z3632⟩,⟨⟨Z708,Z6140,Z708,Z708⟩,⟨(R u104 Z2007 104),Z6991,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3002,Z3816⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5166,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6460,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2304,Z7681,Z2304,Z2304⟩,(R Z3201 u64 64)⟩,⟨⟨(R u79 Z341 79),Z5823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u86 Z1546 86),Z6594,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2530 113),Z3412⟩,⟨⟨Z594,Z6050,Z594,Z594⟩,⟨Z1860,Z6746,Z1860,Z1860⟩,(R u113 Z2744 113),Z3666⟩,⟨⟨(R u79 Z743 79),Z6168,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2105 u33 33) u42 42),Z7118,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,(R u127 Z3051 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1364 u31 31),Z6494,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2351,Z7702,Z2351,Z2351⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z437 65),Z5855,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u102 Z1757 102),Z6622,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2569 113),Z3489⟩,⟨⟨Z616,Z6082,Z616,Z616⟩,⟨(R u102 Z1901 102),Z6845,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R (R Z2855 u87 87) u120 120),Z3726⟩,⟨⟨(R u79 Z791 79),Z6272,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2203,Z7343,Z2203,Z2203⟩,(R Z3094 u64 64),(R (R Z4914 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1404,Z6539,Z1404,Z1404⟩,⟨(R u102 Z2389 102),Z7738,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3261 127)⟩,⟨⟨Z496,Z5983,Z496,Z496⟩,⟨Z1809,Z6674,Z1809,Z1809⟩,(R u113 Z2632 113),Z3557⟩,⟨⟨(R u79 Z659 79),Z6110,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6959,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u113 Z2943 113),Z3763⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6311,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2248,Z7584,Z2248,Z2248⟩,Z3120,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5105 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1111 86),Z6430,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2288,Z7650,Z2288,Z2288⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5772 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1494,Z6571,Z1494,Z1494⟩,(R u104 Z2500 104),Z3355⟩,⟨⟨(R u79 Z557 79),Z6019,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1848,Z6702,Z1848,Z1848⟩,(R u49 Z2707 49),Z3639⟩,⟨⟨Z715,Z6151,Z715,Z715⟩,⟨Z2029,Z7007,Z2029,Z2029⟩,(R (R Z3015 u90 90) u106 106),Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5174 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6474,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2319,Z7685,Z2319,Z2319⟩,Z3213⟩,⟨⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),Z5834,(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z6606,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32)⟩,Z2541,Z3432⟩,⟨⟨Z602,Z6062,Z602,Z602⟩,⟨Z1864,Z6824,Z1864,Z1864⟩,(R u56 Z2755 56),Z3684⟩,⟨⟨(R u79 Z747 79),Z6246,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2121,Z7132,Z2121,Z2121⟩,(R u127 Z3062 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5543 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1375,Z6502,Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),Z7711,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),Z5915,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1782,Z6627,Z1782,Z1782⟩,(R u113 Z2575 113),Z3496⟩,⟨⟨(R u15 Z622 15),Z6087,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1923 u97 97),Z6869,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),Z3735⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6278,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2214,Z7352,Z2214,Z2214⟩,Z3101,(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5583 u26 26) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1429 84),Z6548,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z7760,Z2401,Z2401⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5991,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1815 u97 97),Z6679,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2636 113),Z3582⟩,⟨⟨Z676,Z6120,Z676,Z676⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6976,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u113 Z2953 113),Z3769⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z6330,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2252,Z7596,Z2252,Z2252⟩,Z3124,(R (R Z5029 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5111 u26 26) u90 90),Z35,Z35⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6439,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2292 u106 106),Z7662,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3185⟩,⟨⟨(R u8 Z258 8),Z5777,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1500,Z6583,Z1500,Z1500⟩,(R u49 Z2511 49),Z3373⟩,⟨⟨Z579,Z6024,Z579,Z579⟩,⟨Z1852,Z6708,Z1852,Z1852⟩,(R Z2724 u55 55),Z3645⟩,⟨⟨Z720,Z6156,Z720,Z720⟩,⟨(R u104 (R u102 Z2067 102) 104),Z7070,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u63 Z3019 63),Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5509 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,Z6482,Z1341,Z1341⟩,⟨Z2339,Z7691,Z2339,Z2339⟩,Z3221⟩,⟨⟨(R u1 Z414 1),(R (R Z5842 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),Z6611,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,(R u49 (R u18 Z2545 18) 49),Z3456⟩,⟨⟨Z606,Z6067,Z606,Z606⟩,⟨Z1886,Z6830,Z1886,Z1886⟩,(R u86 Z2788 86),Z3699⟩,⟨⟨(R u79 Z751 79),Z6255,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7151,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3073,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5547 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1388,Z6518,Z1388,Z1388⟩,⟨(R (R Z2374 u38 38) u42 42),Z7726,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨Z455,Z5956,Z455,Z455⟩,⟨(R Z1788 u33 33),Z6658,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u49 Z2597 49),Z3517⟩,⟨⟨(R u15 Z634 15),Z6092,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6877,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u49 Z2920 49),Z3746⟩,⟨⟨(R u23 Z934 23),Z6284,(R u23 Z934 23),(R u23 Z934 23)⟩,⟨Z2230,Z7430,Z2230,Z2230⟩,Z3110,(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5643,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,Z6555,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7789,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3319⟩,⟨⟨(R u15 Z519 15),Z5996,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1821,Z6684,Z1821,Z1821⟩,Z2655,Z3613⟩,⟨⟨Z690,Z6128,Z690,Z690⟩,⟨(R u102 Z1970 102),Z6980,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2965,Z3794⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z6340,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2262,Z7632,Z2262,Z2262⟩,(R u63 Z3128 63),(R (R Z5037 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5045,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),Z6411,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2275,Z7641,Z2275,Z2275⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z225 65),Z5762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1464,Z6562,Z1464,Z1464⟩,⟨Z2454,Z7840,Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u79 Z543 79),Z6008,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1832,Z6692,Z1832,Z1832⟩,(R u84 Z2683 84),Z3618⟩,⟨⟨Z703,Z6136,Z703,Z703⟩,⟨(R (R (R Z2002 u7 7) u40 40) u55 55),Z6988,(R (R (R Z2002 u7 7) u40 40) u55 55),(R (R (R Z2002 u7 7) u40 40) u55 55)⟩,(R (R Z2990 u26 26) u42 42),Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5150 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1248,Z6455,Z1248,Z1248⟩,⟨Z2301,Z7678,Z2301,Z2301⟩,Z3197⟩,⟨⟨(R u86 Z290 86),(R (R Z5818 u42 42) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1534 86),Z6590,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2525 113),Z3395⟩,⟨⟨(R Z588 u16 16),Z6032,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u104 Z1857 104),Z6720,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2738 113),Z3661⟩,⟨⟨(R u15 Z737 15),Z6163,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2099,Z7114,Z2099,Z2099⟩,(R u127 Z3045 127),Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5520 u26 26) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1351,Z6488,Z1351,Z1351⟩,⟨Z2345,Z7696,Z2345,Z2345⟩,Z3227⟩,⟨⟨(R u1 Z424 1),(R (R Z5849 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6618,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 (R u18 Z2550 18) 49),Z3465⟩,⟨⟨Z613,Z6078,Z613,Z613⟩,⟨(R Z1897 u33 33),Z6837,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u102 (R u86 Z2799 86) 102),Z3722⟩,⟨⟨(R u79 Z757 79),Z6264,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2191,Z7172,Z2191,Z2191⟩,Z3087,Z3885⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1394,Z6535,Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z7731,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5968,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1799,Z6667,Z1799,Z1799⟩,(R u113 Z2622 113),Z3542⟩,⟨⟨(R u79 Z656 79),Z6106,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1959 102),Z6899,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u49 Z2930 49),Z3759⟩,⟨⟨(R (R Z969 u81 81) u87 87),Z6298,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨Z2241,Z7466,Z2241,Z2241⟩,Z3117,(R (R Z4995 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5053,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6416,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2285,Z7647,Z2285,Z2285⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5768 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1478,Z6567,Z1478,Z1478⟩,⟨(R u104 Z2491 104),Z7847,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3351⟩,⟨⟨(R u79 Z551 79),Z6015,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1840 u40 40),Z6698,(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2700,Z3633⟩,⟨⟨Z710,Z6147,Z710,Z710⟩,⟨(R u104 Z2009 104),Z6996,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3012 u106 106),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5168,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1274,Z6462,Z1274,Z1274⟩,⟨Z2312,Z7682,Z2312,Z2312⟩,Z3208⟩,⟨⟨(R u79 Z344 79),Z5824,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6595,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2531 113),Z3417⟩,⟨⟨Z595,Z6054,Z595,Z595⟩,⟨(R u104 Z1861 104),Z6785,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u113 Z2745 113),Z3668⟩,⟨⟨(R u79 Z744 79),Z6236,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7120,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u127 Z3056 127),Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5526 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1366 u31 31),Z6495,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2352,Z7704,Z2352,Z2352⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z440 65),Z5858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6623,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2570 113),Z3491⟩,⟨⟨Z617,Z6083,Z617,Z617⟩,⟨(R u102 Z1905 102),Z6851,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64),Z3729⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z6274,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2204,Z7344,Z2204,Z2204⟩,(R Z3096 u64 64),Z4916⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u32 Z1413 32),Z6540,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2390,Z7743,Z2390,Z2390⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z506 u90 90),Z5984,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1812 u97 97),Z6675,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2633 113),Z3578⟩,⟨⟨(R u79 Z660 79),Z6112,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6970,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u113 Z2946 113),Z3764⟩,⟨⟨(R u84 Z1004 84),Z6312,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2249,Z7585,Z2249,Z2249⟩,Z3121,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5107 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z6434,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2289 u106 106),Z7655,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3177⟩,⟨⟨Z244,(R (R Z5773 u42 42) u106 106),Z244,Z244⟩,⟨Z1495,Z6572,Z1495,Z1495⟩,Z2503,Z3357⟩,⟨⟨Z562,Z6020,Z562,Z562⟩,⟨(R u104 Z1849 104),Z6703,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u49 Z2717 49),Z3641⟩,⟨⟨Z716,Z6152,Z716,Z716⟩,⟨(R u104 (R u102 Z2057 102) 104),Z7028,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R (R Z3016 u90 90) u106 106),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5176 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6475,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2327,Z7687,Z2327,Z2327⟩,Z3216⟩,⟨⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z5838 u42 42) u106 106),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z6607,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,(R u49 Z2542 49),Z3434⟩,⟨⟨Z603,Z6063,Z603,Z603⟩,⟨Z1868,Z6826,Z1868,Z1868⟩,(R u56 Z2764 56),Z3686⟩,⟨⟨(R u79 Z748 79),Z6248,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2125,Z7136,Z2125,Z2125⟩,(R u127 Z3063 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5544 u26 26) u42 42) u90 90) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,Z6503,Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u42 42),Z7719,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),Z5939,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1783,Z6628,Z1783,Z1783⟩,(R Z2593 u82 82),Z3498⟩,⟨⟨(R u15 Z630 15),Z6088,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6874,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z2912,Z3739⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z6280,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2217,Z7368,Z2217,Z2217⟩,Z3105,(R (R Z4967 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,Z5596,Z194,Z194⟩,⟨Z1430,Z6551,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7782,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5992,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1817 u97 97),Z6680,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2645,Z3585⟩,⟨⟨Z678,Z6123,Z678,Z678⟩,⟨(R u102 Z1967 102),Z6977,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2955 113),Z3773⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z6335,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2259,Z7611,Z2259,Z2259⟩,(R u63 Z3125 63),Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5114 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),Z6440,(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55)⟩,⟨Z2293,Z7663,Z2293,Z2293⟩,Z3186⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5779,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u32 Z1503 32),Z6584,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u49 Z2514 49),Z3375⟩,⟨⟨Z580,Z6026,Z580,Z580⟩,⟨Z1853,Z6710,Z1853,Z1853⟩,(R u113 Z2727 113),Z3647⟩,⟨⟨Z721,Z6158,Z721,Z721⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z7074,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,(R u63 Z3024 63),Z3842⟩⟩,⟨⟨⟨Z88,(R (R Z5511 u26 26) u90 90),Z88,Z88⟩,⟨Z1343,Z6483,Z1343,Z1343⟩,⟨Z2341,Z7692,Z2341,Z2341⟩,Z3222⟩,⟨⟨(R u1 Z415 1),(R (R Z5843 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1712,Z6612,Z1712,Z1712⟩,(R u49 Z2546 49),Z3460⟩,⟨⟨Z607,Z6068,Z607,Z607⟩,⟨(R (R Z1892 u33 33) u38 38),Z6831,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u102 (R u86 Z2789 86) 102),Z3701⟩,⟨⟨(R u79 Z752 79),Z6256,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7164,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3079,Z3880⟩⟩,⟨⟨⟨Z139,(R (R Z5550 u26 26) u90 90),Z139,Z139⟩,⟨Z1389,Z6520,Z1389,Z1389⟩,⟨(R u102 Z2376 102),Z7727,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3254 127)⟩,⟨⟨Z459,Z5958,Z459,Z459⟩,⟨(R Z1789 u33 33),Z6660,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2598 49),Z3521⟩,⟨⟨(R u79 Z645 79),Z6094,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1955 102),Z6879,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u49 Z2921 49),Z3747⟩,⟨⟨(R u23 Z935 23),Z6286,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2236,Z7448,Z2236,Z2236⟩,Z3111,(R (R Z4973 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5683,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1452,Z6556,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7790,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z524 15),Z5998,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1822,Z6686,Z1822,Z1822⟩,(R u56 Z2658 56),Z3614⟩,⟨⟨Z691,Z6130,Z691,Z691⟩,⟨(R u102 Z1975 102),Z6981,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2986 u42 42),Z3795⟩,⟨⟨Z1023,Z6344,Z1023,Z1023⟩,⟨(R Z2263 u42 42),Z7633,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u63 Z3136 63),(R (R Z5038 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24040 ok24040)
