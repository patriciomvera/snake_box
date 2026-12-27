import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s28125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 108864000065606) (lf 57349)) (node (lf 162734700544036) (lf 7896134284241535614992) (lf 162734700544036) (lf 162734700544036)) (node (lf 1810643) (lf 9298276018015710412876) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 1044943972181000204) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 120960238583900) (lf 13624369291)) (node (lf 11437512784544503578646) (lf 1080947480969609240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12839492372788972978204) (lf 12818137124) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 974959) (lf 882786898073387028) (lf 974959) (lf 974959))) (node (node (lf 10268876947) (lf 1135014320695902262) (lf 10268876947) (lf 10268876947)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 122609506598962) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 114362363183140) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 131954482479200) (lf 778273) (lf 778273)) (node (lf 8634058124478226456770) (lf 7527136375461634375738) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323242088) (lf 115455969452114) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 1044926380263669798) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597575) (lf 819744752043212816) (lf 127555697737832) (lf 1597575)) (node (lf 1433745) (lf 8855139800492854706200) (lf 1433745) (lf 1433745)) (node (lf 14832672917) (lf 1117024657037197408) (lf 14832672917) (lf 14832672917)) (node (lf 17249018101) (lf 127550597431308) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301723147) (lf 1134996726765027356) (lf 5301723147) (lf 5301723147)) (node (lf 101717107974297) (lf 9150395794262824747036) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 115461539381284) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8560235087493820203028) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 963877535526600768) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 7527136372163099492404) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 134152767569983) (lf 8121098345) (lf 8121098345)) (node (lf 3408175) (lf 120960238452772) (lf 3408175) (lf 3408175))) (node (node (lf 1826967) (lf 7600743184681767469072) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601153092) (lf 8043699256020504772672) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986896979) (lf 801722100888010764) (lf 7986896979) (lf 7986896979)) (node (lf 3318163) (lf 114362363183146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1116982327450206224) (lf 114362363510852) (lf 4630683653)) (node (lf 63225878437907) (lf 7084369463003828371480) (lf 63225878437907) (lf 63225878437907)) (node (lf 16644751512) (lf 122609103093772) (lf 16644751512) (lf 16644751512)) (node (lf 8255135803) (lf 6567788569145960087572) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 1135002774548742190) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439015923739) (lf 1080949679992668188) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 860285396503117862) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 91266713174052) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 6443040803) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 9298077846437966217268) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 122608700719172) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 909818389160345638) (lf 3473723) (lf 3473723))) (node (node (lf 12953329821) (lf 9297861653864642740240) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967755) (lf 1135012667535917120) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329415221) (lf 127550328438796) (lf 68727329415221) (lf 68727329415221)) (node (lf 3244397) (lf 1044936280565940274) (lf 3244397) (lf 3244397)))) (node (node (node (lf 891803995751956615) (lf 963859940656201752) (lf 990900776921169990) (lf 891803995751956615)) (node (lf 64324987412501) (lf 83569326751768) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 122607895740436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 7305712375291212873748) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 14161207443) (lf 14161207443)) (node (lf 12953493661) (lf 9298140883638609985564) (lf 12953493661) (lf 12953493661)) (node (lf 7047258149) (lf 105014501408806) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 114361155076132) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 113260637192270) (lf 1286173) (lf 1286173)) (node (lf 1477237857281687620) (lf 7527136373262611120182) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 101166210711590) (lf 3342661) (lf 3342661))) (node (node (lf 6912598055) (lf 864770298124697616) (lf 6912598055) (lf 6912598055)) (node (lf 1080978823360118928) (lf 119853210615880) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549813) (lf 108863999754252) (lf 16980549813) (lf 16980549813)) (node (lf 3252619) (lf 8117513246216660074546) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 89620398759960) (lf 111063023321162) (lf 155655)) (node (lf 1433647) (lf 1080943082923098128) (lf 1433647) (lf 1433647)) (node (lf 14832787653) (lf 981897974907617358) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710259515496) (lf 111057922768908) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 134154378182764) (lf 42333143965709)) (node (lf 135802102669491) (lf 9298275989428408090648) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766861) (lf 12819300388) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 8117459186528457113620) (lf 2105591) (lf 2105591))) (node (node (lf 10268876933) (lf 102265520914490) (lf 10268876933) (lf 10268876933)) (node (lf 1441222253865320480) (lf 1116988373153153070) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 122607492759602) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 1098986069003108388) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 138551552344160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1080966172667084858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 120953527591004) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277139) (lf 909824986230177834) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335443) (lf 864770297789153296) (lf 7748524331441874059332) (lf 1335443)) (node (lf 1581201) (lf 7084333434206809341976) (lf 1581201) (lf 1581201)) (node (lf 65426781003847) (lf 105014501302310) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 81366679322644) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731956875) (lf 819750800632234030) (lf 9731956875) (lf 9731956875)) (node (lf 136901614297241) (lf 864776895194464284) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585337444088922204) (lf 120952655151140) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067577) (lf 9003056024455457079316) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 107215269396544) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 864790090944610356) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1004413780731969604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 990907372917112868) (lf 3162419) (lf 3162419))) (node (node (lf 2214830105) (lf 8855121781696298680336) (lf 2214830105) (lf 2214830105)) (node (lf 121510062301381) (lf 9298077853035035983936) (lf 121510062301381) (lf 121510062301381)) (node (lf 7718199347) (lf 114359141564428) (lf 7718199347) (lf 7718199347)) (node (lf 3473761) (lf 945866977925742634) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 783715955561054232) (lf 990899677409542212) (lf 1105927)) (node (lf 100617462112403) (lf 7527109335172172431384) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033349713947) (lf 122610311200780) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 7748380189865518874644) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 107214463893556) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 7896125283639350624284) (lf 12550824091) (lf 12550824091)) (node (lf 1892547) (lf 882810541465698342) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 107756703268900) (lf 3162371) (lf 3162371))) (node (node (lf 6107127819) (lf 131948912115747) (lf 6107127819) (lf 6107127819)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 1004418178912763974) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 7231925408891845099558) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 9150368766067990708240) (lf 1335331) (lf 1335331)) (node (lf 113813078204559) (lf 927853678659469384) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 101166210138124) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3285391) (lf 936856486578520114) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899151879) (lf 89620398997528) (lf 990906280787542090) (lf 4899151879)) (node (lf 101716973740181) (lf 918817893310365720) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555817037) (lf 909808494965243924) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599005) (lf 801722104780570644) (lf 16980599005) (lf 16980599005))) (node (node (lf 7748434236364146507923) (lf 918841538581725238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482909) (lf 9150666010240467468316) (lf 1482909) (lf 1482909)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 1098976173398310948) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 981902372551442499) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 9150449851752004452406) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 1098989367538212938) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 8560172046994641551398) (lf 3293511) (lf 3293511))) (node (node (lf 100617059360903) (lf 864770299735310352) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 136347495694408) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147495) (lf 120958627840012) (lf 8121147495) (lf 8121147495)) (node (lf 3473785) (lf 1098976173398786098) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 107214597963811) (lf 13960151148) (lf 1106053)) (node (lf 11142328850567594852366) (lf 9298275985030361579536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 981902372954128470) (lf 14161584277) (lf 14161584277)) (node (lf 1693423836756607080) (lf 127557308317708) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 9887797112474236461066) (lf 927848736091652124) (lf 1044950569519480914) (lf 9887797112474236461066)) (node (lf 135801968418983) (lf 9150368772665060474908) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832738461) (lf 122608700391460) (lf 14832738461) (lf 14832738461)) (node (lf 2056439) (lf 8560199058696801173524) (lf 2056439) (lf 2056439))) (node (node (lf 6641530511650192507012) (lf 1116999922454822970) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581217) (lf 927837187193028654) (lf 1581217) (lf 1581217)) (node (lf 9076870068535266164902) (lf 122608835559494) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 108858899480612) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 1135043458626453624) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 918839882200711232) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314385) (lf 127558314983528) (lf 141303419314385) (lf 141303419314385)) (node (lf 3490135) (lf 108863999754282) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106501) (lf 918823943845543952) (lf 936859786321412164) (lf 106501)) (node (lf 131954281660560) (lf 9297942723055982067736) (lf 131954281660560) (lf 131954281660560)) (node (lf 14430134471) (lf 12818087948) (lf 14430134471) (lf 14430134471)) (node (lf 16712016057) (lf 909808493555646484) (lf 16712016057) (lf 16712016057))) (node (node (lf 13892706443) (lf 878307492130979886) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184537) (lf 8043645193033766928412) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585337444088922144) (lf 12818677796) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034801) (lf 101166210138148) (lf 8658034801) (lf 8658034801))) (node (node (lf 1261025489527685140) (lf 1116999922857476160) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11953940559313576148996) (lf 918833285130944564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131957033582820) (lf 945863680263340100) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424565) (lf 1044956066809085988) (lf 3424565) (lf 3424565))) (node (node (lf 2214797329) (lf 6641530507245635469328) (lf 2214797329) (lf 2214797329)) (node (lf 120960038027460) (lf 9298086860234290741312) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 97859890610188) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 134154378182698) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617368583) (lf 878301993096364056) (lf 945870284245319750) (lf 2617368583)) (node (lf 6863008549520194945170) (lf 7896071238244798824472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139083) (lf 14966161420) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 981891933230809140) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998078618) (lf 9298077833243826683932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 122609506500646) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 120952453414948) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 136347495497763) (lf 12550643867) (lf 12550643867)) (node (lf 963883583311200390) (lf 1116991671688233012) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110016824881924623630630988) (lf 1044957722384859206) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506497) (lf 801732000385220646) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 8043591143241168617488) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 1080976068271767624) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028083) (lf 91266713174028) (lf 139104933028083) (lf 139104933028083)) (node (lf 3482023) (lf 8117459203021131530290) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598033) (lf 1116999920173121560) (lf 990902975944425546) (lf 598033)) (node (lf 134702322573461) (lf 8855364980474223640600) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398229021) (lf 990873288258060308) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975708) (lf 101165002752020) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29139004497941) (lf 981891933365026870) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 7084360467899201519662) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 13959421994) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 13960151076) (lf 3277077) (lf 3277077))) (node (node (lf 10537361557) (lf 1117010366271782998) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233316286277107722) (lf 100062001168438) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 122610312151132) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 945870282097836070) (lf 3244363) (lf 3244363))) (node (node (lf 1035927981531652258) (lf 918813493921644560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470512451469747699730) (lf 927853679867445324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 891820483057057804) (lf 7986667575) (lf 7986667575)) (node (lf 3219847) (lf 945863686236028996) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 734170311808974864) (lf 1098993770148298834) (lf 1597573)) (node (lf 16040452239) (lf 7526974227183351070744) (lf 16040452239) (lf 16040452239)) (node (lf 2007237) (lf 9150666042126304673878) (lf 2007237) (lf 2007237)) (node (lf 16712130793) (lf 1044950569250865164) (lf 16712130793) (lf 16712130793))) (node (node (lf 1140973579) (lf 89620667432988) (lf 1099005860212736104) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 7896017197248293535772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 111057050353700) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 1044949472692207636) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 918841539252813888) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 1135002771931267118) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 122610311954524) (lf 8121032807) (lf 8121032807)) (node (lf 3244331) (lf 1044946171204288548) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 6862873421732043227152) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 105559559307328) (lf 59929625468997) (lf 59929625468997)) (node (lf 1153054011731804368) (lf 134148204101727) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3490139) (lf 120958627840042) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 981891930814890000) (lf 9002920942854914785348) (lf 1409392645)) (node (lf 32439150206995) (lf 8043591147639215128600) (lf 32439150206995) (lf 32439150206995)) (node (lf 2040023) (lf 122606686879756) (lf 2040023) (lf 2040023)) (node (lf 8389615723) (lf 1044916484390027284) (lf 8389615723) (lf 8389615723))) (node (node (lf 7600842263877932630150) (lf 107214061436974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116994424628740248) (lf 9298023790048298139676) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106994141370981130044981282) (lf 134148203995172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 114360349671460) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805780629) (lf 112161125400648) (lf 10805780629) (lf 10805780629)) (node (lf 1026932878448541828) (lf 1116991671688036404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 1044942878508122180) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 1099005860212703268) (lf 3522871) (lf 3522871))) (node (node (lf 6509830161) (lf 8043483056850111528976) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 9150548936441364922432) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 111055640756236) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 882806693980307506) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 107212584845336) (lf 8117513257211776352326) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 9150449835259330035736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 860278798225293332) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 114359141744660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 1135006073083625524) (lf 10403094675) (lf 10403094675)) (node (lf 1532061) (lf 963856088607408156) (lf 1532061) (lf 1532061)) (node (lf 1876069) (lf 990896932522786854) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 101167015542820) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 138551552344136) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 9298276004821570879540) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314358860) (lf 1099000917913403462) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3195205) (lf 114361558679590) (lf 3195205) (lf 3195205))) (node (node (lf 6778429477) (lf 9297969740255699828752) (lf 6778429477) (lf 6778429477)) (node (lf 132505178595473) (lf 113256140750920) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980582645) (lf 882803388063301644) (lf 16980582645) (lf 16980582645)) (node (lf 3228021) (lf 990906279176929330) (lf 3228021) (lf 3228021)))) (node (node (node (lf 2885787659) (lf 1135014318682636312) (lf 990907380701823058) (lf 2885787659)) (node (lf 1098979476296319124) (lf 8855401009271242670104) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 122605479493652) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 936856484565254164) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931263069331474) (lf 1080971125167358006) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516143) (lf 864786790799114286) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 127558314950698) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 12348915748) (lf 3490073) (lf 3490073))) (node (node (lf 14832345237) (lf 119859854442586) (lf 14832345237) (lf 14832345237)) (node (lf 129207314784459) (lf 1080963973644025910) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 134154378182751) (lf 1974385) (lf 1974385)) (node (lf 3391821) (lf 1098992669428711462) (lf 3391821) (lf 3391821))) (node (node (lf 319525) (lf 1116971880478736400) (lf 319525) (lf 319525)) (node (lf 16309248211) (lf 1080976068271931468) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 1044942872669356044) (lf 16712130743) (lf 16712130743)) (node (lf 3506557) (lf 1098986073566904388) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 1098987173078532166) (lf 90117)) (node (lf 32438747488267) (lf 963849491537641488) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728709) (lf 8043744299713359953998) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 114362765885452) (lf 16577650871) (lf 16577650871))) (node (node (lf 111061010333835) (lf 878301993364799516) (lf 1098999269317050460) (lf 111061010333835)) (node (lf 11437512784544503480342) (lf 1116976278525444120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853197) (lf 14965620772) (lf 14832853197) (lf 14832853197)) (node (lf 974943) (lf 9002893894868871446548) (lf 974943) (lf 974943))) (node (node (lf 10537312403) (lf 864793393975787578) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 990889780932476978) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 990899676335603748) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 136350381572192) (lf 221207) (lf 221207)) (node (lf 8043708269824413548682) (lf 9298023806540972556346) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662171752) (lf 122609640243282) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 9003056034351061729318) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1204363) (lf 878301992559493136) (lf 1099005864776204392) (lf 1204363)) (node (lf 1974447) (lf 9297861658262689251352) (lf 1974447) (lf 1974447)) (node (lf 16443285653) (lf 1135039055815114848) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283577) (lf 1099005860212703244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154239495) (lf 1135014318951071772) (lf 3154239495) (lf 3154239495)) (node (lf 136901614297269) (lf 9297969746852769595420) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827035) (lf 115455096930340) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 8560280123490093989908) (lf 1827007) (lf 1827007))) (node (node (lf 14429642899) (lf 981890282822516800) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 7600923348458071916596) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 134155385372788) (lf 7584161865) (lf 7584161865)) (node (lf 3457327) (lf 127557308317732) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 7895891089861657165840) (lf 1564815) (lf 1564815)) (node (lf 114912724082885) (lf 918839883542921280) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986896947) (lf 101165002031116) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 1044942872669356074) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 1116999919636250640) (lf 1098992671441977412) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 819738699897421848) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 13959421964) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 828753600833699860) (lf 16980599027) (lf 16980599027))) (node (node (lf 14026940559) (lf 819754099167117364) (lf 14026940559) (lf 14026940559)) (node (lf 67623924949035) (lf 1116978477548503068) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 801731999512805414) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 1098969576328445988) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959660571) (lf 10939531336) (lf 3959660571) (lf 3959660571)) (node (lf 56630687883271) (lf 927840485727911988) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 1098986069003329604) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 114360349704230) (lf 3506491) (lf 3506491))) (node (node (lf 10805780625) (lf 6641611572038928285712) (lf 10805780625) (lf 10805780625)) (node (lf 114912858300559) (lf 9150666030031676768320) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867109) (lf 7248052236) (lf 68727597867109) (lf 68727597867109)) (node (lf 3260781) (lf 101167016017970) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1677860871) (lf 963877532842246168) (lf 9003002008747719229510) (lf 1677860871)) (node (lf 64324987297813) (lf 1116976278525247512) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 882786897200971796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 936846588960456724) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12013756563) (lf 100066497462326) (lf 12013756563) (lf 12013756563)) (node (lf 1581213) (lf 1080949679992864796) (lf 1581213) (lf 1581213)) (node (lf 7852630117) (lf 122606687453222) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 990889780730806308) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 113262784675918) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1044957722653294666) (lf 7449927727) (lf 7449927727)) (node (lf 3162439) (lf 1098979475289178150) (lf 3162439) (lf 3162439))) (node (node (lf 3691307015) (lf 7527136352371890192400) (lf 3691307015) (lf 3691307015)) (node (lf 131955422773392) (lf 1080983764853276744) (lf 131955422773392) (lf 131955422773392)) (node (lf 9298276040563618513076) (lf 111063023042572) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3375481) (lf 8560280139982768406578) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 107212852977692) (lf 1098989372101787722) (lf 155659)) (node (lf 25841409253391) (lf 1116971880478933008) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482323) (lf 9298140911126400680014) (lf 16443482323) (lf 16443482323)) (node (lf 1693423836756623476) (lf 1098989367538040844) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9887580933094851559428) (lf 878307490923020316) (lf 8560280157574954451026) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 6641611578635998052380) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733389981) (lf 14966784036) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 8560181044298291658772) (lf 2105583) (lf 2105583))) (node (node (lf 12147957909) (lf 107214866743354) (lf 12147957909) (lf 12147957909)) (node (lf 1441222253865320480) (lf 1135002771931070510) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 114362497417252) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 1117024659922944112) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 918836585008037946) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 122610311331932) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293523) (lf 114361155076138) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597587) (lf 878307490117713936) (lf 8117459212916736180292) (lf 1597587)) (node (lf 1974465) (lf 7600842268271616311320) (lf 1974465) (lf 1974465)) (node (lf 47834326425623) (lf 14966784063) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018089) (lf 101165002162196) (lf 17249018089) (lf 17249018089))) (node (node (lf 9731956871) (lf 878301994572759086) (lf 9731956871) (lf 9731956871)) (node (lf 106115288703129) (lf 7527136358968959959068) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348640) (lf 122610311200804) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067569) (lf 1098959680724369428) (lf 8658067569) (lf 8658067569))) (node (node (lf 7896026202252887867526) (lf 1080969474624847936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953940561512800755778) (lf 8855301945472603127860) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803301) (lf 114362363183167) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227955) (lf 1044950569250865188) (lf 3227955) (lf 3227955))) (node (node (lf 2214830097) (lf 9150269686876188377104) (lf 2214830097) (lf 2214830097)) (node (lf 990906280989769924) (lf 7896134310629814681664) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577896691) (lf 1044916484389896204) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 1044946171204288554) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 878297595049787416) (lf 1044942872938086468) (lf 188423)) (node (lf 133602945179827) (lf 864774696171208728) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 127556167467020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 8117315071340380995604) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 918833290969448500) (lf 1543675923) (lf 1543675923)) (node (lf 16845856947) (lf 8043699236229295472668) (lf 16845856947) (lf 16845856947)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 111055640805412) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 131952334995528) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 9150566944242804670516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478797) (lf 990900776048754758) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408193) (lf 936846590168416294) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 9297942718657935556624) (lf 303139) (lf 303139)) (node (lf 8781650092566125297862) (lf 963882476215304264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724918087124272316468) (lf 114360349671436) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3375473) (lf 8560172053591711318066) (lf 3375473) (lf 3375473)))) (node (node (node (lf 139269) (lf 107212585041944) (lf 114362766164042) (lf 139269)) (node (lf 134702591025331) (lf 9298077831044803428376) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057755) (lf 114359142178836) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 882806691967041556) (lf 17249050869) (lf 17249050869))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 2072757) (lf 9298239962830412316700) (lf 2072757) (lf 2072757)) (node (lf 7852564517) (lf 122607492284458) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 107764488110116) (lf 3457297) (lf 3457297))) (node (node (lf 10477894764999764770828) (lf 981902379597906006) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291233317385855918146) (lf 9298023804341949300790) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 115462680338514) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 9002893904764476096550) (lf 3342663) (lf 3342663))) (node (node (lf 127005875364007) (lf 8855301925681393827856) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 138546787385416) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 127555697704972) (lf 8121147479) (lf 8121147479)) (node (lf 3506553) (lf 891820490707484740) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 107215269134371) (lf 134154378739828) (lf 1138821)) (node (lf 11142328850567594819598) (lf 6420169582758764707864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810629) (lf 9298140915524447191126) (lf 1810629) (lf 1810629)) (node (lf 136905775554793) (lf 13959528460) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887797112474035109892) (lf 963877533110681628) (lf 9003056058540317540434) (lf 9887797112474035109892)) (node (lf 135801968320663) (lf 7084360458003596869660) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 108864469516324) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 909808495837659156) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 105564055601216) (lf 1237015) (lf 1237015)) (node (lf 2105537) (lf 963865984212058158) (lf 2105537) (lf 2105537)) (node (lf 1908841) (lf 122609103994954) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 1098987168514752548) (lf 3326245) (lf 3326245))) (node (node (lf 1826977) (lf 5756068777307456864272) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 927847081589669952) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952553) (lf 1099005865245966440) (lf 17248952553) (lf 17248952553)) (node (lf 3359067) (lf 111063023042602) (lf 3359067) (lf 3359067)))) (node (node (node (lf 172037) (lf 918841536031588368) (lf 8117477227315245695044) (lf 172037)) (node (lf 1466419) (lf 7084360455804573614104) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 6375637004) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 114359141695508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745222791) (lf 107214061240366) (lf 11745222791) (lf 11745222791)) (node (lf 864792845495992472) (lf 864776896805077020) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 876645) (lf 7248535588) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 882796790993436708) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268893333) (lf 1135012670153392192) (lf 10268893333) (lf 10268893333)) (node (lf 11953940561512599404548) (lf 981883680853655604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355080093924) (lf 1004418178778546244) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359031) (lf 120953527566372) (lf 3359031) (lf 3359031))) (node (node (lf 4362346521) (lf 7084252365015470014480) (lf 4362346521) (lf 4362346521)) (node (lf 120960239378628) (lf 8043744292016778559552) (lf 120960239378628) (lf 120960239378628)) (node (lf 16577880275) (lf 12348325900) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 1044956066809085994) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764917767) (lf 864780748853870616) (lf 1044949476047650886) (lf 4764917767)) (node (lf 8929061901273753084066) (lf 8043645190834743672856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733373595) (lf 134148203995148) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 801722100888190996) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570224147) (lf 107214464090164) (lf 5570224147) (lf 5570224147)) (node (lf 12953542837) (lf 7896134290838605381660) (lf 12953542837) (lf 12953542837)) (node (lf 1990851) (lf 945860936248999974) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 127550328487972) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 136350381572168) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 1135006070466150452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429734148749317144652) (lf 108858899685446) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522881) (lf 9002812839971183280166) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 810727104206766096) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 1117004865827602504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 1098969576328445964) (lf 16712114419) (lf 16712114419)) (node (lf 3506545) (lf 8560181060790966075442) (lf 3506545) (lf 3506545)))) (node (node (node (lf 598041) (lf 1134990677302861848) (lf 1044946171472969802) (lf 598041)) (node (lf 12416622741) (lf 9298086838244058185752) (lf 12416622741) (lf 12416622741)) (node (lf 68725718605853) (lf 1044940126843371540) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 1098979474081218580) (lf 1056891) (lf 1056891))) (node (node (lf 29139004465157) (lf 100066497658934) (lf 29139004465157) (lf 29139004465157)) (node (lf 532543) (lf 810743596881182766) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 120952655151146) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 115461069619236) (lf 3293461) (lf 3293461))) (node (node (lf 14832345243) (lf 1117010368419266646) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 1116992771199664182) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 127558315802728) (lf 16040911023) (lf 16040911023)) (node (lf 3260747) (lf 990906278371622950) (lf 3260747) (lf 3260747))) (node (node (lf 1035923583015338118) (lf 963849490866438160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512453668770955282) (lf 963882476886474828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 909834881834975244) (lf 16712130803) (lf 16712130803)) (node (lf 3375485) (lf 990899682509815876) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 878285499884830736) (lf 1044956072177893468) (lf 1138823)) (node (lf 131403384938639) (lf 7895909108658213191704) (lf 131403384938639) (lf 131403384938639)) (node (lf 1613973) (lf 1080983764853325914) (lf 1613973) (lf 1613973)) (node (lf 136905775456441) (lf 115455969345548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154255887) (lf 107212853477404) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 8043591149838238384156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 122609103093796) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 114359142285332) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 927847087293972544) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 7084387492795500675124) (lf 581699) (lf 581699)) (node (lf 62129454227529) (lf 127556168122472) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309867) (lf 111057922768932) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 7084234350616960499728) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 1080969471201968192) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 134155384815724) (lf 1990771) (lf 1990771)) (node (lf 3539291) (lf 127555697705002) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 89619862126608) (lf 945870284111102020) (lf 2483134469)) (node (lf 63225878454323) (lf 810731502253277208) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761433) (lf 14966784012) (lf 1761433) (lf 1761433)) (node (lf 8389615707) (lf 81371108507668) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780440) (lf 918820090991411228) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892581) (lf 134155384815652) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 945847186716147748) (lf 8657838145) (lf 8657838145))) (node (node (lf 12416393365) (lf 112163272884296) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1044942872669577284) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 134148204101668) (lf 3359035) (lf 3359035))) (node (node (lf 6510092321) (lf 702640713149677584) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 9298122889031309770816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 13958938636) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 891813893235064882) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 918823944382414872) (lf 8560235114981610897478) (lf 11208417415)) (node (lf 1482805) (lf 9298023787849274884120) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 1004393986301149204) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 1098959680723828756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 2072763) (lf 9298122869240100470812) (lf 2072763) (lf 2072763)) (node (lf 7315726437) (lf 1004423674323501094) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 882803388063301668) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 963882483530252364) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 837769591081353270) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 122609506795594) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 945857087958302758) (lf 3227973) (lf 3227973))) (node (node (lf 10773348927598900822020) (lf 819734301850910736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 132505178579089) (lf 1117005965339246664) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114405) (lf 114361155076108) (lf 16712114405) (lf 16712114405)) (node (lf 3277173) (lf 1044949474705473586) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033271307) (lf 783715955829489692) (lf 1044950576230367314) (lf 5033271307)) (node (lf 1499191) (lf 9298122867041077215256) (lf 1499191) (lf 1499191)) (node (lf 68725718491165) (lf 1099000914557960212) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 7748515297854340235284) (lf 1007735) (lf 1007735))) (node (node (lf 10182836929063844724740) (lf 1116992774085738550) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 122607895986226) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 134152767569956) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 1117012567442522202) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410282221707) (lf 1116992771199860790) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856946281) (lf 990907373118521426) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 9002956955159259398182) (lf 3359055) (lf 3359055))) (node (node (lf 7046750245) (lf 1134986279256653840) (lf 7046750245) (lf 7046750245)) (node (lf 14698569875) (lf 1117004865827766348) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 107759387836428) (lf 16577880279) (lf 16577880279)) (node (lf 3539325) (lf 114362498351174) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 990902981044699210) (lf 155653)) (node (lf 10994736874783047434250) (lf 981863890047156240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2007251) (lf 963883576398102606) (lf 2007251) (lf 2007251)) (node (lf 2039929) (lf 990902974870536204) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559947) (lf 837759151358033948) (lf 127557308350568) (lf 15944059559947)) (node (lf 101717107957927) (lf 1134990677303361560) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 105015306240036) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 936857584076898324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 99516339658901) (lf 878307492936286266) (lf 99516339658901) (lf 99516339658901)) (node (lf 175926223028256) (lf 918829986596061230) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257831) (lf 1044940128856637490) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 1044942872669356068) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 136352529055840) (lf 221199) (lf 221199)) (node (lf 8634004080183119200394) (lf 927843783054786618) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 1099000918718709842) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195219) (lf 1098969576329019430) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1335435) (lf 837759150552727568) (lf 134152767570028) (lf 1335435)) (node (lf 16174817455) (lf 6641611576436974796824) (lf 16174817455) (lf 16174817455)) (node (lf 1098999269451923604) (lf 1135043453861691488) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114409) (lf 134148204101644) (lf 16712114409) (lf 16712114409))) (node (node (lf 5301723143) (lf 810743601377476654) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719513) (lf 7084369465202851627036) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 122609640030244) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 990873289130475540) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 1004411581708681284) (lf 8121032777) (lf 8121032777)) (node (lf 3506479) (lf 13959528484) (lf 3506479) (lf 3506479))) (node (node (lf 1826959) (lf 8043465042451602014224) (lf 1826959) (lf 1826959)) (node (lf 121510062301387) (lf 8855355995265201438784) (lf 121510062301387) (lf 121510062301387)) (node (lf 8255332435) (lf 882786895388639244) (lf 8255332435) (lf 8255332435)) (node (lf 3408225) (lf 114362497417258) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 8560235113882099269700) (lf 13221666949)) (node (lf 92487031319405306755432466) (lf 819738701508034584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 115455096930316) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 7231871355800711905300) (lf 16980599019) (lf 16980599019))) (node (node (lf 14027071633) (lf 864790095440904244) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909018) (lf 1134992876326420508) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 1004400584578973734) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 97859890659364) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107144219) (lf 6443040835) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768226848834) (lf 9150512901047276126260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 1099000917779185732) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 1044926379994726438) (lf 3522875) (lf 3522875))) (node (node (lf 12953329817) (lf 6862972500923845558288) (lf 12953329817) (lf 12953329817)) (node (lf 131405666967751) (lf 9298239982621621616704) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867061) (lf 134148203511820) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309933) (lf 1098979476094484530) (lf 3309933) (lf 3309933)))) (node (node (node (lf 139271) (lf 981874339165716504) (lf 1044943972449714246) (lf 139271)) (node (lf 1387172460461588500) (lf 1134990677303164952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956382669815962) (lf 1004410478975811604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900700) (lf 8117369114535909539860) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14161240211) (lf 107214598111286) (lf 14161240211) (lf 14161240211)) (node (lf 2072769) (lf 1116978477548699676) (lf 2072769) (lf 2072769)) (node (lf 7315693637) (lf 1098983323579875366) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 1044932977064558628) (lf 3260685) (lf 3260685))) (node (node (lf 51129237069845) (lf 1117005968225271886) (lf 51129237069845) (lf 51129237069845)) (node (lf 50033081294923) (lf 864791190456238134) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 111057922941002) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 7453367402570055188518) (lf 3211591) (lf 3211591))) (node (node (lf 6912663591) (lf 7896071233846752313360) (lf 6912663591) (lf 6912663591)) (node (lf 131955422757008) (lf 1135026961187029064) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023543) (lf 13960151052) (lf 2023543) (lf 2023543)) (node (lf 3424633) (lf 9003001997752602951730) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 89620667195420) (lf 120960239206492) (lf 286739)) (node (lf 61026049810471) (lf 1134986279256850448) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787605) (lf 1080977167783559246) (lf 14832787605) (lf 14832787605)) (node (lf 1693419988264583272) (lf 115462680231948) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000833945388945089052676) (lf 89620667236380) (lf 990907373990936658) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 7084333436405832597532) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 107764957872164) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 9002902902068126203924) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 1080966176089964602) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 918829987938271278) (lf 1581241) (lf 1581241)) (node (lf 16577781927) (lf 107764488331332) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 990900775847247908) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 927843784262795322) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345)) (node (lf 3342675) (lf 1098976173398310954) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7158066364012550996100) (lf 89619861930000) (lf 891820485607211076) (lf 7158066364012550996100)) (node (lf 1974417) (lf 7895990173451506008088) (lf 1974417) (lf 1974417)) (node (lf 12618104422856248672278) (lf 127558314950719) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185273) (lf 882786895388770324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 13892722831) (lf 13892722831)) (node (lf 136902151184565) (lf 7600923335263932383260) (lf 136902151184565) (lf 136902151184565)) (node (lf 12987084341976450695200) (lf 127556167467044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 91262283989028) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 11953832472922519257092) (lf 9150449850652492824628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664621465828) (lf 114362363404356) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277107) (lf 115455969345572) (lf 3277107) (lf 3277107))) (node (node (lf 4362346525) (lf 9297843639466133225488) (lf 4362346525) (lf 4362346525)) (node (lf 114362968260804) (lf 927847082797678656) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846332147) (lf 81371108376588) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 1098989367538040874) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 810737553325326360) (lf 9003056050843736145988) (lf 319495)) (node (lf 102816619585683) (lf 7527136356769936703512) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 127558314950668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 8560036929110215540756) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 927840490224205876) (lf 1812111379) (lf 1812111379)) (node (lf 16845856923) (lf 918820092333621276) (lf 16845856923) (lf 16845856923)) (node (lf 1990891) (lf 1004411579695415334) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 13958987812) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 131948912115779) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 9298140896832749518900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 1004423676470984774) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 7748434242956652068902) (lf 3440961) (lf 3440961))) (node (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 981896874993221704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781798452) (lf 990883183660941324) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3441009) (lf 882803390747803698) (lf 3441009) (lf 3441009)))) (node (node (node (lf 204817) (lf 1080971123154092056) (lf 8117513259410799607882) (lf 204817)) (node (lf 12148170901) (lf 7896134288639582126104) (lf 12148170901) (lf 12148170901)) (node (lf 53332555816989) (lf 945837291984273428) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 114361558532116) (lf 17249050845) (lf 17249050845))) (node (node (lf 15944596496403) (lf 963877534855512118) (lf 15944596496403) (lf 15944596496403)) (node (lf 2072733) (lf 9298275991627431346204) (lf 2072733) (lf 2072733)) (node (lf 6778560549) (lf 14966784042) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 108863999754276) (lf 3490065) (lf 3490065))) (node (node (lf 10478164982626875818004) (lf 117658683703382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99739700883462732043010058) (lf 918834384642572342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 122609641062482) (lf 16175194287) (lf 16175194287)) (node (lf 3424585) (lf 8560199068592405823526) (lf 3424585) (lf 3424585))) (node (node (lf 127005875298439) (lf 9150449830861283524624) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470512453668972421186) (lf 1135039055815114824) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 12348915724) (lf 8121147447) (lf 8121147447)) (node (lf 3539321) (lf 909834889216999492) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 13087014947) (lf 1044950574619754578) (lf 1204357)) (node (lf 11745419407) (lf 7084252369413516525592) (lf 11745419407) (lf 11745419407)) (node (lf 2007261) (lf 1080981565830070358) (lf 2007261) (lf 2007261)) (node (lf 16712130805) (lf 134154378182668) (lf 16712130805) (lf 16712130805))) (node (node (lf 9887797112474236461060) (lf 981870486713819164) (lf 1044956067077619804) (lf 9887797112474236461060)) (node (lf 7010591510958326464662) (lf 810733699665920028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053652125) (lf 122608834625572) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 945870280889876500) (lf 2056415) (lf 2056415))) (node (node (lf 1677910023) (lf 107215269199936) (lf 1677910023) (lf 1677910023)) (node (lf 12953526433) (lf 1080959575597514798) (lf 12953526433) (lf 12953526433)) (node (lf 62129454243913) (lf 14966980792) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424553) (lf 945866977925742628) (lf 3424553) (lf 3424553))) (node (node (lf 1269911) (lf 6420151563962208682000) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 963875879145504832) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145169) (lf 1099005860212703327) (lf 16175145169) (lf 16175145169)) (node (lf 3391835) (lf 13960151082) (lf 3391835) (lf 3391835)))) (node (node (node (lf 303109) (lf 963859940119330832) (lf 8560199085085080240196) (lf 303109)) (node (lf 32439284441139) (lf 810731500642664472) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430036119) (lf 14965571596) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 945837291111481364) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 13892706439) (lf 13892706439)) (node (lf 1116998273120780468) (lf 8855301932278463594524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 14966161444) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 891803990382395428) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416393367) (lf 1135012667535679552) (lf 12416393367) (lf 12416393367)) (node (lf 15369609413) (lf 98962489540660) (lf 15369609413) (lf 15369609413)) (node (lf 136355549880550) (lf 990899676537126980) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424567) (lf 1098999263142838308) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 702640711539064848) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 963875879816708160) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 107756703219724) (lf 16577880243) (lf 16577880243)) (node (lf 3228003) (lf 127550597431338) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4765048839) (lf 878307490654584856) (lf 114362497728582) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 864774697781821464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139035) (lf 105013292859412) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 101165002211348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 1080962874132037667) (lf 5570453523) (lf 5570453523)) (node (lf 1581243) (lf 927827291588378652) (lf 1581243) (lf 1581243)) (node (lf 1990819) (lf 945847187588923430) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 7248101412) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 136352529055816) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 9150666023434607001652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408012) (lf 122608834936902) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 8855247882485865283600) (lf 1466531) (lf 1466531)) (node (lf 132505178595533) (lf 1135019264605519944) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980549875) (lf 111055640805388) (lf 16980549875) (lf 16980549875)) (node (lf 3539313) (lf 9002902918560800620594) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205143287027253252) (lf 1134996726496591896) (lf 9003056054142271029322) (lf 9740205143287027253252)) (node (lf 16443187381) (lf 8043744270026546003992) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057741) (lf 1044957719029415956) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 7305793440084505690132) (lf 1056887) (lf 1056887))) (node (node (lf 83417800140907063963435012) (lf 107214598307894) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516155) (lf 9297969756748374245422) (lf 516155) (lf 516155)) (node (lf 134155989721284) (lf 122610311200810) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326229) (lf 120958627840036) (lf 3326229) (lf 3326229))) (node (node (lf 10805813397) (lf 1135024766928781398) (lf 10805813397) (lf 10805813397)) (node (lf 129206509478091) (lf 918834385984782390) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 13959528543) (lf 16040714415) (lf 16040714415)) (node (lf 3293515) (lf 1044949473900167206) (lf 3293515) (lf 3293515))) (node (node (lf 1035927981061849222) (lf 79171280240656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 981896875395989580) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 114362363183116) (lf 16712130791) (lf 16712130791)) (node (lf 3391869) (lf 1044942878038360132) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 878287698908119056) (lf 120958627971164) (lf 1204359)) (node (lf 1071961176664227982) (lf 8043483061248158040088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2007189) (lf 1135026961187078234) (lf 2007189) (lf 2007189)) (node (lf 16712130745) (lf 1044956066809085964) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 810733701276532764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 13960208420) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1098992668220751892) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 927848738507571264) (lf 10268893319) (lf 10268893319)) (node (lf 614467) (lf 8855274923874838855732) (lf 614467) (lf 614467)) (node (lf 66527500738633) (lf 127558315606120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326251) (lf 1098989367538040868) (lf 3326251) (lf 3326251))) (node (node (lf 1237135) (lf 684626313029550096) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 1116998268757803072) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 81366276538380) (lf 7852679251) (lf 7852679251)) (node (lf 3244381) (lf 134152767569962) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630618117) (lf 107212048171024) (lf 990906280384888900) (lf 4630618117)) (node (lf 32439284424723) (lf 9150395792063801491480) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711868569) (lf 107758515421196) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 1098959680723779604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973581) (lf 1116988376039227438) (lf 1140973581) (lf 1140973581)) (node (lf 1116998273120764056) (lf 981870486714122268) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1925349) (lf 105014500868134) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 990883183660941348) (lf 17249050873) (lf 17249050873))) (node (node (lf 12416458905) (lf 117660831105096) (lf 12416458905) (lf 12416458905)) (node (lf 47834058006599) (lf 918833286473154612) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 1044957722250641476) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 801731996492840998) (lf 3391803) (lf 3391803))) (node (node (lf 10805813401) (lf 8855139796094808195088) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 9298140903429819285568) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 115454224138252) (lf 2007157) (lf 2007157)) (node (lf 3211625) (lf 114361558777906) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 918841536568459288) (lf 945864780647383110) (lf 13355901063)) (node (lf 29140480991253) (lf 918817891968155672) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 122605478952980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 828760197903564820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 14161191059) (lf 14161191059)) (node (lf 16980074653) (lf 981870487116922908) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 1044940128051331110) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 891810587452260388) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 112163273048140) (lf 14698373275) (lf 14698373275)) (node (lf 7047028807) (lf 7527109351664846848054) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 945866978798223434) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 990893084232089638) (lf 3260741) (lf 3260741))) (node (node (lf 1368103) (lf 7084387473004291375120) (lf 1368103) (lf 1368103)) (node (lf 131955422773452) (lf 117654187327560) (lf 131955422773452) (lf 131955422773452)) (node (lf 16712114357) (lf 1098976173398310924) (lf 16712114357) (lf 16712114357)) (node (lf 3309941) (lf 114361155551282) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2885804043) (lf 878297595318222876) (lf 1098993771758911570) (lf 2885804043)) (node (lf 65424633258007) (lf 981868288093667352) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492374438441861196) (lf 105014500835364) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007727) (lf 8117450179329202356244) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931262867980292) (lf 1116999922186387510) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564859) (lf 864786792409727022) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1004410480989077554) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 891820483057057828) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 1135026965952036954) (lf 270359) (lf 270359)) (node (lf 129206375243915) (lf 9150666024534118629430) (lf 129206375243915) (lf 129206375243915)) (node (lf 70926084186217) (lf 1044950569250971730) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440975) (lf 8560280133385698639910) (lf 3440975) (lf 3440975))) (node (node (lf 860199) (lf 918813495263854608) (lf 860199) (lf 860199)) (node (lf 133605092909203) (lf 1135019264605683788) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 1098986069003108364) (lf 16577880247) (lf 16577880247)) (node (lf 3359103) (lf 990900782021443654) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 1044946176573243466) (lf 286725)) (node (lf 10994736881380117200906) (lf 9298140877041540218896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728661) (lf 9298122896727891165262) (lf 1728661) (lf 1728661)) (node (lf 13872528070710259515496) (lf 1044946171204288524) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42333143932939) (lf 878304192388087836) (lf 1099005866386817128) (lf 42333143932939)) (node (lf 101717107957911) (lf 9298239960631389061144) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 122607492284452) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 7748524305053594992660) (lf 2105595) (lf 2105595))) (node (node (lf 10537345173) (lf 981891933633462330) (lf 10537345173) (lf 10537345173)) (node (lf 175930450911294) (lf 95663954657326) (lf 175930450911294) (lf 175930450911294)) (node (lf 16040911047) (lf 1044957721042681906) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 107759387836452) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 138549404860512) (lf 188431) (lf 188431)) (node (lf 8634058123378647646346) (lf 102261024423994) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723048) (lf 1044957723861254236) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227987) (lf 101167015542826) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1597579) (lf 864780748316999696) (lf 936857587298123844) (lf 1597579)) (node (lf 16174669969) (lf 6862972505321892069400) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 747678904554389524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301985295) (lf 810743594935025710) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 7084387479601361141788) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 120959097602084) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 1044916484659019796) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 105564055797824) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 8043645206227906461748) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 909834883244310596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522863) (lf 134154378182692) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140627507527822) (lf 684626314640162832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 9150503900445091135552) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255332403) (lf 909808493555515404) (lf 8255332403) (lf 8255332403)) (node (lf 3440993) (lf 1044943972181000234) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13154549893) (lf 878287699444989976) (lf 8560280149878373056580) (lf 13154549893)) (node (lf 102816619602099) (lf 7084387477402337886232) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694859) (lf 120952655151116) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 936839991890591764) (lf 16980599003) (lf 16980599003))) (node (node (lf 114359947894926) (lf 878307492533633076) (lf 114359947894926) (lf 114359947894926)) (node (lf 11585104751532957843482) (lf 7600977378459460927516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 105015709843494) (lf 1990887) (lf 1990887)) (node (lf 1157563659344281792) (lf 12348375076) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3959644171) (lf 13087014984) (lf 3959644171) (lf 3959644171)) (node (lf 98530627489893313900199942) (lf 981883681256456244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 137454927306954) (lf 945864779774967878) (lf 137454927306954) (lf 137454927306954)) (node (lf 3350935) (lf 1098969576328478758) (lf 3350935) (lf 3350935))) (node (node (lf 864779649611399312) (lf 783705506442493968) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 114912858267791) (lf 9298276011418640646208) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306044981) (lf 801731996492808204) (lf 66528306044981) (lf 66528306044981)) (node (lf 3342701) (lf 7305793456577180106802) (lf 3342701) (lf 3342701)))) (node (node (node (lf 204807) (lf 981891931351760920) (lf 9003056051943247773766) (lf 204807)) (node (lf 12416622771) (lf 8043699234030272217112) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 1004411578487455764) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 8560090972305744085012) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161436819) (lf 918834390481076278) (lf 14161436819) (lf 14161436819)) (node (lf 16980123805) (lf 1134992876326617116) (lf 16980123805) (lf 16980123805)) (node (lf 7315693605) (lf 1098969576328912934) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 97863783039012) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1117005970372755534) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829174317131) (lf 8855301946572114755638) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194347) (lf 122609103372362) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 936856485773213734) (lf 3260743) (lf 3260743))) (node (node (lf 56628540137479) (lf 8043645186436697161744) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728595) (lf 131948912312392) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 115461069619212) (lf 8121147507) (lf 8121147507)) (node (lf 3449251) (lf 9003056040948131495986) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966985793588) (lf 127557308973160) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 9150666003643397701648) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443400389) (lf 1117005965339394126) (lf 16443400389) (lf 16443400389)) (node (lf 1693423836756623464) (lf 120960238452748) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9887797105876965343236) (lf 107212853280796) (lf 9003002015344788996178) (lf 9887797105876965343236)) (node (lf 100617327796375) (lf 783712101901647900) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 107758515421220) (lf 16980353229) (lf 16980353229)) (node (lf 2105535) (lf 8117477200926966628372) (lf 2105535) (lf 2105535))) (node (node (lf 12147990677) (lf 1116994973108994106) (lf 12147990677) (lf 12147990677)) (node (lf 17248559289) (lf 7896134300734210031662) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 122608701341764) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 1044943972181000228) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 1135043456478969976) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 1080966172667281466) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194321) (lf 127556167499880) (lf 16175194321) (lf 16175194321)) (node (lf 3424599) (lf 107764488110122) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 107212047974416) (lf 9002902928456405270596) (lf 1089541)) (node (lf 16174817425) (lf 783709904489005080) (lf 16174817425) (lf 16174817425)) (node (lf 12618104422856248573974) (lf 81370235961356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018041) (lf 891794094777729044) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 136901614280857) (lf 7896071240443822080028) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695200) (lf 127558314950692) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 801731996492808228) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797333) (lf 1116998271643877440) (lf 2214797333) (lf 2214797333)) (node (lf 97926681079912863791333380) (lf 9298023803242437673012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465828) (lf 122609506746436) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326259) (lf 1098993765584617508) (lf 3326259) (lf 3326259))) (node (node (lf 6509830173) (lf 6420169578360718196752) (lf 6509830173) (lf 6509830173)) (node (lf 120960239378634) (lf 9150512907644345892928) (lf 120960239378634) (lf 120960239378634)) (node (lf 16443662547) (lf 91262015537164) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 127557308317738) (lf 3539297) (lf 3539297)))) (node (node (node (lf 581639) (lf 819744752580083736) (lf 1098986069003436100) (lf 581639)) (node (lf 133603213631667) (lf 7600923333064909127704) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 7248535564) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 747678909252026388) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 963869287243235380) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 9150503880653881835548) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 115454224187428) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 131954482479176) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 1080962874132398132) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930637) (lf 1044943978019749958) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 8117369124431514189862) (lf 3473729) (lf 3473729))) (node (node (lf 352291) (lf 810727102596153360) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 112156629106760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250566708) (lf 1044926379994693644) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3457393) (lf 9002893911361545863218) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899151889) (lf 1116982327987077144) (lf 8560280153176907939914) (lf 4899151889)) (node (lf 16443154611) (lf 927825092565123096) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605901) (lf 1004418175557320724) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980549853) (lf 1044936278552674324) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944596496389) (lf 981884785264377910) (lf 15944596496389) (lf 15944596496389)) (node (lf 1135012671697354908) (lf 6862999539014284247086) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16443580645) (lf 107758515421226) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 111063023042596) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875817996) (lf 117660831187030) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291179273090748661770) (lf 963870381587365942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 120960238477404) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 9002920926362240368678) (lf 3162443) (lf 3162443))) (node (node (lf 819750800901554310) (lf 9298023783451228373008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470404365078690807826) (lf 1135043453861691464) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 134152767569932) (lf 7986798647) (lf 7986798647)) (node (lf 3187075) (lf 114362364133444) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 136352529055779) (lf 115461069832274) (lf 1335429)) (node (lf 16040452263) (lf 702645109585575960) (lf 16040452263) (lf 16040452263)) (node (lf 1810581) (lf 1135024762163822678) (lf 1810581) (lf 1810581)) (node (lf 136905775554745) (lf 990907372917112844) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1171471) (lf 981891931620196380) (lf 9003056064037875679324) (lf 1171471)) (node (lf 9076653869361651925158) (lf 7527082315773431414812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 111063492804644) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056383) (lf 990906277163663380) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 918839888039215168) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 1116988373153349678) (lf 1597507) (lf 1597507)) (node (lf 7584161895) (lf 122609640865874) (lf 7584161895) (lf 7584161895)) (node (lf 3162411) (lf 990902974870536228) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 6641512492847125954576) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 981890277923422272) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952529) (lf 1099005867393450088) (lf 17248952529) (lf 17248952529)) (node (lf 3440987) (lf 115461069619242) (lf 3440987) (lf 3440987)))) (node (node (node (lf 565253) (lf 963877532305375248) (lf 909834884116725828) (lf 565253)) (node (lf 63225610018867) (lf 7527082313574408159256) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 105014500835340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 990873288056274964) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 95668451147822) (lf 13892968591) (lf 13892968591)) (node (lf 9150449853405433594008) (lf 9150449837458353291292) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 942187) (lf 134153237332004) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 909818389160312868) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349909) (lf 1135014321366990912) (lf 101715631349909) (lf 101715631349909)) (node (lf 13758931077) (lf 1080962874132201524) (lf 13758931077) (lf 13758931077)) (node (lf 136355549880548) (lf 1004423676336767044) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506487) (lf 127550597431332) (lf 3506487) (lf 3506487))) (node (node (lf 4362346513) (lf 7526974222785304559632) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 8855401031261475225664) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 108856349065228) (lf 16846315731) (lf 16846315731)) (node (lf 3260771) (lf 1099005860212703274) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 89620398800920) (lf 1098992671576195142) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 8855301930079440338968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 122605478903828) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 909808493555695636) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1080962874132160564) (lf 10134659219) (lf 10134659219)) (node (lf 1532085) (lf 8043744272225569259548) (lf 1532085) (lf 1532085)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 134148203560996) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 138549404860488) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590604) (lf 1098987168514957382) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821))) (node (node (lf 3557072901) (lf 9150395787665754980368) (lf 3557072901) (lf 3557072901)) (node (lf 114912858316945) (lf 963883575726948424) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104933028069) (lf 101167015542796) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178869) (lf 8117477217419641045042) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1138699) (lf 1134990677303123992) (lf 1098989367538319434) (lf 1138699)) (node (lf 16443154581) (lf 963853889584152600) (lf 16443154581) (lf 16443154581)) (node (lf 53332555702301) (lf 81371108990996) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 7453367392674450538516) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 1080963977066709046) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 837765193034842158) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 127556167467050) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 127555697704996) (lf 3424537) (lf 3424537))) (node (node (lf 14832378013) (lf 119857706958938) (lf 14832378013) (lf 14832378013)) (node (lf 113813212455051) (lf 8855401025763917086774) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 134154378182719) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342667) (lf 114360350244902) (lf 3342667) (lf 3342667))) (node (node (lf 8486322024707295297670) (lf 1080943082922901520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309215443) (lf 9298140910026889052236) (lf 16309215443) (lf 16309215443)) (node (lf 16712130775) (lf 990899676335603724) (lf 16712130775) (lf 16712130775)) (node (lf 3416479) (lf 107764488437828) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 878300893047848976) (lf 1098999267706437724) (lf 1335431)) (node (lf 1581231) (lf 702645111196188696) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 9298239996915272777818) (lf 16443482309) (lf 16443482309)) (node (lf 141303956283625) (lf 120953527566348) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154239499) (lf 1116999920441557020) (lf 3154239499) (lf 3154239499)) (node (lf 106115288719541) (lf 8855247889082935050268) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 14966980644) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8117513229723985657876) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 963875884313002048) (lf 12282175639) (lf 12282175639)) (node (lf 680003) (lf 864790089333997620) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 14966784108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 115462680231972) (lf 3359023) (lf 3359023))) (node (node (lf 1564823) (lf 7526956208386795044880) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 1135012667535720512) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 747678904554258444) (lf 7852679219) (lf 7852679219)) (node (lf 3277149) (lf 891820483057057834) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2483200005) (lf 1080971122617221136) (lf 1044949475913433156) (lf 2483200005)) (node (lf 63225610002451) (lf 9297969744653746339864) (lf 63225610002451) (lf 63225610002451)) (node (lf 2039961) (lf 122608700391436) (lf 2039961) (lf 2039961)) (node (lf 8255332443) (lf 747678904822841364) (lf 8255332443) (lf 8255332443))) (node (node (lf 2214731789) (lf 1116999921649516590) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 85768350007324) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 122606686912550) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 1044926379994693668) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635278484) (lf 119859854393416) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 56630151028807) (lf 9150503893848021368884) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960491) (lf 107759388057668) (lf 7449960491) (lf 7449960491)) (node (lf 3440955) (lf 101166210170918) (lf 3440955) (lf 3440955))) (node (node (lf 10805813393) (lf 9150287701274697891856) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300615) (lf 1080969471202164800) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867123) (lf 120952453365772) (lf 68727597867123) (lf 68727597867123)) (node (lf 3178861) (lf 990893085037396018) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13356032135) (lf 927831143637172248) (lf 8560280150977884684358) (lf 13356032135)) (node (lf 64324987412517) (lf 963853888912949272) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 1004400583371014164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 7231925398996240449556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 1581237) (lf 8855419025868775440412) (lf 1581237) (lf 1581237)) (node (lf 7047258181) (lf 1044957720237375526) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 909824986230177828) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 1117004870861127756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047028805) (lf 864791188845625398) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 990902975072010314) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 1044936279760633894) (lf 3293509) (lf 3293509))) (node (node (lf 3691372583) (lf 837748700360425488) (lf 3691372583) (lf 3691372583)) (node (lf 114912791199888) (lf 1117010363385823304) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980549861) (lf 107764488110092) (lf 16980549861) (lf 16980549861)) (node (lf 3342709) (lf 1098992670234017842) (lf 3342709) (lf 3342709)))) (node (node (node (lf 5033517067) (lf 878300893853155356) (lf 1044956073788506204) (lf 5033517067)) (node (lf 11437512784544503578662) (lf 9298140881439586730008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12839366271999406604316) (lf 122606686879780) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1007711) (lf 8560172037099036901396) (lf 1007711) (lf 1007711))) (node (node (lf 10182836931263069331460) (lf 1135007172595253302) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564855) (lf 8855301942174068244526) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1004411580500721714) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 909834881834975268) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 131952334995552) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 864793387868880954) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 1044957723190165586) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457359) (lf 9003001991155533185062) (lf 3457359) (lf 3457359))) (node (node (lf 860197) (lf 9298077826646756917264) (lf 860197) (lf 860197)) (node (lf 8929206034056095482002) (lf 9150666036628746534988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 114362497417228) (lf 16577781975) (lf 16577781975)) (node (lf 3383707) (lf 1044943977549987910) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p28125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e38481888df71c140c446db8e060622007c6db001d1b5e36b800e8da71b4c00746d18da2003a366c6cd001d1b26364800e895f06bc24d84af0f4a1fdc37d814302da1fd431e86610f4646363ff873b04c20b1617a82c4858f0bd4163444b893a112a216c49f085910be24f842e877b12841de436d863a0db21b8c31d06e10dae18e836a87e70c7c1f944ad893612b2254c49b095112ae24d84aaa2df06ec8b750c18946430288fc50f223d462e0dc9138a3131aec84d511d864a4472891c5bb2245435e18c90d6a30f139c87350d583aa435287ec2f521f943e619090f8a20b128c882421d860208721e9c4a707a50ce6190833888bb128c22e4389864a0e221c1c32507050e061928380879b129c1e643cb894e0f2a1e8c4a707a10a5e17f829685370bfc14d429d85fe0a72168c2fd05a107d60e981f483e3074c0f841f783a607da128c1d504a109560ea825487ff0c9c1ff41ef83a607ba1aac32306a910de2528436852b0bfc14a429985fe0a6212cc1d504b1094e0ea825284af075412b435386460d4a1a7c323069d0d461918350870b0c941c24387864a0e1a232c4a308c91186251846088bf128c22f44638946118a84fc325213d02ce19180b2a2e30aa48b850db85fe436a2aac1d30aa944d60678243226a03f28c2c1310f4e1bde3f386f6a3070104198518181a245728bfc4c70bc545f612187298e521fbc3eb85ca8e2b1f9c38a47918f5a1e4239ac7e70e6945ee2e5833122f31d7c3ee5177819e45728bac6f30fb90d5e28685050c65086e352821b034d02ce02f850f06ad02be05980af00590cc618c8330a2e7132401081f2a2e30bfc2fc811f053145be24d86bb095945b60d6814302d91c060d787af02da1d54380510183764402258c49b096145ae2828532a2d315a42b384d6a2cf0bfc08f8294a2cb1e9c3f2c7e70fc9458e282852e9c170e3c1ce8e0aa2c344bc3ab515f8d121a44338515d8632010407d913d0661298e531806d13f1440624d86bb095a4404185515b8316065409f51598a7a01e425c82050f761c763a3871ca2af143428486a4848707441215155837a04fa8a9c1d30a0a07c28a8c09b05ee158435b9107216f161c38fd0b70e3d387e04d82129c131aa42e286609bf745346fbc1cf00f2081a6f9cdf31bf637dc1c78e1e9bf737cc704838d1bf5453e1af84df066138261c98df29c0b0e1c1c483c1076537ce7048e05073237ca8a6d0b10dbd452e3558660a2930e541c89048a28f00f4199c4e506651b2e1ce84e50a7a0c640e78079007a1b2a3afc7a10ebd4516068803f04c643448a1d0c901f51bce3d086f2a283164c2c686a4a27f0c641cd816921ae1fc489ec7610deb1d1c37a513b898a131c32a50318a1e40c2108c56105f2026c10843098d5e0c2289cc49b0d6e12ba89bc4e70a7a073c03c90e7040a42c43855135a25e1bba899c6430d7a1a92316c323094e12941ab461b8c3618b4352513180fe0812897c7ef0e5144b60e1912b815a031a894cf5503f23baa893d12709d6139c82751279e0e138c7845125a24a41042749088a24b138c2729042a247039c1ff428185ee0a02890c037065e01d436e8758a1370bcc84d511f850a40c288ec153029e0e0a88dc2f30d6e43fc88391198e92445e3ff871ea22b06440d180c6a2171e94851c7f70df5190e322864309ad41ae2a1857683e7074c0f9503183a6428a709ce032082442c8184e039c060e441c78e129c0741ac1ce8e02a22707e4792511189de189c297510f830a0302886c1450899442e1cb838f1be944262b08586a20f15840ef8212a20b192c1fc8460a1034204820839b1c2542061cc839f1be9383e7079081073a40f2881c49b0376426c25791018ea21eae3d687aaa1ff0bdc84d50fd8c82052c16250fb85fa19442b386a4a1f3011419c50eb897243ac2ab47f184c2033c07e46dd8fe21b7287bc757066143d632486a4a1e71afc33850f18e2e1c32877c65d073e155a876c7630ead0cae18c832aa1d71efc3f787b0a1d319742e650e7839600ec0ed50e58a76154a871c3190665438629e8552a1bf0cbc86ec5570f831d6c38bc7e10f811b2e10387170d961d5c19950db8c0604a414c476f8ede1fbc3ab50d982d2024a86bc4e900820cca86ac5b90ca6095a869c0d101f94346275826303b5433e0d78189095a1c0c3ff87a2a19b0c7c2ce80d107e5432e07e90c98e1e1bc63e486f08c3f1dbc3f786de8c27184c30f86a4a18f1be43d687eaa18b0bdc08b85ed0506430e30787330ffe1f8a860c64708c142fe29685598c3218ac35245558a0a0a2c02d81f489671564259855481af036406b81a6a17b129c2ba83d2a177047c150813e879f129c1e747698f421da2856d0ad0e2d42e634285870ffa42de3ff87caa16b1fbc3b747638d961d8a859c53d0a763b2a858c7ef0e2d1e2618682bc8dab1b543c447bd89f20d22367c6cf0f791cb636a872c8ecb1b3c3b250af8aae1dbc856c7ef0f7d42ae35585868eeb165429846d98db21dd2395cdb509e2370238cc72b0fc21c62854c7a90dd71f4437550a78246049c01650a5824a048401650a380be07d2850c73b0ffe1fca185c2f30615427e0a78153070d3fb684f9009073a3fb284fc39707223fda15bc285056d093e0e984c7049e07da196c319065942760198031006a367284dc1bb0611) (ReplayFast.packedGroup 6 0x1e9c258526382ba194c23052618d5a48c2054c0a9015600b292fc1430c7a0b1292ec6010539496e356846b095941a6234836520d1496635d9257837212c292ac5f102360a0a929c1190bd610b2928c7350e7d493e08b85ed050546be29091aea49b04a421b524b88d6288a838c5eb0c1540ce6f987f720660e74838524981ca03840d3524788ea11dc2348ae0a40706cc184424f849e480a922c49123c6053401652258aea02dc1e85179a2f2172233bc0b10ced42a608d9224858f0b1c29bc73d0e9514d629a84bb0a6d2a860d586ed0dfe2a82084c089035643dc85480c082030404084802ca4871b541f95145893604648a284b0a48303c40d4816ca47f06bc87b523d8c76198a3a1c74302d92b3e5678ae508f62fea567c47908ea2b3a86ac25721aa16ec230477f8efe1ea291dc1dd04660a7291cc491029b0534081817aa46f08d487e5235846a0b12917c11b245d48ce06d8250a46312b48c8d1910cc148be24f82f50be208d4140922d8e721eea915c3ff084946563569194a4530c9c192845ea44f12440ca91b6a44b17c41405223803a04428f3d1e70ef91d0e37f8742a443013427d913e895f11e425751f7877a0eec27c91f706e1487e047921d8dd21d8290dc6d70e3548663678758a42f11ac8b752158dee1d3418552138f1e1e9a908c7950f49483e185920d82de482e37f8750a413123c1d95207a3c20cc2396c72d0da548160a6814f0059480e1478254a403155c8ffc6e90f8d47f62fd86a4a3f70d948fcc565077516d62da86a4a3ef1b6438251f5807a024a8f9c6c90e16076a8f8c14302dd47be04d80c0a3db1ea43e787a3222e158488481fd0fdd47ae0a1863d058d47a63ed874aa3cf1e3c21751e5a36a16128f1c10d02f547863898760a3bf067409f51dda14a0a6a8edc0a70779470e3298464a3530cf48d3c5f1023610ba2f7c63d02860bd423c86ad035e126c3d187a50e76428c3ed82c7058a05b40b786630cc2433c03c853d0b3e033c04485530f7e42c48978709040a090c2f785630f69443e08f829896730c2c51e80c08d4f1a9c59c822d234d1bf60b786fd01812d562ea867096a3052c2264b2d823e0a6a550d10f02dd275e28281f28d4f46a44eb86a705da1b1a231c15308c51a9e5a889d70d4e2d5455081af23522cb48e18b58a3b306bc25851d78abe0eea8eac50f06a9474e0cb80c6a3a3051423991cf8c7611328e6c55f03fe161a8e5c4e7230e47268788556a38f06ec8e2c30b23871d448e0c7ab096119de1bb80828b13057432984628b07162433b858296b306b459fc6b9061528f6376875093af28f41768b3f13ae01c459c4b4b87760d8c1d84b458f561c9259fcaa116a206bc51e8b3916b2119c23b846d167e2d2c3238b45076646fe20c8670968b0f6c1eb8b55168a148c35b855f236a161a5accb51147a44045ac51bd89de14ca8ddc7cf0b0d46e60b7910b095946962af833d0779468e3a987d496b30b945964a3d96b22ce48d191a508ce2d442358b4b02a601cc51e91b7837a041c0bd51b5a35612c28d9c6f90ea146968d28b2d16b21abc3ff8b50a34b0b8c8d1cb59154246945508b5923522cb435781ad234546c629191af8abe161a8d6c4ad23571eac3e951a9967208a48d3c07113ad469623c8b50a3470c2c3a887ab095a2d428d0c5232211467e2b282128dfb1bac37e519d8daa1d728cdc63b0895466607e91978016024a8cac4ad2327198c8c8c7db0f49463e075817aa2b31d443d584aca29f1c7438351498d5e06b418587510f5643ba8a3c7b50f45451636d87a2a27f1b5c382513183121ee2890c56b07a14436274917aa20715ac2cc50ff8c761ef287bc6ad21df11e425650e98232383a86fc7450f5d434607385bb04ad433e33084e30cc5420627490f684370c0410d4e1f839e4562702c3251c09383e24d90ce900f0c6486f480586324482401c4e321d1200627190ee8fff0bcc88147fda102383a3fbc39722911fd61ce91468fe300dc8a747ef85f2387a184c2f306111f9e0e5914486670c6419947e1808244fa3e8c54122611ef624e910c8f5b0c6c3de47a1807e43423ccc6bb21fd1d5602087f0840f073c1034205839e08121a2c31b06890d2e18d834a85070bdc141421385f2084a1b7c31d06dd09fe17b827e83b7072c0ed424583a20912183c2f3060d0c161798304865f0c6419743f1863e0fc21a3c31b068d0d2618d8348869b0c6c1a643ed863e0fb21f7c31f07dd113624e844c877712841dd47038eaa1c0a3a9c7550ea51d163aa87448e731d5439c47278eaa1c9a0c4c7ad03111bfe3d686fe8f031eb43c047478f5a1e62376c7ad0dd91be63d686f8801f1d1c00747138e8e1c4a374c7470dd11cbe3a3872e8daf1e8436b46e78f421b9a3c5c7a10f151f3e3e887ce8eff1f443bf47238fa21c8a398c7e70e611e3e3f3878e8edb1f9c3b647db8fee1fd23cac7f70f291de63fb87788e7b1fdc39e47b58ffe1ed236dc7ff0db51e4e3ff87928ef71ffc3bd473b8ffe1cea399c7ff0e651f263e487da8f3f1f243cf479d8fc21e723b8c7e10ee11b8e3f086e28e131fbc38446c98fde1b223c1c7ef0f051a1640186848f77201c34247b9900a1a123dbc8010d091ed63fe868489731edc25c47b38f6a12e23d8c7b309711c263d884b88e0f1eec25c47058f7212e20c4c7070311)) (q (ReplayFast.packedGroup 6 0x32f43dc4c318ea61fb25e3c7c90f852e1635a860b0fda277e3a9830a90031ad4185407d87320cca028c1cd00fa01440074799888a0fca3b4c4c7097e14ca3acd0e30f82154a350c53d10010c06222837085f705a49424241a1e2154a11bc30105f608c204fc24103fe33646c78cd9194e090462584e7006a08dc1c5809f19ee1a3c8c387b11a0a1a8412e8c728d433364120803509ce08dc1c58ca70d1e0bfc68d82fb230e096c939468f80f21c2c388870d21621b9c38b8205011e154c2ab85610d5642dc3f74241848200c461842418602027c17f81f103de1d646408237009233646568bc7192632341ae8c3100f21ec464281d1063613dc1c586a1034632c426d853d0d1e0e8c1e982410af20f6c2a989df0f3109060e88cb70dbe09043b4468f8d421a3c18082fb222a16641184b5b8e361b9c94249df84821efa3ccc2fd05fe0c0417d89df16fe2d6c57b8b87170a15943f791190f31090636482410e111da617e82ff06020bec5bf8b5b15ee2e1c5c48b85014e446a3acccd9195a0c0404f82ff03e213dc26f823707160d7c19787590d9e1d8437482fb1902322465b85790a4e181415a825b0ed132de1c5830105f608c405d8b5d186108de04f8277046d316630285ca810f021c364423798b208dc65b84e109be323265bcd3909da32b211bcc59046e027a650c0d50d91325e08c907118ab431c09847698f623154642812d02161da262ac2ff05f60aec6444769a2ee315211fc4cd0bc508de11b823f04b632dc3b48cad04be34123b4c25b196e16f417f82fb03fe32141308c8924ea315211fc23f1a7207fc646423f846e2f1c6708ce5047e07fc649423f99ca08fc0ff8cb0847f33941ac84f90b3e074418c82ff060207fc027803703de07c400d84c5190214f411f8705192e1da4650838499cb2f1c6a78cad1b1e0d6c625839d230e47841954ce199c21ec4682454b8a961c22670cce10f630bf417f83011b2607ba11bc2fd05fe0c0411b87b119c233946c9c01d04b2131c0f84ce585fe0c040f74ce183fe321265bc2fd05fe0c040fbc25304a2131c00e81f68f630bf417f8d39195a364c6c78d050632010c2d8825304b6076c388875f0fea312a11bcbc705fe0c040e887b11a72353c6568d8f06320d6c625839d06561d5c3b08713230e08dc0f884f70e12329e29e8cf699430ed41a44b5d80f2023a11bc2fd05fe08ec11b8b5c8f6307445e382ff060207fc0f781f1191a324c65b8cb10092006c26284f7063200dc1af8c810a7a08fc64b8385076a1eb43b187650eae1ec419585a9194e328211fc53d0632074417e82ff071e01fc19787570e121b24120823f16b9329e1cc840b194d316604f8c5906020bfc25d81f099bb14f43844cd984ee027a669c011067133262a0836e998f13141c24cc1a49e470439b4c59813e316419c4cbd8942029c0c44c7d8eca1b3262cc2ff060200440f74c3787e61e2c3884c298dae1c425e3c2ff0602143c02f81f684ef0bfc1809152813f027c13b4b83a1c649dc3b0434589f20d12178c07f0a820dc2160c07b0125027e61b82f10e1644bc38787c919ba096c63e803f0e221bcc07e80fb178e027c5c18ce4813f027c0d68cdd04b60b042e685cb0d5e0c2c663874d04ce1cd4660924f04852e0e5c191c8978f31f45c18cd909da13ac664841f19c90bc663e803f19ba096c17881da970731f40e58b8319ca1e845c18ce50582337412d870f0f9232f25c1cc7d007e337412d8419199213b45c1871103b52e0e63e84ed007e1d7c871839919c124d618d804f0dad027e63e809f05e313b42758cc90832339204fcc7d04ee00fc66e825b03b61c4462c8ce519a61bcc66e825b18fa00fc61b80fd01f606a40e58c2905fa0bc417f830105f617742f08bc7126a2e0c5b58b03249e050c08b87370312028c04f86d699a731646728cd31bed472620a8cd899a733741378cc10b5210146694df798b2339463e8cdd04b609dc01f81db0e221d7c379870b0f0630dc07e841504ee30dc63e803f19b211ec23990e307e633242078cd2997b200c67042c18b3e0b046604c3781a2033c6698c371981316663e8cdd04b609dc01f81db0e1e1f2438886f3198e316466080cf0b3e31f401f8cdd04b60bfc17d85cb01f6181409682ba98b3099c66e4c3785fa0bfc07385bb04b10b0617e82ff0b36167412c80e719a509de61b8c5919ba33849488c7d04ee3394275826d1982096c8c3928923921c3432e87170aa632f48c387110dce1c2c858803b226e37dc03c92850582158404781ab0fde05b437f8724a3934a4463e8cdd04b6461c94491c8a52314f465e528fa502023a944c39f25123362393c7270f754a3607d91750b954a2e2d88252a5130e742108cc8a50f47fc049528580f2024a941c53d1bed4a06371870c86970d7427c804f069549fe2818354947f16a406a83f0947328ec51c846b147d49d693a82b4a4fb13ac2cf927b8b961f7e3ef92778e26076a66eccc718fa49dc31881ff19b949e621f82b2a4ef0bfc17d82b5198d49d634782ff0d3a0bec319927382760aca938c629056949be2b08584a2430f64890526d85ea18f43da4b39836e2ce2935c7530f750ff6263835307fa10da2dac5b90b69198e31e8662a3f339b480982631de1464605391f8a1ef1ab40d7919121ed49a608c86b324cf06d4932c1310dee) (ReplayFast.packedGroup 6 0x16bc6cb87f504c234143b0423b89ca0c6467c853d189a00e403c84a509460c940798d7f2246341c06781cf034a131426683ff003a1fd4365862d0eae1d846a886c90dea0d0c07d823b0e1103ce0798c4c876f105c63a40f3995e03cc63a8d91076e0e7c1ce8d87084234f21dbc0a501e631d40838cf901e631d46c883b7083634f21dbc31f0a7a139c3fa86cb0ec21d6c15f87130e2e461c2ab825b0cae0bbc1868d1c868316c412b40f39b2203ac07983411a7a10642098d970d2a1a340c9819b1b0e05ec338839f0cba2b441d18d72868300e4068831f161e1fd2079c1691b0e05841a081691b0e03cc4f28a3881e705a40798d868683128c32b849701e70e946b940a5834a0d0423380a50cae03cc1c584170826100420a887718ea34f46bf8d9701a201042ce90d70eae1d843c186f507e603ec31d825b04c234741db87bd0f2e1e6c3c98d91189a1cd43a987a30cb6059c8548309095a291452a82a715310ede1a080f3071621dc2008d7f082a365c2ce841718ea03442098d3d21ae1d5c3c183f3028a029431d90b500820c640d28c2d094a12642538c4d1b22059c03d865b1a9e0edc6a880b319be0d440e680490d910ede215842907720edc89840f3814a195c1a084a3092e05840798877882e104c200841518ea34f46bf8d970082435c0688b0e81e703cc1a043e992da34f2052c341014a03ce4b68a38814b0294534834114d6124c50c81af0946299c0a28d9108ce19bc6cb8417082612ac63a8d3d0f461e94020887706661cec85182610eae05bc87e90b1250633e2052c341082a03ca050c0a1014a1b22079c341091e2a142488a23035e128c53f8a7718ea0e2c6c881a51b2e138c5448605082610045398d3d1afe03cc19983e922f12a26542834108ce069454485eb0d6612b4569c7a70fca183a53bc417068129ce20984011a7a35fc02084e901a2167456d48779b2e0d0443b8a39882634f243bc4a50946010427490d70ec21d7437a87c901f6173406480d10b360ffc6bf43419b0e128c5698a1d0326066c0bd841d1b0e365c1a088738cba36421a0d13d18ea361c2518ad3143a31348ba8a391b2e05840d284a714fe21cc43b8a73150a11a40818caf04be00ec68390dd1afe0fac2228d632316095c26384cd071201dc00d862d19f23544942834114ed462e6c38ad309460b6450e5175a27a31d46c384a315a6043c50e513d8326361c2518ad3143a066c8c74a39894628e286ec4a5094649ca84dc4a50946129c1a78351098a301e00d838895a7347456986950d1a19c4601c2e50bb20af25d5c39b21c52b4e5698d1c95b703ec56bd1750b992b4e34a868d04ea19c254cca85147617145414a1d943a2a6453e847914fd2a662368473150906960d28d1c943718cc22049e58946129c1c08383189a14e4262801b1b2218b46a8831b09ca25b486e87f492d305a462647ff8536094a0ebc1af14f612b20d2ca1b15a627940d285790ffe36445d58d870d1a36441c585790d2a12940cd84a3189a46dc56b84b30f8a1d7c0eb846d02d225a46098c750fea19c42118d3c83af36442bc84b30f8a1b9c2528adb05d62a6467c8caf03ae4a1256bc4a5094611ac23c8ad697570e2c1d283a91ac634f4626803d241d286e50d84a5140601c45ee4b0fa27a03da569c1a50d3e1a342cc4a1b845a06924f2c1a5045a2792500c0d10b3a44fa4f2c4a707be35ca4b6cc4d073a36420d2c1a5094e0f746b941a58ffe12940d2896d061a2eda4b6c4a5182a1f5635d91c6834b1294253830d034a1adc3ea8bab0376426c3a8874f0f561f3c4b68a0104422c3c2c3496d8946129c2528c032316496c2368c0705da2b4a3eac6b7061a12942af85870faa1d4c8c4896d13ca2ecc2338a1a92db157c35b85870faa1d4c8c487cb222e0c34252822115f6029c10981f9195d069618684a5094e30145da92951406088458984a7094a301405386b90abe25b44b781a50342064c0cd85870fa61f2c3ea8781222e1d4c1de83bb04260c2c19d836303ba06b40308083248a2b6294ac6b90abe06dc949d1bb06152c3e25284a70ac2157c5874bb38d6e462c53dd1ab0b0d29de37186d094eb05f42584a6d8d720c1a50dc4a50336128c8c48bb308da46dc55747ff894a29dc2518a7514da29e41158a510d761ffc236846b14360bb453d4a6d894a29dc35b84a714da157c2c387d50ea646241868a50a37746ec3a7529183761aec31d846b06124a268f4866081bb03741ff5275850a0aca939c3272245493611482bca49710bc1ae860ea41f14ec3acc4e50eb1475613090fca3a7169c31e8244a393459425651c180be475250eca1d2496287a87ac6bf21e9062e0c591d2860301ec1ca83008e33091438c9282a2ef0afc9415143896e0fca88dc6f10dc943c60688169088a4a141f987830dbd432e8659186a18f1e0c37750b78d321662857c64708b937de26381f49b2701ec1cb808e9b1f04f409a81a69a9f01ec29d8d4e869313e41ae804f0691353e1cb836e9a730a1412a4d1b8f1a341637a80fa99ef450c8c34ce5873a0cba670c6032499336625e84bb077e0d4c65bc01b070932c603d853b072e42bc1b74ca783f2027a649c4ed0086076a646cc310c1531662cf8c5883cb090c897870a83c707340f181e5227d321618486db0e9132060d6920e98e703542d483f29897))) (q (q (ReplayFast.packedGroup 6 0x129c05681a699f306cc098486388da12b2430c86110c6135a66ec79d0f0d334674b8f2104c6420a667c56f09ad32fe04e855f077932be1d28c758102114c1c34b8380862e0a639c68b0d2619c2626c1bf225530b60d7816c985706bc0b74c1f8d6641c2575c7af0ea6462256dc03f04c601421b3c31b0ec61c241b383489593167c1214ac789462f8455e847917c92a661318261190d2a261ac918294ff11ac535479981a21e622d2c78307e109ae135825487d316c42f1405380a610640ff8c9080a70fa450c835909be144c0298629083a21cc02080d106621d8437a8275082a29fc15e812d01ee07fc2d24a7f861a014a2d2cc3502d232aa029cc8b0a2630ec052803914320d6426f83310eb61c5c3b086e90eae42c41f480d118560c6c21484990396347c1ce8ced12a214f403c86cb16ba4a142d085a50aa60814364814302ce15f42bd809b00a644c21f4c40507d129ce13a8788948b0c344f2400d8a2600340528c38801b00346714a398b9a058432b8496801b291466b8a19001a332c1ac8a3909be0cc43ab8a7319b61054674859d063610a44a88cbe94e728640068ccb06b228e426f83310ec21ba45228cd70946129c5398a7f199e0e0c03b8ce318720e7c86c4a7f894611141c68bcc94e728640068ccb06b228e426f83310ec21ba41c58c3902d229ca53bc44522860c02539d285197d00365228cd701d610a40c9819b0832104c6748cdb09ba16746688c3902f605a453983a3199e338c29d800c94e7336c67486950d1a338c338839f0cba2b42522ca190806332c26f8a3906b2100c66584a509460c9c8918cc5148a101467482610b3e4574079917a948b129425180d1019e335c9398cc49473010c63f4a23861a0ad250cc1ff08171294253840a93cb0a1415a496da19225a2214c1ff085125a601f80fa88531294253842892a3073c26d8cdc912b4854098462d8c5a2baa052c0a510e7112462b40a590e611240248c83082e32ac052841b192102961cf853d00f2136c18c803d10ee32ec2038ca50fea1b2c3ab87610eb60afc3c186e90e2e02940498557190e11cc63945c98cba172243bc3190d421f043fa4873889232d23dec59d0b951e6e01181108f2f0a140f747458ec21ba45ae46d3861a0bba316cc1f08da308a303c30d046111260ff8048885742d46a7442989f613e4205cc7f016632521f5d21d065d0fa60ff8ca4801b111418e83010ee61b6436a8705001a0fca06ec4a5094603721dcc0db04ad0bee66d80b31a9909c68d5858482cb138487340a58b62036c13882568093029469e8caf09da313401e80491b0e05945d54049882a01220b2c2fb1b0e31d43b086e902ca33e217dc41d009105960b28c4d014a34f401e82fa876f4a1490e8332874f181c3f287b682cb0fa4052c419009101462ce8ad721a501260288d3d12da0122028c049189a36441cf80a48093014469e80491ac6104c6c38c4d0326066c20d8c7502f605a46b984a5094e0e8c5638ac921362aec19e8d508093313401880511a7a365c02481930336128c18e807b02ca361c201841b1afe31d40bd859d088a03440b48895157a0fcc03486d50da505960288a38814b104c6c3405180a200f462640519b2e13a4871875d0f9201442ce80a502ca172c1318cae814b02940b2c4a5009203ce09680f2814b31d46cb80510b3a13a4871875d0f92172443983a680a302946cb84e921c61d743e48757225e1d840248c2d094a12642518d7f064e448c68384290b3e1bd4274831904c21d5406785cd0b9606a40a291d3048a090c239844b022e1e5c3cd87350e8a1c0c927805123d502966cb84e921c61d743e487610dea1d5c8978319009230b425284a3014a35fc19391231a0e07442cf84011b0e101c63a82610eaa033c2e581a902ca090c1db84790b990ede25284990946129c6088c090236494c050878f0df502966cb84e921c61d5c3c1859d07e6034463a80a5074f105c6c341a5823206d43569185095902960248d9709d2438c3ae87c90b3a1d5c3c183ed07e603440528d9081e7181422040a588ce13a434a868d094619743388c1d24d21722024ccaf0c5a34f40248d87034a35fc0798d63088a36441c7853b00860ccc3ab90b5014a0dc20d2c0491b0e36440798d630c5a34f41c784a509460c9c8918d07080e31d402080cf06661d8437a896901ed01260798d630092029603d8c4c80930edc3b086f50c5a34f420b8c75008206940798d631b2214ec1c78757216a0dc41d38d7f07d603dc224836f08ce0c740528c2d087e01246a8842b067a013c1dc800f128225443598e0e8093129425380b306a2337c02481cd001d0e9e3168d3d00820edc3b086f5094a128c19391230816341c1d38d96876f36443168d3d01e6358c1c7833300820eda372c04d0d9118b620c8d97080635fc2ce80f31ac6104c20d862d1b0e31d43b9844501a2490a316c4031afe03cc6b18d910a76104c6c3830118990dae29d8393088a0daa2d7cb3d152e11b459d43a7819e098407d423b8722438a079c0f31afe0e9c11d8429880e31d21d3c4a50946129c1c1838100460d0e26683fe847736441c58c4d007233e403c84a509460c940798d7f2246341c067823b1a7a0e9c6c3816901261b9437880f68477313401c84a509460c940798d7f2246341c06784a7063208ec1c4802307fe) (ReplayFast.packedGroup 6 0x46e26f9c47b13f91fde6f990330fee0e7c1cd9036a373022423b91b88e7b1cf492f534da1a23382877c6a921dd4d2e24f93498bd644c29a3c54f0cc530c62e286a9036e0c246189070a68b06cc0d489b2a65f03c4997534388d62ac29a0c1bb09614cfe35985eb15a54cf63f285c50c194cee1ad8ff8a673410c1ad9056820b04148aa53378bda4a7a1a6c05506994cd60dc92aaa3df1ad48f75333835a4a7a998c53d100d2d56349868b16a9442e0a1910aa65f08d43a1532d87b60eb23a0c7cf0e813f8e7518f3104ba3f8a995d0211bd60e747fa5329846a2dd2993c46d17412a1e8a48a8697bf49545ef532587223a02773ce3b04c23b9a1e6c0ad07992efe35986b5177d39a612f8e68a53f1ad494f40ab815601825bbc5eb0bda2dda991c1bb035e06d450a53218a0e0d3a986c4bb26190fde34c843707ee0c9c2b84bbd957211b45de4b6f8232045c5b7531f918e24c42e28936a63b29540d48ab2a61b12f42bb520b88f611cc5fa51e38bbe31ca0b5c1ad261a482c0b54a75a0be0d6c823477d867a0ef43be877b0f1e1e8c53a91e2a637038c1648250a63346ac96a4a2d867a28b2491c1d512464a9c481518f8936463c431510582ba441259dc47508d62cea98bc46d028a383a882c48322090fde1fb8436a62b30c48c4531388ce1092988c1d505394c3e0ef92548eff0cf43bf84b0a3b713fc298477f8efe476a986c1ad06154be615092f8a617131c2668576a61303c495b524b823217ac0d986b506121d343c787e524954ade0d4830b0e9a1d4437b86ff256d4c1e08b85ed18a94c160a18cbca6070a6414b812503e54ace35680f108f24bfa37dd2b30df5323690185c519194bb635481af25d94c060e981d5052d4bfe0d484ad0f4e1e9437b90a3256f4adc09852ed88f2171497684ac999f13fc2974743a4be050c3a145718ae2333a97dc1b325f54bf628f8094a5f703c444a52f98496443a308cf0f06b63c12306c6110cea183297bc5eb0c1d45660dd86bb08ea456418452f18d5a4bc297ac15302f54bbe2e286b325dd4bce0d789b2a5e311d425452ef89524bb63d387a50fca1f6c305867b1c11442e88584aaa5d71dfc89e51e7814e046c19e85f123cd4ba639a8280891b123422052e7880610da246c3f519c1118e246846298ab315430552e58d6612c2971c023003a02e296fc12905393b766a8835d1ac51c0638084ac9aa3354476e92df1e714b866b98f271c660984770510ba21630aa8bdc51f22f54b7e13082631dc948b617b85f1245a49528f3d1e707794b760df8d048aff1ac42bf4fd5822e3f5296dc33d25b317ac2174cc1836a330296bc6b709614b5635b84a89dbb354471c4d639ac63b72967c51f259d3bf61af835d1df94b4e780835f1e454b4602190e2a59f1adc8bc84b0a59b038c0d352cb9fda37b46ef838f1bc530a60678c28a5930fd4220434d89fa0d32963c4130836100c75180d121154b16094829aa0ab42141ae9054a0cb412c1ad9064a58741041ad9054a187430c92a52c19fde3e961ad8ffa8e673e841ad8fa485071ccc14152bfa0e638841c8904aa57b390412f8e5096971eac3c084a90962119c0bf8b4aa533038c94c47958f2a1d2a95dc491236d494e3189252a57318c429a52b7830605b295ac26317054ace39a8fd4a563181429a44af8d5a12ba6c3d2a500be15d46c35219a4320caa957c441080210da53cc05b03e929c653c833d14e13c4e1308e289dbb3c4c71782611db94ab67838dc307223c6a955c6b315a54aa62448670a54f057416852a580be07ca951c275254318a415e529fa53e0c2a90ad2151e014a7e618860ea53b2cac3ea8b4ea537017421a8354a5330b2412b5297836a17b408b86b309621e9c37b87350fca3f5409882610c1549a635485c50c15496e2f681172261494e31484f4a4931acc0da84b0a41f483c77552439c4e48761308eaea42b0d6c785520f86b63bb28fdc40319c145ee358917aa38b06cc8e251ef83762b4a8f1c33d085d0246048921d0655474e06d825481af035c088502d86ba0d7c81651c58d7647128c7c641228d462e92483fe95a72b4c25840958bda183a048c095000602428c1d165096145ee2f6857f8afe183c3f287cca2f31ea43e7857e9dff45e477f83971b6945e61ce838f1b7145d6780839d1b7545768279077072238928a2c0cf1591420618c9080a19700ec8654cf7807633da8a1c1b5228938162a18e04900f139440347ef836e1fba2e4c4e30b91093e02d824e9a3b038c68e4863835e218a11dc03d04752a2626f8a88a1eb0bf487a4bab807a2eaa65ec2f9197944f605391faa25712448f15123836e47ba883c2f9220d439e27690e6a2430f5c6265119835a0c223fac3190fe91fc618c87f08fa3073c3e847a183961e8266fc0ad224100360068cdea1cf010c1974b8389da2e0a86cc0790a7a0812813c4ff0a021a927eac5ed05013a36256877f0779399e0a984609cc31324260852c9b2f01741a843fd832a06340bd4123803a048c1fe4d918a860e226c3c50706a535fe02c81a68fdf0c1488c87ee9a7b35fc69e835d207d35fe69e90268d1f14f43474d739ae609741318fde9ae73a7412f8e629ac7358c12f825d1d19358e73082631fa935466a88fe704c6399a6a8c25f04ba3aa269ec35f06b6414a68ec19b0332341e2da82569a0b)) (q (ReplayFast.packedGroup 6 0x90e42e885b0059035606a8242a3cf410c1ce90889d0740fc1ce90849b1b397c7e7825d1d05362e27284df09d242626b8c39d1e49358626584c30a5d353617f8121259a34de2fc82989a3313c4281853299eb18948de4cdb836606dc4d34cab823e0bfc3528b2d053a0a841678d1c95a715948f342838d6614940ef809515a61f8c0be82828aaf14f42ab4c93a3fe4a12624c1cf00f21b2202ac1cd00a902fe05f8caa86c7129425393ea817f312468c8d8d06c6358422480bf1a6e324c1d18d70992713c425184a707061a3e0098338817f33d403c84eb00764fdc05f82fb073a362a17dd21f065502fe9fb84a7094a07e466d80b31a9a0c6c0ff803b089233d403c84eb05f6072c05d80bf1ae216541f0838b0656362c3ab853d0d1e201c85886c9040e1e8464983b704721d0a1b1cd191b1a13ac624803b094e0d8c03d844903f2336c28293f91a6e4fdc1c8832b0ec21ba404780bb1ae216541d883e0a7f313c49fc853085f71294253804d009e0bea68cc44903f2336c68c850522224fe62ca8d70a7ef1294253835f06b601249f58d4ca7eb16741f953f38fc649a29f8d2a5016e143a87bc47921ed176e2ed85d309ad4fae281834e82b7056c9f553ef87ea117a8f4c66123d220029f6cabf14c203c459a49df93be1fea158c2b104614fae0ab802ca7d3088458853e7833a10da9f2c19708c9470e0ae91c28c97192c32784d6a7c715ac1e74a03982a08b45014bab89d22eaa8cec4e923394f8611092a4a7bf100469853dd880631123b7c03d279a1dbc19753db883631c2840c6c10b310d161a2876321014f36250849d27994f666228407185d4676198919d27ad431e86390d298c7105c63153d78b3a127424f83ec99bb127424f859d27a233741f653d1893a126c9e853d5a7924f4e3c687130f414f3e24e849f0b3a4f3c19953d18cba11f29e7d19d07d90d16250849f06894f3603d836ca79705a423f53c9893a127c06883ee848716a412153c78a760dc2909d2d7242610ba9cdc0a7273515060e785408df7033406580cf0df54f1617f85f90d49143e02f850ea4f714ac29484d69cbf49ec131825f1cbd3e7e7cf835d1f453bf60b480508c233bf430853c382763b7251aca3500da273a287c50f06a5265e0398071132d49ee71682611db5428626284bd0a653a962da82529d0313ac93d45b780da285a1c6cea51d020e3474945b38b6e16cc3524a5d8a0a07d24f8c6a90c7a47ac85086608b5b297403689f08b5716b42d586a4815f040c08680aea33f029c8cf51c78d72471a2f9c5f50be6135a9e0c55f0b094efe1578534a77b0aa459653bb9b26187c6a752d982324b628dad1b5221146ce8d98b3ea7731adc92b53b78c8e3c4e35e86709d8b1a042c34d9d9b3a09846d84ad79e263b123aac4e90eaa167c56b43b7873a0eda9dac34f26424ece28586a4a763409c296533ba676400a9d7c1d304394eb602c8350a5034a0494253aba0ea425c2229092a6bb1ac49ae539b8aca46449cd82128e4f128417c85650e4e084a9d4c11f027d432686480f4a74f147c30752958a424a529d2c34f06aa01641e753a38a8a0e029afc6b126bd4e8615e90daa73f1ad48e346438a5614a4321539d823e0af29cdc7810e4903fe029804881f303fc00280f883af1adc0eb5399830a0eea9c1c6b70d5a2f1260dcc1b184611cc571424f81be093a9a2c4ed27052efe0d893448bf71ac45df41238bf6048a97cc5fd25f1118e3238462a58b180c96252a58a1e4a92878c39521e10d9e27c8366a6c74d8c96b4d878a12361a5f1cbe717c611b45605397a02237941ce8fee8e8b1d14197539589fe13c42984b9788da2e5a9c9c79d0eb54e46040845702bd4e2e0b480fd0016023296ad04d03f63daa828d07b06ba4142138c6b704e24b527bed38b03fe07e47be538f97324e169ad8cc88fa314240f845418a82453c3e851ad8d6e46b42c251798d6e45e4256535780e6295a7b0cef903f23d82889c0cf19ed3dde8898f769f034d5c7c081f91e6d4d5e0ff93849993332459f513f86be0d6c8334cc9a3464d5a03fc07f1991373e6e081f91b9d3d8e0fc8f6280ab015489f538d9b8207f46d7538b9e6207f475e5207992613b40219206a7133c649c3c1fd1d6d4e1676081fd1e6d3ad6026804f1d69478664991e121cd3d7e27090989d633d7c75881fd1ded3d7e0ff81f91ebd4e0e27284df1e6d4e0627084e709da412a9bfc509042e07ca886c03722194df68a28f46900b013c402537b8b3e17329bccf0503fa3aca9bbc7c926eb16742e653738a4646ea9b8c40105764dbe6708440a6db2e6c9b5d10117cd4da67ac936783f23bc25ffc5250a462ffa7a2cf4503fa07fc7564f459da607e47a24f759eea07f40ff8eb89eeb3c8c0fc8f74a6cb0104886512d87ae44b2900c53d00f24804047535189ca449a98ed35126394d8e35b8a7aa21706bc88551bb8d7246ec5ac5337835a4cda9b0c10b22b54b9e9738440a3cb1adc0da91e4a63b4c8c98e535fa5ae147c53d535d8a3e161a9adc1bb036629829acc1bb036621a2616c14508da30b256dc4eb02d22b6a9abc6b90b0938061ad8e00a6ab1adc8f25353831a06740635351a64606cc0d68a1e889718ec0a284730895437e91f90df23d5460e3599183183d4d3e2a183c1070146e62428670a06f054c8db50338372) (ReplayFast.packedGroup 6 0x17dc1b487b9217e24c431f8447259e147c82284e521d50ef632f8937077a0b6c48243bda80e197c49b83231252412444581af08ee12ac3d1877b283222c41de8925227a2474056832507a60bac4638cdf125a1adc2ad81450f4a428c39d82f909a600ac15f918f04ae504491b9241126223848b88854877b197c8a18936850724a4a03865f126e0c8c19283cd123a0a0c48c83bd1116118c492849320d10ef6141891912520c8ca038325079a2474a0c88b10cbe24dc0d7847709561e8c3bd913d23210a0e49489150646501c19283cd123a506445880a70aca126c32f893705f20c9c2449193092a2494445846d035e12ac3d1877b0db60ef4089833d1242338421b88e10bee0a0c4984495864212541d951938cbe24dc2448925028a052c44582dd120912262449414a32324948a1c4852829412632f82ed126d25f69f383d28cbf25f4445938d090e197a415c1b90181197e32f8323064a20ac824891d19be0f3449683d70a9e2462824d38d0cbe25f4445802b0042009c00c9143125a153c824514390562494a0c88b106420c94996919112314126248885a90575064458882b013624948c9904912521ab44be888b0cae506445882f905d20b6498f8905087210fc0a58921228621528c9c92912fa222c233846b2819412632f897d111650644588325271a12442438919124a153c496904910560f6448e9191a5d64ab2824c9290d5a41240dc92308cbf24a4356897d111641248c89381124a11ac98b865f23261fe298bd049125246444be888b270224942358321064e16f4212810710aa06d48ca51938f5612a28c8d19123250f2e19183250795464e48c9193255b4bc44945193925211d4356904923254646a05897d92fa24a2824c325064e18f4a01497d92fa45e482489310d525044a0c88b105f20c94193849b035e11e425687a30f561ee49369402a2f350644588323064a156c2b08565125a4ab448e504992fa43a449486ad2092249421c8921283222c417c93170232046c42a88e10bf245cc9de50e9a83222c419183250136029c415891d20c30f5c1e650498872248449484790d5a25f4a0c88b105f20c8c19283272386120c482845d2452050c349819707a62474053843f21d221524bec323209241844be8cdf1259418649481af0d5a246423d941911620c94193891d095a1e8c3d2877b21461f6c89e9191124a470c48291f1072e198a824c929035e1ab448c847b02c2195c1908325064e20ac3fb84ad092e1e948e190a3282624124bec929035e1ab448c847b02c2195ca0c88b106420c8c19283270ac2153c89c91790f4a1f6c48a8663120a470c24b906106b2412244bc89712fa228aa0cc2212831508e2439380a71b0c8419283b10fee24626e7d38d03fe373aa10c323064e045c08c941f91ea5076670896e903b20749c08838a837506c4c286b71319506e35886b31301506610f940692fb25f44c4541791063384449497d88da25f2a0ac325064e42ba9aac55f26a917be91f84af0bdd225e44b847308f225e244bc89b08d6225aa09c08923e1504619183270bda17ac4708ce11241503e0878424a81b4e04492540b8922222aa03c82b00e22452a00c5752801500e482863b23862492a00c323064a02dc1e953a386460c942b583d2879715ac1e5538182a648a29bfd04720570d7481552ad87aa0f2a85ec0b721790a9e15385f905fe0a6414b81a1024a4dfc35243578bf20a5c1ab9302a35b153c8d64eff9dfe4ab297ac1bd25e94d161529166850717b41414e5f81020e221a9c3a306a5363672f8d8c847f12f411f45d7a7024d1478384db1e0917462e885d709ad3a0e7418e10a43f1fd401e921ea5cb17e414e52df80f6023a122c59f048949466e081691c710f66056856b07b20f3a876d0ed21cd46d629186b7236946ae8d59108a15306e49724a79823e29e27f2c60325bd36366c68f0896b72d6c9414fe1838a4ea276dc235246e49448544cd987be08b41ee4087810e0e7466c81ff1db53f662a28451070d3f461df850e99b30e740438fc91f9616541ce80871f964ae47dc4cc788a24e8a61bc5950a69021e043839f0836104c732435399b20efc19c80110026331c1a9408787160e7c1cb8c370026021c19c84131fa13f5e2ce8e809fa350047ec40878826021a2a5c4e30b3a152c9ba4087873e021c20c8fe4810f0e7c0278ee3010e3f8261bc403280e30dc1cf9402986f30dc027839f0832104c7f280871dc530de1cf8c3708263f4261bcc37097a0e2c19c8011073e0e5c2628353077e104c7eb5409877e0d4aa03c39f08263f62a02c78d07e130de209839f186e3f862018fe0986f0f9c0688413083230daa01c4131fc150067eb8cd91fa1021e068831f0072072c13187a12196021c3854c37872e0e7c1c58fd71dc63f947f083870b3a1e842218c36a7ff098c67b53fd8bf24ef29d3c5eb274d19962e28664a69b4d3486d41e7a25e07342cf80cf0e121b240f38ac8a3fb12948fe528d8b3a0344946415782ae0fec22f53fb842a07ca908c2c904b13b16358874d0e9e1f943e78ec50c1d1c0e17b81170e0515362e1854d0cbd3206357814508e63202226c4ad24221132163cb5902860b1a9fcc67b05894fde0fe860ea68f1aac9a352cd8ac229ee35b8a7b2771479e26284cd04ae4c0a42ed1e71c29216e48c89170059)))) (q (q (q (ReplayFast.packedGroup 6 0x33e20a4c4d30982133c2648323064e17ac2f6886119c22142077c107084901a6077895901de2644034836509821324299814885c306bc99f41498a4a10ec4ba85eb0d660e843079315050503be1b28149284603bc4bd846b05c22462077c0690982132407785250a66058421d810b025a096c1d08283074e0a840dd91ef267e17b447643a783760c9c80a8e6f01a203e48f7933f0dde179c2d243a186420c8c1558ff506b63ffa077c3a1037603ba1d0c069087624f4a1186ad0bd624fc23584ad0f4e1ebc3f287530c1e14844a7836984564624141414986ca01a40a4888f113e10ec44983690a4a06ec99f414982920d921b4c2df05050d96034843b12de26240858947130a1304264853306ca2604038883d0386207429281830d520c841918d3d217623d408d93a70afe1fac2a7879112ba4b6c1eb896286cb251c1b2807110790d9619281c307b242ec4b188f515a6089c45c40a1845e0a0a034c06901422604435822d05a701b441e40a18af20282087c10f12b9060e19183270bd617b4a0f410f8c7612742a7881d11161ed43dc87cb021e258ca00926f1171043e3c0874706ca4e648e740a180d2028444d810f130220744c489850d52222c1908323064e251c28f818309224e04212844112f216f4670849d0c760e9c2f688f4830726044c28947103a2624191832712ba153c8bd844119c223d20b7c84312ce026c22340ef85c20a0a050c069131201a40c1886b130a25741b4883d014222e40768963014e159416940ed86460c9483040a186d220f435481a92842205418b8323064a0c9ca00941912c64464250874d0ea21d243a586f70dfe1d1c3ed8cf901da03bc1138981103a0b4c0c280a10dbe05bc4bc91c30906117448592290d2249b40ca84370bd625ba0b7c47321fe48f46c9816e86d301bc4a3436787aa0f2a169c6a9035250844458323064a0c9c1698979090648a422e8141032a1a4431a8437269625ba169c6a9035250844458323064e127431d81450312496c3dc88f50bd650720d2c09d0136204a0c1c06905be0a0c35781ad08f60c2c3a8874b0dfe1f6c16b890b28264d1c41e822d130101a61b48069029311e435681af095a1ebc3a982df22320a0a034c06905d2211a034c06900e62552066c427088101a603486f70f4e4922034c36905a60c8c193936f036a1ab41908327019a109423384ad0f4e1f9403440cd81d6043c0988117110501a6356873500d2224404a40698d5a01a40a4878f036a096c18b8321064e220c408810f084a119c2488487095a23a447887a50ef20334068803301fa1bbc37886f30f061d743ee83f125b2307c97b84f91512170c2a58367074105262d085bf0c1503360da86ad095a1e8c3c98323064a0c9c09881a50226060c47691cf086e0d94472869911d601bc1e980ad104501a639a81b504b60c84191832700d204c408b8883021e39ec743835b11c901a60da86ad062e0c8419380eb0066109423384ad0f46225c06680fd0dde44bc37287550296052412288110d9201a447242458bda3f54122860a8dcb0c5c19283272386121c443880b1106051c372924e912f1e4c233919b0eaa121c48388830c1e22460fe924e8eab0c84191832711e2025449f835d06be40a21b4c25b06420c8c1938879132206d43598369112e119c25687a70dee1cd43f2891d0882338448089591faa0254492889102621d541ae9028924b0da435981b5012a2244098803309ba014248ec879036a2644359889708ce12b43d387e50e6a096c1908323064e24740768441084e338448089591faa025428e88910b3e0d741af85cd205216943eb491d836a1acc23384ad0f4e1bdc1b48130912f21e41b48991036a0b4c1908327084a03ac8c2924886d30c8c1938119022e0da2169c2d3132221e42de88970fd6224244bc7ab249122463598323064e182c60f85ed06d10b4e2de86ad05d21054169941911224524483860b0fd61eac9a04891864a0c9c44f8479123a18d431d845d12f50b4e1748415064a0c9c448845d112e0b4c141932322de1ebc3a9830891570c8c19388ab19c222d2169c5bd05a522462de8635112248a444b891c920f0c8c19385eb0bda505a448c6930c6a1a44356849b06460c941938141032a065c21b83d3124a11e4423889f10fa224c44881b505f204642f58906924b18d42de891c920f159462542d3864a0c9c48e86350c7a18ec22e82d3120d24861918327192e4c1c4b58ce111e1247687b9261036a211a39fd2e90e7d24668808282922b08a4141490586460c94470c3dd07ca231e05683d29163148485c488b85e60be4a0c88b890b725e48e1890a90ab1ae42c3481d8abe1584409c963280222e20b6c1ad028a05b23bfc63b0d5e19823a1c1ab0e851ca601d8fd68a6f14dc92f465f83361a9231fc4e90b3e1ca406a45f78bf20a5a11dd0b50eae08ea255d3770f8512260e5803b00f647ca231c22b0505111ea0088be877b13942a987c106550eee0d98b3e86d324046708974867f119c23c846b10390bde17b82f911550a0ea0c802b0042130401384cf062e0c84264801906460c9c40988b105f2197c49b94071252126c48a82832092222c0d783bd10b643a48bc83d70912464c1ed891d124a24b42bb846d0d6e4b5c746877f1c1e2d2c3d1833f1242044c3bd84a5086e0eec2f286910d3a) (ReplayFast.packedGroup 6 0x49243d387e50e6a1ebc0da86bf06460c9c67086b30936195c190802b022e330494b9267039a01340758033012e17b430583df0b7a123c21240979faa0254191832719c2129418b9401274615ac0c182f7012e068c35285e50e06182c37d859f09ba17343eb912f0d92051c122402b91ca01bc411402791e223ac474913d044222aa00cc0692286028419183270882338407780210032206c0a488590a4a4cd200cc3db003214940d2402189821324299821080331acc0158021004e00644338851048611a425487a70fca0252108c32308820c9c67080a106420c8c69e81a590b2069492440ef86460c9c2208ce1014201a473080ef0d66450c0158021004e006410892490952219c2368469108e1254121421186420c8c69e81a58f4e1f94359885911ca17b49fb8cc081df01a4077836683070c8c19283270d221a4c4be40ef81de11040508323064e3384359832126821e9c3f281830b7a109407581a510a221b497e8858834b06ec191832719c21acc9328113022e10dc1d385e523dd060e305860d0bda0e9a077c0a100d2119c247821107c90286066806906460c9c0c1896f19c210ec47a886b05a60284a0d8981103a03bc44d81a50df21fac290860e834b10ec43581a906460c9c67088f5022e01a4170813081df23d48a18979093a222c0c180ef11a60b744858641046a1eec39c8fd4814306940d980a0834b0c941ec8963022e450c4bc849d111608bc11388b9014e1b6c0a2814b034a226a117c749045e200414142e181e20cfa169c43b05a621aa0d2c2dd1215033617080cd034a0c8419283b10fee25720d2c069228625e441e81a508ce124c247889b12ba02240a281ab0df90b860348321064a05bc35980cd00d2450c1d08839106611a425487af0ea60b841b48321064639841f28d3c87431acc92b87af0ea606e403486b305ca0c2c141436785ca0a0a170c0cd00d20c84192816f127620bc85487af0ea60b848c4941885c3450c49f846921521acc4598919045647b44a740cd8612251c18480cd05c2245219fc2eb11a50b862f5889b0a4a4cca066c309019a01a417085bd128e0cfc1738282867f17ac35a860b0fd61fb43f487910ea61f3c19f8981103a4d7219fc6b5064a0f644b192db02fa0c2a184c7d512290b861908327020e124c2124211a20224520b7c48f076103be2498321064e1784a0740ed85ca01a603480ed132203bc46d887908820c8c1938ce112024a5c4c4410f9c52394c12f8e5a81df01a4076899109a613042f1843b12ea17ac190832713122564359852505c2183c45184cf0fd503b61e583090412043c21d83a101da179407789730be223f4231897b08d605bc48c40ef8bca10ec2f585ed11da03bc3d7875323120a0c0b7c2a522e62cb2076c3cb0612043c21d83a101da49a43f587ab01df1ab49a084a921520a0c114833e81db0f2c184810f08760e84356897312aa03b42b280a70ef903b61e580690612043c21d83a112aa118c4bd84d30982178c07787a90f9e1bac40b84470d5a126c18b896701da210c0b781b9042226341b393a312be065c1e684651222042416c889e88cb11d40dc879316a246541cb80c088c70c9419391c328462444257889e879b0c9419386350c7611944bd4211a22e0be42b08211221249bc3da926d01824a0c29e851b0a2a18dc8a740ed86460c941e680ed19be257c482898d0a9e156c2c2444780d20f2c184810f08760e8426984c10bc61e8c3f1926901df1ab41908327095248fc23380ef113d0e9e472851f11f10e8617c898512de060c354849f074e0e849f943a7930a0c8c40e85651302258c66f883d1862118a1d0c325064e1ed4936863b10b5043e1e5810f10e221ac0a492690fd61eac35492ed108e508c433846b0951043e03483cb09a613042f183a1074e0a0c223810f036a0b8c354802b064200641938111120e109493484672391043e1d0889b07960e841d38283088e171403484d30982178c2bf810f0a9606c41159423064a0c9c1148e61105e20e428f93aa8aff08ac114894f00de20fa2a5c3a705060f2c1d084470b8a1aa403484d30982178c2a5810fa8461aa423384910306043c4bc454b86420c9c21280eb0306508462a444785c6227a1d3c3a100d20f2c26984c10bc60e9c2bf889e874f480c3a687e50d5e1714838854a874301a41e584d30982178c1d382830d5e0e821d3c4d3098201a42f180190056058408883cb256603c44c285c5061a39ca184c3090796134c26080690bc6111c43888bf28321abc1d3457fa84625ec4c2846b2201111e18483cb09a6130403485e30d521714223857f0bd641c464687ed0ea64624435457f8a961f54435454b8b8a1aa41908323064a0c9c64683a10366179433d890723d2508c233842501d62254490811308de10dc1d8895a888f506445c941910961104213929711550c261e584d3098201a42f18321064e10ec22386a90b8a0c24a0c88b5117241c497687eb10fa133e3d58107262612a2184c5c50d520c24a0088b511724c5483843098faa060c4b7894712c649a43f587ed0f221d4c96d817d0611111e45f89850faa50621e5c06907960a0c464822900e2207a1e5c06911a62bac8b7846b22922344a11887e874f480c3a887ab0742227ca118985242e25ea1d0c02b0642006419381612612044498943658232)) (q (ReplayFast.packedGroup 6 0x4382106c53d05f200ec273918723961c2c388870d21621b9c38b9283250a154c31e81430ac21aac883872104fa1cf2105c7570ec242c43899283046a461a0f0c05503a63ac439c8f588347074c0ea8fe5044a0be43bc892b12662224429892f123e249c2b086b106ce127c2f591470afd01560d183db0e72124c11281df03aa007c0e984cb05d60ba416f8eb11f021c0c1ec827304ea01e484e81e111be244c7f282a30e460d5402a41e1844a1c0c10681d31d6209d413981df04161c8c151801f0996074c0ea822503be1c0c106820b1fca0d5402a894b12a6223429091ba80ab1c0c29e822503c2075421b81f900e63b9479c8e391e1e202443a886f0b3e170c06780548417238c440937311ed068e1ed8739092608940ef81d31d621324381820d04160bac17482d7045a068c39188e300e220820d1c22505f207540e987551fca0a8c0d1891f10a624cc497851d06ce127c08c8bbf0d524d220d1c77b0eea068a3bdc81900e2215a3bac06d106a20b492588408e73130c265877487b7124c26184cb07b614c429987390bee08b43bd45f783aa074c15185f68ef708940ef87548e73124c0e982af26d1130641880711271124e260830d044a1dec4938493045a24ac35b8739092a12c40fe91aa8e731304186877b124e124c116892b0d6e08940e981d50e72047c9fe829d125e1794290860f0fd21f3c884449389820c343bd892703a6075439c8fe5123e209c0dc849327fa24bc0fe933e8ef71dec3c980710faa250a3c9c7d510751dee260830d044a08b43bd8495060a1d3c3e787d512fe07f4342477da1820bba3bdc22d03a61ce49fe87798faa25fc4c18a6d0edf1484762473989820c3411281df11be1ce411688f714da1d3c3e782250d0a148c471473989820c3411281df11be0ad43808209104208c40db83050ea21eac39c82ed11fe1dbc473915911e51dbe47992bb02a6485c477473991be220447986bb0e7248fc47f47398d821764305886311dd14fe23c8bb289831ce411281df0982230c0e9853f1d611d56410806d109d14fe289822503be23cc3aa88df05c608ac16a82e5110214fc25788fe8eab08941048303046216549b344c18e7208940ef81d31d6208a446f822d11ee1ae4183874f0f9e08942b084c08e7307540e98eb1098617dc26583a10a5d1c8e0ea81d30542459a381c1d31e891c0618682b28dfb3f9415d46fb813e00340d3465f8332197a37cc1d503a64b92372c1b706151a162b08854854f1b0c1534621836a46d230ac3910edd182e32391b88647055419145a781c64842152c2a51fc116960dd8cda8b471aec9c145a180724e2a2c2c1af0e01160624f922c8aff06a4877454b83f23d0a2a0cfcd010e37621e7c0ad079d14fe1128909104a24348a888dc84fb1c94391818904fa1a1228ec9030286222228dc88908ee245a107c20f0f6d145612f927c89a71d4418243678c6a18ec31e8922867f23fc19f836711010cfe44088dd067e05244774495a6b2249c0da8852874f054c24391b6864f47b49dc4225864e08941d3821f124d0e9e1798327074e08944b084a1044220ec04e81b7044625fc35c8b3f0ea21d243a787810f9e1252112c32704420892249c82700da214a112c2250faa209c0388912844b124c19383a7044a0f8a267c5210b0d13260e9830d1d6113062898586892b07540e9855f197e4f048eb91cd0b0e0c6c28984db0a2e07f47a28eaf0a82168c2d387b489270c9c11184c303a6132c2988f7488cb468c53644638a46111e0d980ee886f1494291898a87bf148407743db83a63dd21ecc1d31b9d0f366e481f91b650e9e05b8575275d0e862ca936886d314fc2a4858086cf1fec3a99118867f11cc3bf4327916e0c9c3ea88ae864f0d9c1b48327074e21240d4833f11520b5445683a1265d0cfe18681d503a617dc1b3833f09aa130c0e9865705be178c1e5cf631df50e9e0ea81d3074e4d1445443a7864e0cfc16a88ad046a0b9411582e3118222ec43d863d0d56497c39d87f30742198219fc33f06d30b8c43d433f867e0d9e17288c085034fe4140433f82c200a400b833f06ce21241b482df02210e8623c88b686d316f416a88ad061a07540e985f704f222a4452823501e239721b3c43f067f22f42e2832785be22920a4c15d02910c262908308864b006432191408647093416843218d66025218bc43123810c260dd82f78abe03ba170c6150c421a9216ecbeb157e11cc5f042d384c61e8401f90c8850717d42884245808203445878330845f2cd48808b1e844f1abc944830684230064326865124f5069627e8054834721140388956830706bc0d681ab13d105260ea865305a1051e0948603255d03be35c929281db06cc8d98cf881431adc93340198032028421f886b00e6251a050c309003210fc05040cd86ba3faa050c0a1103601c442c40a180e601b4417409786b60d7c7ff406995d64962015c35f1f4d009e1798145190900868ae8e0b20720e5c6fe4019803203b4141401980321f544c24019803210ec05080cd00d2008441b90a90f5e1d4c8c48366804302849cf89148033028406680692286195c1918325064e110467080ef0042006492487a30ef600ac1ec83db034a009c92487a70fca1cd4359832106460c9c2f69297012a3f54305851d06ba0d7c2cf85cd20521f5c3c18a3e8057) (ReplayFast.packedGroup 6 0x3ec1618ebd0dde1bc437987830eba1f743fa85cd1d661aa42048ebb03470c7c51f87090ac61602014c01f04f6078418682bb025a0ad413982d705d20bac12d805503a6222444e880d110a228401480f90d6a0c1c2df823d0dde1d3416987151d5a3b04100851912a105b60e9816c802f007c13d81e100aa074c302801702c20ba4380812d020e068c0b6c16d1ca1068e0e980290b3e068c7568daf1d82389c01c84e304860d9c94683b71d7a3aec2048eb2834714540bc803b1b3d00a60ea81d31b8e3d4475780871e7a390401c92810f41005e0f0805503aa00a40e980170346079419f827d1c810cfe302802903a6005c1138e2704fb09cc21f811084871a845e385c8844f00d428a41e580aa074c76181ff1f061ce47bc41a3803e01540ea81d306ce068c7618f531ba63e147a3820b019e1fd48658f6b02d2104c7bf41a38c0a01540ea81d30346371c7a88eaf010e3cf401c853d1706472c7408f490cba16747a784091e99068e02a81d30b3e05e47568daf1d82138c2e587dd0fb21d7c38b87f50d423acc2098ebc82f300fc28a416d86ce07540e98ec31ea6374c8898f84803f078418680550346007c15482af118605e41138367086e237c0838881035a0c143a886ff02da1af430588f3185a23ba0b6c88111be23fc0f282ef0cba05240b688ee844f0f6c0d141e591be0bbc15f833e82f3068c0f0801f055e0aa4461805503aa074c7608f5104be05e200fc1a3003e01540e98dd11d8200ec0ea8f5103c2181428a81798c523e1200fc1d303aa078402a81a304fa00a400b801f1b5e371c0f28d9f02220bb40bc8dcd07b6374c32e825f11b1079602a81d303aa371c6d781a301d609741ed81e4803f068c0f0805504fa0d9431481e10e021be40ca830d00aa08940ea802903a6005c113885306ce10dc088816105da05e424a886910ea0c143a49117233e217c00f865d1e9e097c75e401f86ce10dc014801f004a074c00b8ec31e8e3dfc948803b076e0e7c4328f6b04860dcc208845e86cf07540e983671d8609747a9436783aa074c131921c844f078438086f9022607541868055044e0f6421b80f111120bb41fe893308ce124424a892706ce498448b8261010d0f661868029002e03ac08882ed124e24cc3569266844f01540f087010df20f6421b80f103660c143a4873b0faa226416c82ed07fa121c484898708ce25dc31e91d5044d10de0ea81d3257a389a1ecc1e103660c143a686f70e021be408980eb19f10d960d181e100aa09f438081d303aa3f9418688c5119e21340d983050e9a1bdc1ed83d901d60d921edc62903c10f6602a81e1034609f4112830d118a21340d983050e92445c8cf88cd03a607543808fe5101e18141ec803b230e1c2c89790b51a9e0f6c06a927d09aa00a40e98f7b1ede0ffc22783731efe0e7c46543dba30e1c44373803b044a07540e980871e7a124c5ae85610fdd0f6602a81d50392074c7568eaf1c4e3b0c03c8039019e019c3968ac884fb18140ea81d304b617dc13982750982079413e83d91d5d068e0f0830d00aa068c47d843707b6130c15e8a7304b609cc0f244c380aa074c0ea8dc71b5e078439186a704ba04ec6cf4437834601540f081d303aa23ec7608f51086e1c8c353825d0276393a21bc30d057a29cc12d827309810f6e0f081a3061a24bc28e87490e761d440e981d511f63f944b8849f044a0be4261803b07b60af4437825b05d60ba416b81190366461c4c7889d121e1c440a191eb0dce062404d884116ba08b42a7898a87b70784186892f07b608b43bc43db83a6075408f829d0d221a24391822500aa0784186892f0a3a1d2488b919f12ca0824118843707b6440a261c1e103460c3402a81d30a360af426184c88a3b29b4182898b036e08b442044c38d4e074c0ea8eaf09aa130c1308ec30bc619bc1768ebd02d2227228dc1d303aa3abc12d827304ea0f667138ec3019e167c271917c8347078418680550346237c15a86b5060e096c13982750e9a13040f2871504fa080429288e2834707540e98fe503460f64391844083cb07540e98daf1b8e367c0f28dd2898307540e98ec11ea2393c7c281e5819e07943d0449383aa074c27391870e161c34897871721c23cf49be8e3e83cb167c0f243d983c20c340e981d51fca015415e811f053a1a243488699086e0f6475f852503a6075475782bd09261304462891f124e06e48c18261099304ec71344c189261ad418387510f5642a44a144938f26209a21bc4c3099614ca1ecc1e1061a0894104823103a616641ec8f8107b71c0c21b803b09ce07841868225041208c42bc8493071643843df87c521621b9c3af9283250a0afc0b082ef07b60ea48df43db80aa074c87183da89270154261802509a2074c00b8385067213041cb839d1ec910de0f0830d044a082411880550986074c00b83d5067213041ce83db83fe3da20d1c1d303aa3f940f0830d00aa007c26884cb045a35840d1811f03860a7434c8f7501861bec1ed912d06aa1de41e98927195e427c28d8f7c87b708b40f0830d0bf61de40f0830d00aa0894495891b233e1c7c8d741a3845a078418682bd05d60ba40d1427d89ce00ec461918705d60ba416f82d70e221c3447f888111be2374373871722321d2439d91eb04fa02ec1168b5d0a9e23da13ec2250412208411880890af2))) (q (q (ReplayFast.packedGroup 6 0xf9c06e83631ab103761f385d10e06037424c83630836319a2e6d3c700164fd224cc3631a4903761f3870301ba19741b18d5481bb052c1c580dd09d64b443ae87c906520f9c38184670932173434784248b9b129425390dd27d633fa24cc4eb04be4dea1f3c0dd0ba21c0c0a5838b08ce0c6c24c87050e7213ac3478c6518b6109496884fd07ce43742e6859f18bd173627581cb0eae1d7438487c90b9a097c391853d19d51ce638185d118f61a3e252868e8e0b1c0c2e884a50e0a1a3c63d47058e061744252865d18f21a3e318813b0881126624c841b18f1126618d81cb09ce106c2018c7b18b631bc32e84fd0b3a052c1c58c5d0a7a43aa06ec5d1197631fc65a8c5709c603740e6873d0932326c382831d0e121f5c2e48605094a1a3c2204499997632d432e80dd09c6052c1c584992136325224cc73d039a12622e8c14b07161ce465d8c7f196a138c0e6865d0e7a1c7c2e88c9b2136325424cc31b0931174665d871f039a32d438285d08e3f16742cf871f19491c1625284a709ee13f41a78c948ba30c7439e8cbb09c61c14384878b0fae1e644018ca521ba174239ec53d19051ce639c84e709d6366a39cc73903f233a239cc703094a1ce43188441025a1f9a39cc263007e07e466b8ce321ba33142cf87df10051cb693b87c68e071c0c0064723894a128c68492731b0503762cd859d01ba3292381c4670326066c391872d186a02940b480eb02f632ec0a584670d2a1a342518c9f08060e8c3818671196a1974570472d83f60122391c04903f61c862338cbb192230d405280eb0fc2109438fd0dd190d1c6601183fe8d3f27044dc846b1375196693c82b48aff167c401449989fa43aa1f0c21d04610bd69398d16854f04ec109c6310579052e0a5857f0946084c32c82e50df61f540a54213829615fc25182e305da1f5434f414b8afe052c3908b8a829715fc38f8b3d094e2fc410989fd02962fec1538b0d043e088c5d1929517f10a9e252857f17e61c7c59e821313fa052c5fd85eb09462fd432082f5094e2fc424c8565054e08ac5d181b70d6a49ac185421389462fd432084a717e212945f981a10d3608b4110822917f22c345d1855f014e1ae49178a6d16ea1d2488b873b042648ec87e414b894615fc5fa86410e3e2cf42538bf1094a2fcc05d814b161a087c1118ba317f20f8435c855f1a2a01b49178a6905522dd20a5c57f094e2fc404e84a317ea052c17a84a517e612642b282a704562e8c0db83050fde1d440ee81df03122dd408c93fd14d10a9e05d82bf054e15fc38f8b3d09462fd42538bf103421a6c1f08d6d088a356c9cd838107060774266802304ae1c6468042a78afe1c7c59e84a317ea129c2528bf30d2a126486e87211716190439182f51746087c114822b161a0f845fc85610e5a34045fd8235054e2dd2396c5eb0d6222c2391c57f0e422e2c2528bf305e61c8c5fd85eb0d6a1cb43a483068e5b128c5fa8641094e2fc424c87b50abe15945fc822316191c8e2bf871f167a43743908b8b0e462ff423386950d1a1764338472385e6128c5fa814b094e2fc42528bf309323b6c5ba917114d204640d992030ea2062465e809d161a08844fe472185b60b6432c471f85d60ba432c4719853a4ca2381cc9b088a3292347c68f18ad1bee9938aaa8df3318431888728d3f2e842358ba88d1f04ec645468b94fe299a32cc57f0946192c5fe8bf508e62b32325c64315a211ac565464388da11e45fb45f78a3a2d022f9cd8504c632922edc5d118f6315c12f8c5e8ba32a64685825d197516fe026804f143115fe25384a30afe0e042df45cb89ba138465d45c38b3a167c69990dd19f915fe34f86950afe151a2dfc5bf18a20e546b345bf873e0e4c620457f897a128c25383830d1e15fc6a0839f187d15fe1cc839b18a115c614d829d0542095a080cee704c639a2058c0b1016a040228ecb3b167a11bc5a3451ba73a0a7228ccdb31bde097c6eb450784c6397226bc6472551132636f928489871adc2c344c18ac203ba24ac48b02a610da249c05d1afd11360448aa0886f06fc0bd414583ba455c28280fe801305140d7844c8003000400480fa87b7132c282850300c200b21ecc2cd05dd0d9e5d68afd16ca2b4c5da4365951a2a945568ad3155d0cfe9a6850f25890be634c868b0c650b0e23a91ac8503141c9d940198032174213fc0190bb509f600c864a82b700640ad40af803202ba11ec0192409089e00c8642844b00642f9420f80324772106c0190ae102a600c80a882030064080420b803249120f2c01922d1078600c91328393006485241a38032429a016c019005905b600c84d680ab1d343a487350e760a02014cd9d1b89007e32e84b2802f0784186801f04f6005c13a9270802f007c13d81e1061a005c15d812d056a09cc12d8055044a07540e481d302da00a47278e271c82367c71f853d09c6082c8c382270b3e1fd4385870f0e1a391485887830f921c5c94185cd0d4218f43548e4b0812068c724402983c20c3400f827b05760154014892f0a3a1d3439a9255087625c2014c029003e09ec0f0830d057604b415a825b00aa089417c81d503a617b40f28dc71ea23abc66180871e7a09fc0b3853d2396083439a86a90cb2083a0f2c0cf03ca25b43d041e5819e167c11281c903a63ab46d78ec100721c640b4853d09c6) (ReplayFast.packedGroup 6 0x1ee696284408f6f104c1d747b5877e44723d9d02d20c900ae7cf835b005504ce099813901fd1e6634886870c651e4e5cb8aa88f1708940f04435886a0d423bdc77b1b86136c6e0477b89c2139c71047799bf62d723baced31e32370479586c91e6106fe0df815182a205ea3aacb43153a2d3c2af91ba8e7b09f437c47218e421c4239cc27d08b91c8e3e2801e8e4300e437986e723311c7e01d92de8c2717b4309470996ba312436f470586620952381c45b0df315141c446ef84560ad2049c07b02d200e4049911b01f11b2601c90f08d4b191c0af45cf89c6197400f8bc70b9d084617e8211029516262c482ee81fb03440b48039065a1bbc07e46a380f6013234dd0d10b1249ca2e6c4e30a760c74222859d0f6612e43b886d50b991a560ad837b01051a3e79081691b751a366d98ef502d238aa327c43f0a69192e23c846b1579186e0ac81550059048609080e88c27077c86140c78152031a2f9c18f23bd176e17f811f01fd17461bf864f27ca0f4a082c2a10209172e21d81468b8713c429945bf89da4b422ddc05b00ae03fa2dac0e70b7634e22d9c03902d2434a2d5c26122891566131920689270e141c1854508c100360068492850300341404325801a0c92170c00d05c1129e0068ea481af003406b44a5801a1562251c00d1b1d12660068caa891300346a64449801a341a214c00d2761102e00685b287cf00342d543ab801a4ed21b1c00d27890d0e0069026867b00348a04333801a43d2198c00d0b69086e006821a85eb00348ab42b9801a186a0f0c00d03c1069e00686128327003487d414b801a1a9207fc00d034d03ee00685b32315002e0058005011d02fe923864a80c74a3c0b2404da30e00ec9474049898e12fc298400d809a02fc031842900c6064c00680fb0c0a18c4314804919760d7c38f910c81f7018c61a80fb00920d8c64a835b01fe315c006804d017e129420a84011976329427482b9230103ee07f8c57063200c402680bf0b7e0d7c26f8401066232943ab80d11892320a031c19300c603ec07f833d0652013405f84a506be0d6c2208049082a10040968363029635243f38c6681f718c4224406380c6102c07f8c6480c70bd4031840b187d018e031840b1a81018e02680bf082600348c387110dce1bcc2738035009a02fc2008d33063e03441998d290912364c03180fa8667013405f83a51a5d0bd6006804d017e128c20a8413080230fc6a08d45224e34cc8c385c301a21c3c86587c91471068618682ba832706840c982f501d604fc02680bf082a0cca19ec00d240d0cce691800d009a02fc34684a50d36100420b84411a2e318420986050c661674687836326ca0d6c68840b393ae088c8b140a5964a0cf4591400d809a02fc20b80a5093202cc62b80d11976003418f804d017e104c1998c9109d2013c1ad83310eae320c6248c34816702942ed834304b602cc13186f903f2291462d40b3814a176c1a184490c6202941a1825b03f22914674400d894a129c1f383ab01660d8c0fc800c8817013420980be87cf029424c831f009a02fc65d871f192a102c1b180490b960f9c3ab87f10853104c64843e788520734384873d19690eae0528c6704c635621a1c0a51a46322c13182f581fe31820cdc0112445052e6a2835b1ab103fe0268417017d02960268415017d01360cd8049009a029407f81fb19150296052812d068502960cd80a501fe01240fd83aa814b013461d814b0716066c02483ab09c201341f38d0f25a21d8437a82f501490f9e1d5819b009a106c4398d2318760bd4378870f0f410bd602684a5094605a401c80f707ce034417a8cfa87cf013406780fb04c2348a1d5c04d19150d0e0cd804d0d1a129434d8a1a83370eac0cd83e7068601340a58d13074634521f3c19b0832013468f865d1a450eae026819b0806345a1a1c19b08321a3434a84670ce20d8c02684a50946129c2228c0b17ca304c19e8d10865b42d43c18a768337066c19642b9825a1102122d12f01a9066e0a5838b03360d6c122841d009a348c274832b0eb61c5c61d8d1f0d4233b2122c04d08ce091421290dd065a0ae46918cfb0fc230ea122c245066700dc0198c64848b0914196c04d1a1d09160a5838b065a2e0c3128405094a329462b80d1088204b407d86f10eba0912196c04d1916096c31284ef009a052c1c584ed25a21d6c38b82b904ba33ec1f486571a3e155c67642b9809a3182122c14b0716438c19984ed1969066e02683631a210516282853081bb0d0c1c44053850a0ae2026c04d03ba03740248a1900a6051420d835d08ce1a543468193033605ec33885d0828b0374024804d00a607fc39040dd809a014c0a58467094a128c253863125721a3c8b58769214213c421283ff00460912029c1dd0d461a54346814519ea03fa026c05318fe037420e8419080a18a462b8c91194a0104068804d03fa0122026cc91063231fc02681cd02960e2c23384a3094e0d8c64a835b065a1d5c36490a10a6a01dc122c3890b2a0eaa029c0dd00a61064382405380a60124122812d07cd09162f980dd09da107420281f919ae316c1228169187117ce2f987030e0b07e4665470380a601241b181f906b633322f9c41901b9014e06e81fb00a5174625182dd158e11b42358ac48933128c25285db24e617cc63743e7894a18c422040dd8e06)) (q (ReplayFast.packedGroup 6 0x23be89f902f06ba41323c9c7d50f250a06140801b003a23ba48fc9ef08f226ca1bfc37f0c0117ce0de915b02f502c605885f2923b036c224491b8f661fb41cf839d26fd03361a78351098a32da04bc097019924661e180fe84231b0400b82110891245e29e8240833f10e40cf922a922b0e743ac40cd819a3fd23acc03d0eb1242e29e87588f831f0419746e58dca28f489143a187423ac2041c19d010502be0c780af02f51446485851107360e7480e45119bda0e646f441938a22064a489c01b1fb124467fa81ff1dd5243e11192a4921b17542ef816c92173fdc7f9839f1bbd0906273824103b524267dc8eeb04be3fe2483c2d1092d241676381f91e7d23d600e88f492070bd4437450b8a1e142a473c8e71f7924066f581ff1b6523fe0a583430aed23f628a8fbc91f70f4405a89d68a174b141a78d970a160a6a2bac575016e087247cc06d13f923de2ca8e1291eb006c0af85ba91e74c0c8a948f1806e01d2477c15f001923b680781ff1de123ae1ce83cc91d3409477c826304be39c48e98fc291cf404c12f8ef09127158444948e58b76275a471c4731409237e0fc8f5c91bb140c29848db910a095a460c5fb1841043e08788c104ba098c7c648b7a4c622da46cc3b3075a114437c48d3973a14845cd43559fca1102140c28106a923465b381df15fd233e821825f1f91233614382c901fd228645081da850344ec140417782ee05cc07f48cb83aa08f240ac6991029232625d917e918b095c9858448910b037c44245698ad214423f0c1530fc1230e078858491832b5c76b48bf859205cc1774589892a16223f0c487086d1f7e7378ef704ba3f02141c7df0fc20e5c1ce8e7683d707ac14148bd9c623c741308ede90932cd43ea8b1e81c7038c06f884904a522ee35385250a422cda44dcbff113522e63118386916f399c17748b59e0235c46dd48b38d7a18ca311c5430c4522c62a185450f9522be29e8778823b047415948ad86c61fba450c043114122ae23b8ac4915314942918bc290170bfc40548a5898a12f429848a394422a1c52b48a1807600fc6d2489f97361ce63ea8be6834b14f40d243f987f21ce244ec5230a4a2ba244dcbd30a422f4244cd13b05e90f3e1eb83ce84231b04108400988da00222b8c11f0ae10da63558368804f06b401343bd873a0ef244bc4e70aad190e23b864290e31ae48d843b7807a0eda410c5b910e1174635888208adf15bc2e8426b8b6209aa082c11f020909662dc825885eb077417a48958a1a052a17dc03705f5009e24e8026877b14f41de454d8d621532449c47703ad199635486649123120c1d945a78b4e09e22c8c7150401162e2c585910cbd223e57d933f160122365d484791555222e50f847b15090e0e52580f115510e061c08383098a006c0f9420fa602083a444cde91f3240743658ff2910f3fcc1ad8ffc910b038c07f48839b2647fc8724881872e401243fcbfb0faa2e9a417c82f1731048e128812304a521f635485c50c11115622a84968d470e5c351487b836a293243ccaf903be2d7a2b2cb9515f22d7c5c986ad0aca160243ac47508ee2ae2190d165064117fe2ff814a90e7089c15c456d8ada1f42438c2cb04a521be2dd81f28243100420b812090db11042038ce090d70b2c133844890d317ac9fb919e90cf1ad41834865813e07e464448638882180c97340638076018a430cdef073e407a42dd1e310b5217e0ee81f105eb027c17a485b96aa079242ccd97254a49741a7464b83fe07e47b645998d0e1a4c2cc42dd85ba192c562846d17c91cf60f9801b0e79020e0ca80830391096616780e304b1215e17f81c9005a03fc071829c90ab114432a4727814e1c9a429d01b03fe3bd2428cb9f17622dac5dd8ad31605213e0c58436909b077c8cf484b88e211b45e7484189be2102424c2fd01fd09261248120908f176478948458d1242da421c14708810fa613783e89083486429347b78f6e0ce241fd16101a920f659e91011641069618d81a490771f545304435801a10d407f47b9857a1ee241ccb210faa2cf241bc50f069e365c92e483583e207bc25d8cd290672f3c5ea8abb08f220c65e79101172120be5f48b71266e2afa416ca9508ee2cd2413cb91104b1f545e748138c02443a205c1430b090f9e4098b4e833f0f9c20541918322067c09f48238d62183a410c6b30d52308a40fc4e909da4d4479d442989de199c21445e389de0f9c2f1481d9ac60d6c6c6464d84ce09cc074462d8c5a11e42358ade83270bf40a581930c992056348881490373fdc1ad9000903311e49a14817948229445148ad3149d20562a3860090272a040788ae285a3194c953415582aa03fc06f82d08257006c0954811827a04ec0bd480f973e2c7c2e28b9c901b16ec0f7466d8cd219b2405c6010295202634882cb05311fee77d8ed904c238aa3f6c7ed06be38023f9c00d06a11fc614d829d04ce0af208ec6bd06c5018608e80608fdf0bd40fa47ed9be20d746fc464d8c9a05b22ffd1fd0bfe05b23f5c479152d1fa60da899a8817102c21247e39bda378c1c98de88cdb19b40a547e1a64a3a4a3efcda51b5a0e3c6d347dd8fba39fc1ad8e8a8fbb0d7c1ae8e748fb3403c1ae8ffa8c0318042fe816c8c4715140a546178c2e188c0a5412b804604aa3ebc25f1bb51f2e30e862f02951eee6ef835b1bc1) (ReplayFast.packedGroup 6 0x196411692b90442053421f843b008e04b43258401091e09344c3851d0faa184a325c4250762037607280dc86cb1fb43bc802a81bb020422b80dc827f041c09f841307f90d3e931877c827f106c09f414d883605340c881c3275208848ad880d045a10fc053c5351d61009e053802686432afc5f38be117322e1c32082c6837f406c1ae8ffc829b0d941a78321020e1f840e1822d0176104c40881bf029a213c1ee8267032e06640a7896304ae001c1da909d050a13341c38dcf1f024eec3254365869e0c8408387e102c21064096822d082610fc4278007061a0bb417489871aa211a475192c71e620b4c84b434f8642041c20c81c309220cdc89092bb037e0ff40a6843b087e100c186836504ce232c12b89e5098e0d3c0554365820e0c34248843f0876213c0039121025a08b417482210cb2261c6a8861310921f541b28b4e8d47137479b84e31e71137627084dd09b63cea2d7caa308ee2d4a190c13b064111c65959101169d0fee1fd84710b5d171e2e38e1c8c87149432145c79e624254351906e88cb1e4c4bf8be286cb11941b24321845208b495c8321080610fc20c812d11a50c8611483210cb20bfc21f8135082610640e180c301fe1d540ecc22d130e088484e853501761bec6a889e505923d146e78f7d1f020bbc1cf865710fe48042e381d91e711bee37d87d516422bc4549889316551bee5798b29169e1bec54e47558642196417f81350386030c07f8403087e10ec2098419025a0e2c19a912d0746088484e8017045a14d405d851d0faa22a4309929913ca131c1fc8dcf1efa3e047a2834f10321e4c4c092010eaa0292309c8591aa2260405288488a3b42741168535017614743098d5113ca0b247a28dcf1f020bbc32b92010eab076427189268c271d5459445d18a3e3b12211cc0d162a2de45698c14864308b49df82a105560c821b2c6b9221221c45884321887e10ec2098221045a0b5c175832106ca1f544a38af911522e745ca861316bd0d9628e882e864308b42e887d5128e22a4211912d06ca06bc190888f16d22ee45698bae884720d42118f7c8ba308b428e8989225a0d9c2e88a6d12fa1d34762878f16f646a46074989906a3df46e78f810c860e7c2fd8b7517e6184c58648d391a6261e28e896f8faa22a2469d08720f63c8c3f38e98915322a4469451d930a14744b749858a4a14845f345d18ba22e3c31e8c2293070e7c9004981a0ce416c74587e71e1d09360ea81c305de22fc12680a90bb525fe55f8b070df62e624becbb515b22c4c37dc561237514762918be888e314742388b468ae71bec23b85728fd316943f44321a67e1f54258832116c506c62d2897d036227a22e8c5d11629252e4a58a0a92fb16943f48a5492f71ab4258497993ce27a423589ee92ef20645de49759efa373c1cf8f8088b3217c22c880c88ab217c22a880c8eb33d146e7853d0eb209049bc495b87320e3c74749559b7638541318da88fd306e43f447198e320e1a382c95b0e0924be4e6910113a504460b88110920f241c177446988d224ba44ac49b093e12846024643959e190c600486b88f211dc4ff472b937626dc23a89c08bef0b8c17482bc8a3b0fec54e44698bee14742348b4c88471f5443a40bf884602fc5668ae708de2b72381c1f10fa244ec44a4643959e2bb423b8c248b9b11d423d8a9c8ae72acc2348ab08847190c4aa41eb8ae607aa1b8c68710d500be35b91a0800f165495c400581021c0a001c035006200dc6da909d1b76108c6e284111b7a1674002802f0e560ce41d18db9084236fc22283f30daa0e2c00180071b86173425a877306e1079e13081e68e7b074c39e44298cd610a2435c69310d5081603c9285229a08123cdc1ff1c21040e009879a805b0434081802c92e73bc48f08fee92e3131c2fe930292d725ac429496f98421f545e145ff8d1217fa4b6c1f31d6125ae488839b1201259e0dc92f292cb38740ff8dbe92c72214128464b8c964e224aad20b12a90fee2d7846908ee2a6a074c02301d20fec1c345f1a06242f42f84961936211dc4e9495fa53205ea049c3950125254e4a982b4926724cc6c58f0909ba3c124aec2890596052a467c8cf1e01256e17e825086132f3c5e88bd317220c245e447f39a0a1fca187c30f0d8d256647a81f292af3f9442c495597fa11c460e488da1a210920fbc28503ed21d643a888c92a7180428d495180da28ba1d5c2ff069e21641d58d9706a2131c02c82ce850f0a1c14482cf0cbe03fa4a7c1f91f0517c695281ef0fa2015c1e945d1984230345bc85f10ba21c9e0ef8726929711e450849478ba21ab435b8c268aef15dc0a549438c623dd249fc1f91ef124f6843835f2085146e28d82b48be32ddc5be85f11831246663a89188aef0bd42bb493b9e0207e47b3493986320c7c81d42cf81fe0b3c46d493783920a72499cd8b09d613848264899913207ca498ca4300da276a2c1c583167d24be28e8b52925b054c22f47b184d249d212cc7b104b124ae78481f91ed509660f8880d04b20bd2494c0e52721249e79c81fd1d85160e8d185828d3b00f46dd45ff8d221a6434e85fe81c7038c12a4925820e4552491cb45233d24861c8839d20e51a2e526868b22011f063e085528d4b07c417a86490d49204e25d84c5098e0ee440946a583ba027c0f881ef101a0bd400d801d0d49))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c15e40e38662038a397c03b16b9078e2cf81d103c61c1c3978ac88d1306a4982424b849625c20ecc6910d120bd40ec47b18d120a2438241fb8106205414d40d59d9607e47a081ff1f263eac116850522223eb4053822122a609ec1428f891d9607ec3d8870b225e16ac06a8e57080e3ea2427c53522d60e820fdc26303f51ec6275803503b61e840fdc25f1cae3e2418687b0811f3f7c0478f531dd207ec7e280071fcd0d5602f8354811f3fa46ee88591fce213c7c682091dd2021c89b825b011d213e4278fe710b307fc77448578bf222ca427c9d700b614140f8884f000e3f7a047c505011e07c44eb885700b6213e69b8c371fbd023e7748fe9006a213c7c6871b00f21b9c3af8fdf011e165403890e7103e3f3a42bc857061a08c42ca8fde90af029c318924c909f082486c8f8c8247434467081228d8b1a24362851a905f0f9480740919222024448045a58b4a0c2a411c21d2179207e2788144871b0e344ad8e7d072639da40cd39321c520462858ce0850f4a148ff8556849f0574168824f01fd038e14380e2900b188c47f44d189a200941c442078a7a081a1f5c03d07d647d229bc53722310f763108af083670f745d181b314d10f760dd887a86ab140ca04429f82960a2425341d9851a07c20a3c3dd04ce204414f83d7014e08b417586c70442030c06287f31032051c1aa828b051a03fc00281d8828f029c4028147076120668fd88049023029c0d043dd85d20f721fbc1ff1dfd0f7640884f50442029c0d082d704ce08b44028fe50252074c9528ce10186031407f892907ba0fdc46348118442029c0d08267014e20147f28129254a218a402c0a70881051e0a392a51fc91fce9528956836b06d451d81b316511fae20b83b28f6b1a04955479389e20ce2095c43902551df6843835d20ad1d561ae8dfe836b06d40dd8a328df73cc41ae8f0c8d371094218869a8c9f193c0b7465f96de297c08d8a428c9f135c37c867086ff0dfc40a46098cf61822326cd5103fe07f492189268c97139c3514613a2ca208a306c3c1029b02040a6865e826b18bc30e83d30f96020409a45cd80f64f1a2d7c89d15861484560451d8a3e183222dc1011fd23cec12e8eaa88ab207c89342ff9a36433211ec0ab08a907b60ff8e3a83b3188c2bb41c3a61a476a0c8cbeb03171f545cf417781020e120a6c45b070d04d622d88b882432afc3ea8aa8814f029c116864e814f070c053810708760534116843f0322047c1528177189a062c0ec92bb026a04820bbc43f014e041c0c882a505da05340e193a9020a047c3f0843b0186176c0f680c305fe011c0bb851d002e08f228ec22d07ba0ed40a786c705fe42740b080bb0b5e0a3402f88b9130e1fdc41387b30fda147401545af845a0f741da8161017602ac3da87f71136373c7c08f450a3b4eec1db903483db1244890864b076210140f64191814e041c28e82210321147611480a708cb0ba432c4455a622215a1bdc35b1d090c2618485cd0b5d0c265a087eb16790aae40d933b0cba221a0c8c1c30322456c4068eb08153120c1bd83b0814f08a421f80a70876053411685350bae02a40a6812d045a14d420b82aa814f02a40e18221061208b40c893a9087e20340534379930a2fa2013cb9917b22c1c55f8be1004e2faa184c229087e08b429a80a922b6105c21d814d06120de428883ab812e209a1bcd1c11d610aae4b582aa86130534054915b083a24cc21f843b025a0e2c155c22d01762444758898723823ffc04b8804815304ec054428192420e5c81a424d90622aec4258bcc843b470410e8575264107660c591150fe506660cc8df91c420e6470e41998332412c1cd909483330e7c1ce9046826b14d41ee81d8824314d41ee8d3d0611031e01587ed115e1eca054c0a9002e031a054c14d045a02a49df82a10556070c110843f0242070c1269115101a3dd2090c22d03160f741da819904b6088484e80bb05d60b5c13a86c7130e048424b845508a6373c7c093bb206a4e244908b8282430ed484e8425125217c43fb8dcf1e8a3e0403c93bb009a4e22063c14d0152011c090814d045a4efc1558135087e070c12683b3018e1004326424d845a030c2518987013e07e46564121833202a4155822d087e0bac363912d07164efc150825b038608840a6843b213a04b405d82d704ea192c4c3848305021c0c6e78f451f022d7403c86e1009a1b747828eb50c2223c2054c229002e196417f814d045a4ae42eb81c3044204d421f843b01521054090824d1a0a1fcc1ee8d3d0ffa209a126d09d045a02ec0c583dd130e1bec1268f7d13ca3f8a126c24d05de057405f424d85fe195c2ea85df0cce19ac106814b051a373c7a289831f0104860548405082a196417f822d2572070c110814d087e10ec89683b10766030c251898703da17543359299075604820f6c005047e22dc72f412187620e2c2eb909d008e08b405d8657024207b442484651fc507b62ef837902b624340f6895282431ecc3f69201005502a632c82ff045a4ae40a68135087e10ec0e180a9024234143f983dd1a7a209c0ecc9871d05048611685d70442427405d818b07ba0ed44c381d90df6354494c89e5117e373c7a284cd1f02195c65889192402248481a40a98cb20bfc0a68135008e070c28e80ff018602a41d99209049a048228ed12d0716) (ReplayFast.packedGroup 6 0x1c4c3ce898f1abe108463487a119310d2e29b803906aa127424f849b07460d4c3b3871d06962fcc1cf84611af632a434a93da88c3127c24d8487090a18521a5ccd90ade0d2c9eb878d0f0e1c4c3ce898f0826106c65487a118e10d2e21c8d47068e33540e9834b1afa13c428285ff04fa14b4209858b08c10d2e24f834a8e3b127424f849b0e3a30423b3c76b0ece1c4c36a879f27ae263c4c68d7b0f421084636471d893a126c5f0843b00e629f230acc1715b2153c0448a028a6f113c693803906aa323c29b839f1a6a4f7c1cf8d35093a1a5463145378076138c30a8d3127ae33743c687871a6a1c7437487130e2e0e948c3825f1a1a0c344c18cef0aae4a0c29b92848c2b262c69a93d10f3e1f0c3508cee889f0d5401c84a1072e353c3b986d50f3e4f5c9e8844f1a62100469a444f872e12846a787730f3e4f4436a93d70826100c6bd434d873a4f3a1a3c4a1093e0d3201cc3471a7e106c63b8413007236240b4841b18ee0d542018cb31b02098c86393d6868f0d5427483471aa6113c6c086150476359230ac431077e2252227c3471aa60d54274823b27ae359436a88f10eba2eac6c4434786b600f41aa84e90c2a46746b28d81089e36245d587570ec60d1a227c49d0936113c5f0498f873e4f424c6cca90812328a4c5c49d0936113c1d28bf487eb0fd444a423b872208ec9e64359988635bc1cd8d2c868b0d641a24989880235aa1aacd9906aa32e24c2c03d09ca33921aac9891a86314c1ce83551aae0d6c876834686ab314c4c48d4309ce35e44c2861503f207fc6b48ce706aa36524c2cc53006a12844c28d6900e24eea4c2cd791fa226121a3c4a1093e013c1ad8346931307fc6ca84f11af216540a2898583f2339a167c691059e0a624c1c49b174525fe171823081ab01e403d80d492fb13bc312852e8573279410b82b88b331664879497183fe3cd2006c00d06a125ae3e788708fdf16ec3f749678b8a408a4adc62709e2256c35f89638a662576333834292b7189c29a40fd9eb637247218f5701fa3d723fdcf2902d238d2283c7fb0a0e22ac4acc25d011d141e12f850692af07fc76342c582860b124a3c1ff1aa11d0e1428820813f027c3a14147813e051a48ec09f25b9201604f8804849f027c127429f813e0a7a071c09f01c5233604f88cc826b027c09a4459813e1162481c09f12b921be04f886e8e07027c38148fb813e25622bbc09f0aed204e04f881291eb027c48e419f813e067a472c09f1205236e04f88da91bb027c47a48b9813e22e2442c09f110922c604f88b0918b027c4624623813e188a456c09f115921ce04f8872886b027c21a466d813e19b2214c09f0851178e04f85e28267027c09947ef813e1fba30bc09f0c2d1f2e04f87ca901b027c406478b813e1e2a2ddc09f0b7503ee04f80fa801b027c0064325813e0c92170c09f05c1129e04f84a681af027c06b44a5813e1292251c09f0945112604f844890cb027c6824343813e0d0a19ec09f06790ae604f82b883c3027c0f041a7813e069a0a5c09f029503fe04f80fe8e6f495439b879106ba469a108c09f0b1a08423dad35f0a3e1ed235dcb3f23122fe20d5c1ab035a293405389e289933124264411982321aec97d40cd877e03323bcc56b244a23ea384c4f111b9168601d84e7050d08de02283b281f305a413186f50dd2168403680f8813f329c11b809f195908de11b822d2572219211bcca7046d08e63bc82390e11027e0fe809e846f32742ca823684ef09dc47248f38a0a23ca494ce2d03f23912491d19701ed16b62d6807100e6267a490c2291721051e1168535028d246643c8af912462e4a461c06d14c10bfe06882fe9047167c89a41e3819e078a403c1ad100116de2db89b48e870a2c40646b1806a00cc71946098d6e050c46144cf8d62133a18cc6730c110bee36583b70e862d72065c07909ca0c6429e816702c600c440387c106560bec3558757017a42c486c85610b0e1f4c0c480cb00963122135c28504d5200e1c7839f0502200c1a9841320bd200e209907e871f37041c7841b1b550e3e20c8e230f420e3c2018e18871f1c3c3e482630b3a200c2098e1c85030a041c78397104637e247fc3a10461208e2098281072e0e4c70e42819c0e0e7c837841305011a5e2c783e48d2b4f4c8664025804a1a520e8c31f03a10bf605b882282ab0bf40aa43f9898e0fe2167c697059d1ec634c87b091e30e9445947e980ae4fea0d8c7e903610dc634b8370837706ec98e80a712cd23a612d88e890270e9448c47c189ca1f0234ac01b0d290fe625f83f8859f16e416744cb8996204a471c1852065234e791835d1e15232e05382b28d67232c35986b51731232e5f486bb173913862708f2309be3c02270c4e109da40fa45fc65d050d04fe0de813e91670efc66c48ab9c7a22ac0ff8e7325723aa2397c43d2381187e03f861f0e5d220e1cb8882915722ac0ff8e3c91573aa42ca8e9c913b029c926489b84b60af2449c3a521791d563aa8e1088eb224c23d8475157d224e4558bea8c03131c00b860124ba0ccc12b40e981ce03a2447d2511e61221e0cb818f02f508768e08575275a0872316c62d183521fe23c88e283a30744650487b90f62cbc1768a9290f70bac17482df157121665a7822d13a50ac605382b082230e5c872807b250d036606c81108663)) (q (ReplayFast.packedGroup 6 0x7dc49f449f81d647e412d853d0076436410290b102c21efc44b86570da5127684486cb2086422401d8b5b02d2104c841449b91ba07d2057c197015d124e40681530e050eb61d68e1307e9122e64990e0890f104c77a442185f600cc209901f1bde05a4210900b072a0b0436f90b50f06100c80c846181a229da210d01f1bde05a401983532006100c027901901a20d4c801831b1bde409443084c91f390bee17d8e2b1cda11842ca842088c307fc737442189e2108217dce2b03fe0bec737444f8ebe16fa17dce71089e39ac2308b8305f63952230c39d1b45113e22785951cd9113e277842183f2051472142fb915638ac73580430a0e08cc2df87610eb61ba438b88970cba0bec6d1440d830223221fec82126361fba1fac40d07fa0fd2206cacd0faa2aaa1fec07115750fd611489b687df06e43da43e18f320d8a1e4c3e511260f8a1cdd3190985070e0e183d70452156c28983c9014e08b40d9839b17462fe42238a6887930e2c66c83c1000e08b49ca92ca87374d8c3ea8ba4838708b411081c28733088c1ba4391844607ba1bac6330f3217e442f43598b1e052a1aac30d04ce1bf21a0cb070dca27d213ec14b04fa22e217ac32d0dbe0b0214fc69f10fe281c2368a0c83f71c14481844883cb1cac4358df31419037e67a86bf12b9033627490e2817316c4137866f0cce07541ba80b9014e177c0668603030208341ac8405113a2042066c847088102e62d8826f05b6095c00e802305ca4a643358667019a037c05c84a281bf09bc60180cd8b6209bc16d8257019a221417682e5038e03342d8826f05b6095c00e82e506ea19ac33380df05ea0a440f982170301037e59683a10d320f82066c66b031e16c413782db04ae037c1ba92990cce079434c80cd05350796172866f053e16c413782db04ae00540f2802321a20dd494c81d503020a442ef81fb09260f2491288fe853f09bc16d81e506ea19ac333869707ca060414f82910741086606280c3110907962ef85b10cde10641d8826f25321014860821903ca008c16d8340843316c4337841907620754333866b06ea08641aa83b303020a241d083e286eb09bc16d928a86b319bc3338846864b17e419243558cd6199c0ea82f50522188c486434d85ea07ca10cc20d06ea202a0f2c5b103aa38146c884f3041902e614f8219046215ac05c40cb802e0792005c00b01950d2e0059130868b002c93641898016062210dc00b0db5060633586670295033610d88e480fb407c77a825f1f7d0106142885e807310cc066400b893a126c0058be1094230241a6803907ae0e6201cc49d0936002c5f0834b00822fd41cd807d069a127424d84a1001630241df834b007210541ad8d4a80fb127424d800b17ea0d141ac400b868a060424d800b00fa0d541c883ee86ab08b424d835513f90e46020807d093602245e7849f093601040448bf3087601bc534407d801615e40c0807d069a0d2c02084a1093a127c24d83d515aa0e441fa87f5122a1d5c25b878307da31b40b48d7a87eb002c1a683d507e90fbe1aa8acc80170ff4053800b09360d54163ca6900e62f3a005c3fd017606041a68041069600f4250849b07160f5c56a8c0d07221394005920104522eb41fa84a10936060456a867f24c60b1c5c6400b8942126c0c08ad5112a01f4020834b007a00e42de849d093e0fd43fa92630eae1d845c684390f061ba4607800b16ba27c41f7816918d90ff61a683e506960d3419483b106e60f8a1c8c07d008231dc0b48d8883030e44248834d03020e441eb834b0652127424d83b106e62f841ccc07114090e460c0807d093a126c1a283fd06aa2fd40a992f5123a23e453441818942127424d8c09090e0604250849b06aa2fc20c0c391093a126c2508c0902a6225403e834d007216f43418181074a05ec0e08bad08722e146074391893a126c2508c0902a622541c8848b27dd0e4624e849b094230245f8848706b30d2c02083910736357a1aac34b00820e741cd8d88869b0d3403e8c6a869b00e41a684051ad50d3601c841506964f243c3879d0652010424e849b06b24f2c6b7434b807210641a58d3b1a5a165429a80390c4e34321a5c1ff191d08ee1a1853280fb107401c40418072010420e8c2e808300e402087570f064f242028c44808308ec61e8041068a311c03e8c4e868b105401c423b883200e601c823b27ba00e41a28c2f06aa4f546194345883608ee01c8c3d06aa08ec01c8c4f188e0e6466e834500824f621a2c35509d200e46278c47073220649e8423b8072105c617803906aa12742008c450d2a30ca01cc03906aa35d411d83451add0d1e0b487a104c61c821a2c98f0f3e1f0c3508cf0847700e41aa8d75131208ec6968345082635ba1a2c39f19b908ee01e834c80730d5433c849f093600e4271834b007a0e749e790e304761d5c3ae87630f3e263c2068d5d1af60e944788bf31a8e338421c843b068a0d1c5ba8bfb218a29a2206c34b06aa00e4271839d04761084227898b081a31a2227c03d09c60e74871875d0f3e263c3b087130eae42c411d8d5f089e461c12d825f1a06434415f928319e510861aa8039069600f4271839d21c61d8438987a10eba1e7c4c78421089f262c6544421807a138c1ce90e30ec21c4c3d0823b19310d2e29b84030a6e113c01c8355069635749eb878d0f0e) (ReplayFast.packedGroup 6 0x3da250c0a70575127e0c6819d11b512764cb8a348903120416f82d5149212745358a69146e12bc17183f4893b0b94240ca4d0faa29a209fc22d0b5a03cc115847f08260d4c42984190836100c116813f22b61204175883300e20792240c3f5069e0cb41fd447f91da0a4c9b4447d82d2122a079c41b083203cc1a9843f23f211f451b8073166111f621f82df058f11f43ea82c688fb2e440398a4c81e710643cc841b213a012c3028403082610fc789847d08fe2f3c5fe80f3037e012c210865d00a2167477c825b1d0111fe3cc8f1305be11fa079d0510eaa1df482a88d301e6403223fc7d504f208cc0d98ba912f61e8c39d82e905ae0fd492f8b8088fb10fc23e85ad179e1f54490447d8832104c21f87991e26100c23e8229116e01cc3458a6888fb10fc2d6444589d6139c844442ba2ce17f41dc442786162cfc46043f391721fda1f6c69110120a6413688f480870fb4021803b1be90fc62fa85290ad10fb634e8f0087270ddc20d909c86ef00dc01a80311b690dbe5f59101173d083e2fc820e8347068c07f42458d5e277c3bf420b828648d20fac3a319b1074e3188292839306ec0c18ab28233070c34b40b380b6275c111881f0aaa02cc282805b03ea0dbc302820b051e275c11082230232074c09482fb032a49fc01983770716011c12281c90cee0f8a1bbc3e5202623f4778436f80b6275c1118534852713c48b540b389de016c31280b2848b4b044b9420b8a0a016c4eb822312fa141402d89d7044607d4147827b041204642aa929b08361154122840706de082c958829286df106c155c4170a210a4e907933b0f76206c89b8f8f1f0e18fc7cb4245806e00d4775420b84163bac7798ed9107e0cba105c1db23c21c2c7dc82451fe104662aa805b13ae04646d98ec70412088c77c90d90e361d7c3fa881f1dd50466282805b03ea0a4c4eb8217023213bc12d862522c6164c19e86670bc504662aa850500b607d4147850714f2106c48481d3032a06344eb8129082e14442df875b0e2e087c1108223238216b41d983b107c60ddc105811906b6206c7c882ab112d04662db836f13e626744fa811913c10dbe036883b149505c60b8817501fd0d0e89d834286a716541a9436d894a08ea1b5c6bd0c150d4e28984f1000e14d43848145067222940098cd907ca070c463838721f21f840538f6104521894209862b0c1615d41b583f506a60bec0b483cc86d70dac1b6839f07990db61a9807302410dae98e836b14aa21d41a98a1486d71f544459101145e1304540435391be1a3219dc6b50d5e309a196c2fb06021a320d2c59f019e0692180c26308410bd646688da81f30a0484a40f782960b2c2244051a0ba0d74848404b88261274201804b00a242440ff8f2c80a3012c24e805123823e02028c49d083601440258419084e03dc07c82b783fe388207cc4190096100c028841b093a109c07b909d08760bd4180807b072a111407c88ab056e03440b4892d065a2f3453386df00de023207cc445072a01ec2ce80f907da1e1c3b8836d076a336474d430183fe41ca17ac4190096014420d8427093a03dc1a9812f83fe421207cc59d01a203e4a0240f7a13a1a8c6e18f371c763cec0b480d10b3a0fc43c687850f0e1bd437486cf0ee21e742d980f7025e0bd478d83531e490bd603d8395088a0c04046836d090211fc25a806f0b8a4d5429342b79c4a22ac0b483f5072a42241a9907680a3012c799849d03fe4252025c49d0826106c20c839306de0144025907f03fe3c82025c04b035f38440ff8dba8097427402584e30cba03cc719868f050e3b32079c65d15b6034e0ff8e9880973c9c455804b1f6101461b783930836427424e841308320d4c66c83b5085606bc02888ab01a205a417a907503fe3c72028c33b09c61974069805115b607fc74840518cba1674271831f1c623c6406881691dde0144186825b117a03cc21d8439056e4e1a079c4e323823adc0e684fb01e642cc25c40f382d21f2437885c901e603da0d7c33b0ef606bc6dc80d31b8906be0d781ff1c4506be3bd833b01a607fc70340d38cba167429d844506d61dcc85a87c90daa1e7c3df85c907e60fb423e84810aa217ac06981af242510ae84e8965063e10ac3518f311c6e3cd478b80d10b3a14ec03d8d4f0ee61b541f8842723823af40e69220885710ac0ff9096885710ac8c387a104be3df4429911f1cc910ae38590b51a9e07fc837436f8826106c201841906de385c74f908f20f23ca43d0835319b21c2c83683b508550dbe19d84190806106c209849d093e0e4c250836f096e0d4c0ff8f14896f3a5478f834720f90dbe20c840308360cec209849d093e0dbc0ff8f1e86df1064201841b07260cec209849d093e128403d853b09ba42740ff8f2f0ff6197466c83b506de1ddc85a86e90f7e023405d83e50af21542250c1ff1b790e4e24e84a10676200c1c9839f03fe36e41a98dba89430cec24e8803082625941cb81ff1e420d4c78b449f9e56200c70c8ea121160d1c849449d89e2140c3c98533002210e493f411d823a0af20fbc6e70de605a41cf892283130b2c42a404b9aee012c0fb82bf0939012e068831f0a7a139c03c803b03b644dc8e58241009a1c2c388809b0d5642c462486e725064a1431e816902ce058c33087f9009606220fbc0eb1ae647e412d849f0412))) (q (q (ReplayFast.packedGroup 6 0x3ddc7ba84f104161ac47668f271b763ae429e807909c6068468c82691e1616342c9831b09fa078c770826703f507de00c801526d23dd4105825b25c21ec41b8833d2571006600c81a192864da20b1c0bb0c0d00660519369061a3dd4278820b04d216342c981a1025a04f419c841308060e2c7ba80a309e208ec3488769214215e49b48f770d620b3c0b1801905ae0bac32a844303ee0bfc06882b883ef3c7c0fc8f7080331da4424851b056a257c00c890305dd058e7bb86b112aa33440b181f70e450a9e204868e83433dd42c99369061a13c400b81a1057a0b5c13382eb054e14ca167ce3303f2391a15ccf2719ee3852153c4f10a0249741a18937067206740094269861a181c29780a726a6128428087f082cf05b4149862b0c461eda0b1c93f1e4d028e7d090411bea3c040b180a3250642c438581ff03f2461c81f8f6704b6082c2828fef119e036c142837103e20c3415c41639cf2058c0518f010416410c3d0870b21624a0c6fa40a39bea028c821820b02c740fc0ff8f0081470afc0518e7902c63f247f7826924660a1449d4163814639e4780803b09ce097c0ed870d0e2e1a8420b903c81473c04273853d007601e41319137054e058c0b380a30f421c3438b86a1080240f2051cf010f421c3c3e4870b0f061c4c3888263039634ac49c903b0b3a1f9c06890cd0f7a1c1c36b93750c761aa42f48563022a028c1a542a79e02098c3d0870d0e2e1a8481e803b0e221bcc869840120750a5e03c921b21b108d611a82968533408c0ff8efa839b0e7490f411991d63d82059c38b01661eec6f288b3259502ce059839d07164e5c7f688b3103502ce288838b0062082c7fc8ff7272e3fb4271859511663fac08c8cd90636013c1f280c50802229429a8ff1102612940598fd91eaa01dc0e684fd1f1e14f4500841705f5095e29683cc849b113426941ad836e06b44de421387ae0e22105c6250a8e09d429a8cf50a0a0e820d3c5050a66049609282e505d6084c09281a722a6275c17282eb05b60bb405382a904621afc2c682a6834f04940cbc2232571049617284f105da049435f80190b2a4e5c904860b049904961758535032e1af417282db09e21414176812518e63c4c3238221034e297424d801d038e04e40cf41a78a6a02cc1f6888d1a6d04961758535032e1af433481a7044204920d3d0311b0e0d8a092c46705d614d40cb82e509e20f240929397091e20c20cbc4bf0d7a275c8a98357003a082a092c019103e006429a86bd05da04948e09031254a4fc402f8d87115a0b9411082eb025214d421e81c725720b3a092c01925724b0200cc2eb032e14142ca80190b1a08ac35f8223254a069c8b584f12142454c4eb8125003a006c2f082db05da144c22482570d4e0a9c14c85e522be123c1c288f7075a2c840d4929e854f0a3415e814b027a191c46e425791ce0a9c40e41a7832e088c8a980170649006600b8019237a159c0d3422793ae178400d88d8832f065c1d0420b85b6095a0d3c017044e069a0cbc2d3032e163400b887321421afc10584130f2613c43388015061a0dc417589528417082c16982eb0b1a08b400b88730cda105c18684670b2a288c14492e100e224ba105c2d3032e163400b88732142082c2ca86bf0ce2191c186843104e60a9a218c58d0966140c21284310e324e92259d3390ffa485449d92b506f50b4e2c6801710e61afc2778962832f19444ad858d002e21cc35f865109e208ec3248595091e1a442998d19071642842bc8657061a189c84e82eb056a0af4330811f032e04b406482d31d9a3c9425987bf0f8a19bc75a866a8cdf3c3471781f71b6d19ae18d8c491b750b4e33590891d361f9c169908d02d2386a335d09d0cae139c25987c70e26076c32b81f919a225547bc8e4715b63dc2330d0d10a35189e313827312a519462ca9208803300648de423581660a62105c4c7099a12fc3c58768822f136c8fb4055828606b408b823500aa0c2c33986750e7e082a31fc27503020bba313c26911e9185670a87d71b750c3e317830e8c1b2be43ea8b068c03237444c4315862a071a2ffc22d257117f615d85158882012c8fd406386ee23bc30887ed0a2a2e0c0318fca8983148c26040cba2d6454c360824b01960d8a2fac35b06be3f4a1e7c229079e2e6417b8bd88be7376c0438fdc8bc710e49d045e1a54a1de209bc137038d17262738f5e8b6740840ff8ef88b1723b40a293688adf029c1168a57156a03c4595443382e2066a214d15f0bc2106420e8229045a10a42ef81ab014e11042198097045a21244c387de871f0e3c710447b88f61132237c46f0efd15a67928dbb1d9a3c8479390d9215a1a822adce971d3636a43508e588aab253c493434d91ba0d322a8d1190f2a4742084c6ad11c604222a3c62519ea232428084ff030110b605389e900e22e620bec1070be503063c886ed085a061c0be80c08a6f11ec90691188a5b0bbc7b08905057e22ba27dcf451b9e122c7c0442b88560a6a274c971212d13561df83b08993197477e44c3901e171425dc7d517d112e6139827508490fa63288546829b139c870409f832a027a012c6230299004e009802486771ae419d436b8bb20daa0d5c0b907d106a60d481aa87f313541fc41978976180209ac197026912de1a992c6852b188c3064247848e0a5225ac7050522) (ReplayFast.packedGroup 6 0x145c16e81210322009c5838b8714c20c844a08945048a45b42a4844b022a080c5004157814e08b40da8157169e2cd459484c115e5055e053822d0faa2cac51983dd163d006e028822907520e8c053801b02ae162432390af259210647894157845a2c9c5a491c7168d006e11082e905d60b5c20c801a80eb02b4231401b8452006c11686c70c5618bc343805107520e8c053840308ba214c16e80731439006e06280c300a24274116833502ca01d400d80131132051c0ab41658806014419a83a907461a4434c845d069a0db40ab407580a20cd4062909d045a01d40a3816511f6055e02880450c960ea41c5822d0176055a0b2c051008a08b419a81470c960ea41eb838b0176131489d857702af3df47a28dcf05ba18b490085230cba15520a3c3430a6101d62018051066a0cdc06183a9074608b40ab845f032a01d41ed853080eb01441d483a30806117c0ca845d07f20f5c05380750b4e18cc285886280eb08a4053931d00a20f5c194822d01420a8c21c8147113e108c3ea85a300ea08b45b388d10e6e2eda0a3c22900a20f5c3498635014e4c7402281470af615f429181210c1a023432f816510f22e542c08b5e82cb2cfc3ea8751170e1a245ec41478452029c98e805107520e8c1eb80bb0b8e051c3ea80ad01dd051e02883d7014e4c74194822d028e168c428807508f204820a3c05107460f5c1b383ce811b299450b8a4b2292298203ac0a709621e9c3d4876d0f9e0d840398817014e08b45388685145a28aa022c229008a18141168987045a01143028535014e408415e8419028d01160b280510356031406183d71f02143c114841907520e8c1c580a7017606cc01881cb1e6e3c6c7998f110d4601ec03a808d02c205a40b3804504e6035a03ac4f9009e0d7405380bb0dbe1b843b186cf0dba0d2429380750abe4e148f28b98839701441d181ab03fe41cc20c909903660e2c05d871f0dce1c443d0841b1d4d06ce15b8dc2835717fc0b24197814e08b49ab8b9a82cb01446f6803107520e8c804838b017605920b3c1ed1d4d059620d807b203a0bec0b4808d0dbe42d43c1840308c2405a0a6c0a704522962056c55f0ac24fa2028c0510452029c0568515094102b605380510452106405682b3018a104c30e862f08360d4c0a6816508b60a147c0416586a6014420c841b0c5e187405680c5014e336402582290566104c0a6909d076a02ec0b2882702ce4eec1cf8f7d05160a144328947052a3c5a0b3cdcf071e0a140ff802882cb029c76e82851b9e3df41cf816380e612020a6c22919b2212405382b3045a053441e84711efa148c14580f9052a21920a6c0f31e26191c17683fa81e70c243f08468815b01441518353015a104c0a68f7c815b01441518229014e02b416340bf80e6209a056c353015a0e7c0a68dce815b05347c0405199b202b41a9804b0832106c11481650c0a03cc17c8799118e24040b180c50442215c2fc84890806104c429839f017e096c174847500a210843948ef8817f22dc05f82d9086e479c84f416586a6029c28a81639d62053611088348263115410585d681eb0fdc069c281257d033e053822d09022c145c88bd10ac2111a050c229014e051c15e408b882e106c114808b045a14d44c38ff51bd640847cd902310ee406a045c2730661019e053822d090206cc09886f70e9a1aec5d180a117490066139878880030004007c41b0145000600780a3000223b49b48223103d000600780a30032065c35882091eea000476681cf1e4a38cc6dd90d900f21c6c37380671e3e0c7c06886d700ca013c0458f0b0d1e447c20f92e080cf096c2da840f25c100067ba8ecd039e3c9471986b1041236ec86c80790e36000478f80d300ce03240678ee104d610242b440678de6019c36b40d39eea0c6c18b8f0a80cf019c15380f480031bcc18f80d10dae019c0004019801e028c00c80d31eea085c104823b025e058c0978f7503fe421c279814d04b609747ed82850356208430b416384c6053689b879a8033065c00740158be63f740a68f8a801f028c3588015254a003c7198e591d0a07fc02782fb1d3200641058e9b1b52398c97088ab230e01e4385870d03a21c5c74a84090ab5003e358801702c63b3400788ed09e214144eb9153002200740b381f6801f4a94785804f0636073c0ee80191e4a36ec7708079019e1b3400786d1052e1d94371816503a63c8a0b2c7c70eee14f418d81cf0692136c27c919f27361c1c392839705e20b042d487470896155a0b1c1e302ca00640b1416591da082c809416383c64a9435881fb0416058c12e81ff1fb5058e105823b0f364a940b287110e1a1b9c38b8163019e072a0b2d18702ca42120e5c0790416072a11dc1ff1f5d072e0e581ff126a414a0fdc1cb0d6242247d890571c2a023c97080790636013c614918683c71ac413184eb03c607dc18687a10e161c44387870d225e1bcc37387c90e2e058c06785ab04f6316415d812d12d1058e7ee85f31f16376c0a68b5d0af2058a0fbc8ed11e6454c2fc847e83c7005c00c88ed09e214144eb9153002200740b3c29103c6092c0b341e3852213c40a281a18b1a164c07b4019861a099c14289e50566454c3e89081056100560518019002a07dc7bb8f7504161ac40d0844503f2076c7a18f791b961c3438b86a108263dca0d0c2cf26d2)) (q (ReplayFast.packedGroup 6 0x124491c83b1011e134405080e101ca0ffc018854306fa22c41708425021a00b406c85bb1d6100c605380c505b2030c116800904420f5c220801b09220ec404780a102c218141c580bb1cbe00c407f8435086e01dc20e8131009a027c04b8090809b0ddc7c08dcf1e8a013405981cd2402170449540e5845a002411083d7014e110406282d9003612441d8808f0142181405d84c70b3613342e98e5f006221bc03b80b281c308b4004822107ae029c22080c505b2006c24883b1011e028426886050176001437c8545227601dc32a827f10de166c059cf811b9e3df47a281cd048624aa050c62b0c32012445286551009023e11080c505b2006c24882290012013c91c81610186054c24a80a921aa03fc8958407083a22dc050800704ee023a050c691014e110411080c50452013c3cc82b3013e005c49b409590a6027c7be408f920a44a47b083b70799015626385050ffd008e9f69101004500c610983868013013c00480311139002602a803108521054004407580364b2a02ac2210012060400485df006208b466780090baa015400d822d19b205bc83585091d61015600b820c80631764004c2ed05b60022011c383163d0026018802307ae015411480a7045a02840048aa917222dfc5cd838308ee01d2004c0310452029c98e802307ae0154027822d001212041fa8ba5011e1ed42338573276e2e9a004c0a10062008c1eb80550452013c00d8095016600240709025209e0cc41af86312131025605080310452029c98e802300aa013c00d822d0c0a17ec198844109620aac3d387a305f61f9439d856f0a3a147c13092ab012a19ec07280f1058a291a072caa7154a43f486d934d15620efc242869a801300c4114802307ae015405980730452029c98e822d029a295c50a8a4706d61adc89c814314a61e9432090a300120e5c61540e18452029c98e822d00e6053452b8a15148e0dac35b91390286294c3d185850c824632059c57308ee0dac55b40a1845200c402780a7163e01cc51940318faa0152011c0550cae08a4027801b045a02ec66c838b05da008c198853512de00c2047d101107a2e943048b8080eb1adc20540558cae013c05382ed011e02cc03a83d70046110416d833f014e013c114801b045a02ec29a8031115222ec2d780a115022e3c02a8b78806324cc6f59021006248047cd40b38452013c19882ed004601d60478229014e0bb498e822d174601d45fc402386d61af4027801b014e0f5c247864f18e6008c081819e811f0bb4027801b014e08b41c5808f07ce02cc07080e519b24fb40e183c50f66148c14040e5809e029c114811d003619a43fb40e180364b2c059c229009e006c059836b090a0cc428840b3811e03ac1c582ed0452013c00d80a7269e02cc4658331023a1af42fc88b9004619a40cf40b381660e2c00d82210702046489440b3809e006c05383bf27da02cc04b408f8036023c15582fa811f0e2c1768229009e006c05388cb066217e435e836b011e3c4c1b1934f082e006c141408f86d61af41c586930c8a19a4047819f084a0e3407080e501d1023e1c5810307e5020e14a817680a3101c023404f85d6088417480a704524c74028804f0106023c0c5811514b6130451841158c42471c581408f85d2029c11484790faa285454686211551020e02780510d6e0ba40538229263a12b43d787530f521f3c59f8083145200bc0464083809e014435b82e9014e08a498e84ad0f5e1d4c59f87a90f9e1e8c88b807315f22e7c2b09109058620cc1eb8b9303fa467a028c229009e0ba402891c5032d0146053822d1145013e114804f014e0592027c221009e014405382e9263a2c642608bea809f014417480a7263a013c66485830ac2148c1108b06809f014417480a7263a153c02783d700eb2f3c26082211619013e02882e90a9e020c02883bb0e9e1f3c3a49117009e01d45ec404f80a2013c17480a7263a157c43880ef0a260884583884d233e2dc40ee82a31d61020e0538a1f090244641eb874f14c225ac537404f80a20ba4053931d0106023c52a8a8307be14842c1855f0a9e013c537408f822a0ba402880a7263a08b404780ef0143148c1bc408f814e4c7459f85610ede088458b408395ce2f04612876f16b10146053822d150201cc5f3404f87ae1202026c5d71f02373c026861107d64de200dc41b003501160e182f8803708840418419014218bc0288045045a4ae432580a70452006c12d82b3213a0ea41eb838b017602b43f9810f1ac6251c29e831b009e00a411c92011dc6197404740ad818a030c1168219119a2312041c4190036096c11685070432020c0e185350c56186407b40838832006c283821903aa0314061822904b601441d18337080602b404180ff2532166c00d805107520e8c17d83011dea36cc7778ef30d923b1a056c01b0a0e096c02883a907460f5c12a931b05f60cb42cd8437086a0c04090877506ba3bb200dd09d0452088400d815705d20bac16b822d00a2110c0a3822902ae0ea41d180bb015a1f544bb85c710a63df4454862f05461c0a0a3c4f10a6a18ac0a340ad8452029c056816594aa04560398b98815b08a4053931d0886011411680bb015a18b46118ae3048a154464084e3110502b611480a7263a110c022805107ae08b40568b3f0d721d443a786ff0e8e1f3c2c384db0a46) (ReplayFast.packedGroup 6 0x6e0008f25002b014c01d82230af20ca400a8f75025e4a941ce8d3d0159005600d80150085006e021801b0652088c02980a9073a4ad41bd92a5059d02a696192a51eed010e10583290446014c0549339254a24fa00dc329044608b4029801b0086082c42e80a926724a941d0813b0fd616b2021c01b0652014c059841d1279006e194801b0446014c05980431a7902ce01d8579025e0e74056c7c10a7a08ea021d2a51ee9006e19480430652006c5c180ad01661da412f80bb03f23d2a05dc25b23a6036c14481a08167088c9529153027621b200ac0ad09da014c01d82230af202cc19791e10eb6097c38b80bb22a60a1400a40bb9eee43842a540b3815a0ca4029839d1c063ddc3fe838b044617840ec8cc7067902b611180530742275c00e80ad01660e7480840b38b7a0e848f0825b11ce16342c984b4815b088c19483a1254a4b02055c90b1d9902a62bc9089077a3ec2021c2230086454c31883a0808718c42fc852b04160e8405589d7003a08441d0852b254a178429480430146005c2bc824b019605b439e85391c26404405487c081570e8442791530d820d5a054c0a312161cca029c05301563852029c0ad1b7616f4029825b12aa18546f280db0f6206843cd4053800236ec029832901661c443af85bf0ffa100470687e7015102ce0008dbb09da0ca402181da815702ac6dd40ad815a06bc3188de4815b14d40d740539bca36ec055807300a6181409680191c2a36ec00085591b51014e6f28dbb025a06bc1058631015a02cc12d861503f2014c6e540b384e61a9a056c1af041638546dd80011b5201cc2ac40ab84161e6a054c4171b51029e353929d0f6a17442138b2881430b8c560409b85aa2e22016c02d17d502562ae8e1e8123278496281dd1726467c39287ab2151023e04d80828117467c041c22315f101de8a48ac280eb114424b406794ea0d7c815406386020bea028c2231069013e27585c8809b27843ea89f4805b2e644fa8be9166a30c45ee4013800e004c233802d0a260884114804f26d24f840268fa50001013e11692b900590136053804f009a158457c9101160d0136026839b1731013e116936b032d01369ad80ee802700b428982210452001c0008329014e1ff41d98012805b001c02780a3009a0d7c27080bb03fe36ec792917500590136003804f09c2028c05d8e831eea4f8469e804c809f001c018404d9c22008c7d740459b763c941cf8f2080630ca4000402d80463b32013c41301450096194912509ca137c1059084804700f43a2401b882e1ff2004cb610faa2dd2003c0a7003608a40038023004e18c40048cd9078203d41634009814e006c02782290012030c0628221000e008c013822d061e00b4071861d056600c407f829d004a4f8447040318046009c31880a70452013c9508007044203140048113013e019c075864d01e620f2016c0e30c3a18c407a88b1010603fc04f8f81005a0e7c6e7402d8566027c13d92a106ee02546e78907082e0e7404381610c9a24ac4118928804f008c00380090036009c31586190386052c01880750a22114424b82d9005900c60038229014e0b1a013c0070452029c1638221001208a400d80a7045a01d4288846711e2025c9b6860d06de15842a78271271d008e0278229014e30dc44e80070442006c11689872656004e0b180ce800f001c009841d0872022a009c00707ae08840048229009e029c116802700260c3c15980ad1fc9004e0098023005a009c758402d801208b461b8049114a070c32a84a4804f08a4004804f00460bbc00383d70442031411693e10246009c24984390d8d009e0038229009e029c2f14023800e08a402780a705b2009c16485e3005a4f8416c82bf0026006c1bb838b04420024114804f014e02ec159915305f6031c16e8022805b0b6401382c90452029c00d8377000e0e2c004804f01763f941598256804f08a4053801b06ee001c1c58221018a030c004804f017603fc09482b3101a095a009c01b008e001c06280c3001208a4027849500260bbc0ae81490345001e11080c501860024114804f0036029c220802d000e120c05482ef0ca60b44127910524c6055412a82f500a2083a003c0270012029c2208619038618ac0a58007005a0e2c11080c50452013c00d80bb07b20ddc13b8256804f00b405383d70716088406280c3001208a4027801b01760ddc01880ff086a044c17782bf018e009a018c02d07ae0884114804f008a00c49f08351003a057c16487f311963ac2018c02d006201160048229009e05641774031832a00c41d28415082e119c01680090452013c02282ef032a006c02380170c3602ac16480a7088213d4112802d0c0a0f5c1c58221001208a4027822d01760f642bb830f1202141c06a8063045d01160538031082e006c0238377074a1054233802d08820e2c11080c501860024114804f045a02ec29c84c5008a1874159823d11f60afc1b2819102424db404680230d564bfc95b8b98808b131411080c5008a3ac41f488fa806300b4053844107ae0884027801b076200c40408e5f000a037470284c511620b84212819b12d900c60168030804f06440908849011a4acc0134031818a0f5c061843501fe006c1c58221001208a402780bb06ee0bbc04a82bf018e0b72016c0a708820f5c11080c50012013c00d822d05b2)))) (q (q (q (ReplayFast.packedGroup 6 0xba40a780390832000c3f982a9020e08ac2bc81bd025a165c2c78091087603ec9e186a70a4a260405287d500e2216201cc38b0762397c048823f006500460e482a9020e221c0de817b05da0ba40a7856b00720f441e983d5213e024411f8011123600ca008c1c905520ba41768107037a05ec2b58887029e00e41e883d507a6427c11f84bd0122054481b8339278600442cb846911323df201cc56b0552041c0de817b0af2058495286c50932440c00a803900961fdc84e85d709f507261158464837701c4055414f8b2616540a881bd020e0bb40bd8887206e053c1a186312142170c1d9800f070e4f8a0a8c107037a05420dbc353212905b60b681b680ff3bbc03f8ec6836f06ec0db81c8827304e4188817502b108460ac80fe841f04ec3ee420d88ce40dc0cf4203823e10ac265813911f6107430541fb84a2094c00e8df683ef418c7868e890fce41620f6ca6500da03ca0f2c521099e1a0443e41e3842e058a0dbc1b701890786416822e812300dc377403f84c6184201dc03f0121004e009803a8163004c1a0404d8026013200bc017016100b6009802c835b004c0d641d58026127209bc013026d074e009860683a3004c18a41c9802607220e7c01325c502be00b80ae8397004c14f41c7802e09f20e1c01312fd06d600986968363004c2db41af802e186a0d5c013105d068e00985a48343004c0d8419f802625e20cbc0131295064e00b8192832b004c0f2418b802625820c3c01312610616009891e8307004c2d641778026298a0b7c017102905b6009818282b7005c0ad416b802e07820b1c0130461057600983e282b3004c0e34157802626a20aac0131389053600988288297004c4ec4149802627320a3c013139d051600989d28263004c4ee412f80262662092c013135d048e00989c2823b004c4e541198026271a08bc0131341045600989ac821b004c505410380262782079c01313f503c6009899c81df004c4fa40e980262822072c01313d5038e00989fc81c3004c4ea40dd8026265206dc0131391036600989b081ab004c4d340d18026268a067c0131355033600989b28197004c4c940c7802626fa062c0131375030e0098a0e8183004c4cd40bb802627a2059c01313d902b600989e28157004c506409d802627ba04dc01313a1026600989a481231cb444b408f86aa1102045ceeb04c63fe2042c14504160492041ceb104160f2a03bc7e3073e2202032c2670e8501061338743008101162fa8fcb06ba3f1a021c01710b500ce2bc89330fba019c3d9802b0fda00cc23e403780860114115803705da2e7a01bc0450456010c0328a4b015a0a8458f82a9173a004c4f08037173217148c1807680cb010c115801300da2782022c22b00862e64554804500ca1bac3d4843f0d664762032c045087e0194042804300262e645c986b3173a022c04880828117010c55491d90f46445c3d387e5173a2e542f593f7011502160218aa900262e640328b930392011415486b3173a088c57c91d90f46445c8cf81fd267e01de21d8b9480cb010c55480131732278400183d517220224047882a808b004c02189e100da292a021c0130faa026402282a1055201943ea83030006004c4fa8941128a2afc5f486b3166a06dc403874d0ea21d2c3f287810fb601dc5f5847b179e0f5421d8bd917ba02742f58b39015602140b4804280ef10ec3ea8065157e004c4fa804505520c0c359800317d2201c3a8801701362f8405983d500ed02ce00989f5179e212c226409b8d7e0aa430584850876177c42d807706fe0602032c0b30faa0114001806507aa2f3c04d82ed17d5026e1548be9002627d40db88010e961f6c1508b350b8a11bc1d38be080cb004c3ea80b313ea011415483030d6610ec03b40458faa011405680a0808b019435a80450faa004c0598b2d221e27d40ee8233036e20043a491170e762afc05d8bd9233e026a05dc1b7000615ac1ea8bcf01122ce40c2853717d61afc199814b170e18d416240b38faa02860098099918627d2032c7d5002627d43ea80650faa230a035c5950005019621f8be8808b1f5400985f913ea2fa435a80a1015a180c2f287d5000606dc0228801076a0f543a68751179e25044a28bdd157e1e3c3f28089167201ac0328185030e026405982fb0c1e030421780d118fa1eb2059c0eb02d502b608f8924808b17e40db88010c061f540228bd881571f943988beb0b8a21f40ff8264808b1d2488b874d0fca1ad402240a18bf2180c220409b84462c1a03bc1b706161d443d5807717b642a45ec4077836e0c2c3a491170e9a1f94022c22306061f543068be910d22f72021c6650b8a3824122867d0c6e18e408b83188077219c18281b713f100de0dc8b98800f001c1f24027804e2f9c39c8b9b006e2fb40508949129a17bc04d40378e720b945cd4027802627da005c079073a139400583ea803f1d04884401b973a01dc5f4401587aa440a007ccd9000702b401d8579001e082c0218f25008a3c847938003003e1f143af80cd0001003e00a801b1c66003c19488b5006e3c942bc80aa803702cc00d80ad041615e400a8ecd1e4e14f427185530f8a1d7c86b8026816702cc7928015802a009a059c053073a009a056c03b00863c8a054c2a1108500ee01d8043802a000201dc00100a600ec2bc835f077a3b3201dc1ff1e49) (ReplayFast.packedGroup 6 0xdd43e5805b0d820dd40048065010200141ec866900d20ec420d8edc81031b041ba809f00ee063c40682a900e901de251821080b700dc32c4057809a00740358151001e176431482e1083201dc01b81ef00b6015c1ec80ff087e056203bc50f012d0136026801d00d61b042ee8398809b0abc026807580e201cc06480518faa0352026c2af04b601a4025c08d00da013200ec06b02a24204004838b0af2007401b804b00423ac47c0805104b601a40c8865d1efa09cc1d48f45213a0862028c6591d61007603580090716012c6e78f810c96007432b80711e8a0e4c900401d80d61b040a88eb10f96187400780090872014432c82ef003a064c19a925280a301ac0a89081009600847c0800904b601447be83a900c30ddc7c08009071615e43ac40518c0a00241c585790b9d012e03586291d6101062b28b98803b0d4441b801d06e1008649381ff0aa9005e02b8432801f05cc004c009001e014403580f4801f014403580610096002420c8017061a003c02082b5006e0084028806b13ca4f0c35384130a4a03e2020c01700420a84028806b008220d40304021802e003c18685fc801f10fc028822b00d6000c2c7800f002e18a400480770566075401b80210836010402583d31dba02d403a402180121fdc77f8021082e098c141407780a201ac00480f50012003c00b82a30be20144035806080eb1e5c030c41312e9014611580e3104d005e001800900a2003c0da818300c2005c1e94061921e0e82028c00900a2104c9654051842e01dc80e40418012012c85e800e801300241d0890f0082003c2ca87788083088c0018597001201041d0890f00a2026c112405180120104288822b075501060208413001e0024758856b02fa000c2cb805108320f8428a4041801204fc20d84131202214c1cf816702d208ac0908071018a1f54066400980c2003c035856b21020efc02083f1026a1f2c00482eb0c3a0abc15682a307861b0417481d100ea03fc09581c709b225d40564041801e01ac2b5806121020efc09a822300120abc15682a3101a0ba40ac40098102104c03086c100d6003c2b59081015617e414a803705520024115822307860efc05e809f008203fc09b81d50c523b7205ec06b12e902ae030822b24f10206004806b001e15ac03086c10456088c05582b3002202040f080bd044a373c7c0839d26f203bc03a87ca81df0e7436085d905b64b54253825f010d02f6007806b0ad6018484083c30d8225d40ec829509450206007806b0ad6018484083bf0102246a055c00f00d615ac0309081077e1b043028363006e1fb43d98611123618a420b839d0cd223bc3ee80ab02f21502056c0ad05e601841c9806b0af2373c7c08f4500f2122c87081a90f7e1f1418290b10dce1d241038b5d028602f40c1807104360aa421e8b6d02362f2a004c22b015a018411180ef0566004421e816d060a1d3439a87d500122c349878bf281df0184154818280c308ac0ad801102021bbc030815f03160bac0c8816d032a04245cc824d01dd04268808109020506565549101157d062e175847482bf0bac419406182b6003c03081010dde042c008812d00060efc20c815f06ba104c20182eb0c8607da0afc15b001e000c035806102021bbc0858011025a0efc1c7825b05d6057c038819482bf104c0db84b71d4633dc37d4101801e056c008812d00060efc035822b00c20a8401b841b0832038c209815f071e04040db84b709d23a8c9ff86fa82030e7c4ba807121320a14080818a82bf14944ba86a7050a3b720adc22b0bfa0182064c0730181018600185970446003c03583bf0456032400883c30276128c023829503b201840ad815f0102125c175809082bf057c4ba882682bf246c11440c9857600dc11493711235020600783bf00d618443d987ed078604b4008813b09461f74040815f082a03249ff88ee845308ac071c0ad0faa01c4071413782e204da112c85f122607ba0afc45302be0b6c24b422180e601c406742198a7a1f0448b937883970b7403881ca842f119c03b87e3072a4022109c01102f908362168a5483cb098c17d41c9872e17320ded0d9089e1c6a07cc281071e03e41ca9072815b02b40388b90831b29ec96b81898d02184a0b9c3d5000505462c78002829305cc58f4145a44e249204dc097006d01a617582e502a201a4044c071028901a617582e502a20bb416d85d90cae01a404d8f1308ce44040a48b1b2216022424788388137191c04d846d220205ce038814880d321ec03480d88137026c0348b2682a30bb42ec86bd045e2a5459a846708da19c43238b32829f057400383a3217904364a88118815716e4055409f831a027a055c5450311029e0758300807f0bb421f82e9002200fc216833b060e1d343a787e50f9e0294038814501d2079405540a580e2043201fc03f0faa01c4059403f85d20044292939f007e2f141f7809c807f4e7c2d1803f24ae06e43d3933d014d00fe0a4820d25dd00461748011087e000c04880d3001e05cc2338107045606f437785db082a104c1e183c70b2a02943ee803f11dd034e2488010814b1a9c41e852501a500461118107037a05ec81b888705d205440e4801105ea0a242dc84cd014a15ac68e80fb8b2e000a052c00f1cbe0ebc01cc59706b10046008800f03921fcc1548107037a05ec81b888705da)) (q (ReplayFast.packedGroup 6 0x22400686b723da48fa00dc21f01121f540a440118c7a003c8f8866321be433c2f485e71c3d003e39d86b723e218f492f8663068a437c2a6914b0b3e0252006c089018605241728011001e003400d82d505c600e42f7804081871f5404440bd82f6117c20883b08113022459a40b5833a1fa414d40b1815a0cbc48840ad8eb61c5c05685570b6502b64ab8f9a8147158429f4053a1b20b7c054403d8a42259a012c0a30ffa014c01e8025065e1d5c8588209202243647ca40aba676097c7dd40a98412012a04fcbeb03da10fc04f40a787620dcc022409f81e6009c5f790a90f5e1d4c35b91ed23122c2c10f8b9e8007000c0f1409b8006053a042c0030109009e00180268127000c0d640918006074a047c0030b15023600181c28103000c0d5407b8006207a03bc00306f101d6001898680d7000c2d74069800622a2024c0030091018600192b880b7000c2fd4057800614d2026c0030a61012e0018162808b000c0ae40438006055a020c003153d00e60018b1c806f000c07440338006039200dc00301c1005e00180c28023000c5ab400f80062352006c00311ad00260018a56800f000c5db4005800e000e03580170836100c00782e900120bac00183a307520034002915b08be072c4294005801a005c20d800f083209e420182e90012088c115800307460ea42cb801104b600140ac801504b218340c381df01f9005e001800f05d2088c2cb800907aa004400683a103ba40c442f80970c6a002400782eb000a003411581910d66088c008801b0096042c21d82fb00821f540588017157e05a42418852802300340028011258a243c2e5800d002210ec962800f0252001448782eb05d2218c2468097003b0b744294011801a004420183a1062e026a008c005001a110400793610216047c97c80090492004428591c107aa091c4228570802300dc002800d0882003c9b08011020a002404b87d9037e0e8c22f82eb0395004600684130742470404d400d801e0bac16b822304e6099c13a8009000a004411582bb01a604b4006825b071615e484e80030b2e0ea41d185950066137401c8043008a0c7408890e50a7601ec3df8241216a0724221801d0e06013471b8ee31e6a079c75e404d88e611b40dd404589ba4274004838b0af207fc7658f1708fa38c2021c009071615e40218db9122e3752021c009071615e4872853b0f8609043e48db11b8a15fc6df4039801e096c002801104560aec096827504e64274004800d00060ea41d180330072010c0228093036501160ff8f1a808700240068003075207fc7994039801e09cc0b34033806641cc84a8e2101263a9a019c009071615e432580331da6223c2458dc0806700241c58579122e090429d8faa801b08ac00782d70006165c2ca8223002200340198703001e096c030403385d6003a00ec0050d66002400183d502da00440c882dd0036088c00b9101123212b200bcb7117b22f8400b8b06801b0034002801d0012000c2cb84d70322165411180110576003c0088009090612e409e84591efa008432e8f80801b000c00280110576003c139800907aa00741c5848309720ec421d813d08ae00342ca8032803b09d400740178c7617b43934011801e099c00782a1000a11047f2890f000a003c15084410252004400480a910c60eca00ac07300e2088406a939f0181004601b859500120f5400782a1000a0e2c13a827300220a2c146850f10864b9c0194011801e0014150808e801f0044007801c8023088c00a8011002e0a3c148800f000a00249528441255e218c9a683b3101200e200bc015001e001486d8440802b003c00880050dde15b40ea8015002e141c11181f10a1a103200bc00f000a11040088391024e005a00ac00f002207ec98d82d505b2088c0ac880c801f00440028009002a1bbc146800f0526165419e8223044d003e1118003002a08ac008800901a60014377828d050a163c01c8091001e4a949e1863f03020b3446487e909450056115822301f6011400880050012010c026820b083a106420a823f1192101400a915b076207cc1a78c06809b01ac00180fb008a010c177822300224a94002858f00ae0134283841b012e0644261829880af12d4165832310bd010e11180fb008a004416d80430d4a217c0fd81390cce141c026c00f1091010e07d8223009a0b6c00892a5008a001400482030086015c3488667221e069c2cc80f701ce0054212803703ea427400892a50af20bec48081bf001e029c0b486a31df204447774057a1e6037c20c809a809b123c0044045801212441094011874201ac008401d800a1e22008c005003a00442fb401d800a1bbc00e822b0f71007600286ef006e08ac11180050dde002400e800307aa013400787f3008a184412e820e809b00143778289044600241ea8597027a163c07b81cf11090076111801d00060014377800907aa1fcc144822b023e163c2cb8499009a03da00ec009003a0e8c001401d8446007400180050dde0a24115811f00120f542c780390b2e0dc424c804d839e01da00ec22b000a1bbc28d816f09e64f0c007c0050d4e05249cf8088800b08ac00282e9087e01d40a8800505b21b040358037094e088c176860500120e2c2bc82b31d620dd40ea849303e205d427b84190fbe2104488400584460134007801d0a1e01ac0a886c100ae) (ReplayFast.packedGroup 6 0x2e480801105e60bec0ff90211f36002c03c80710399017e02d820b1221016e02d806100b6099c006805d03fe0124010c2630041017618682670006279403287ca80b7016c17d808904c6022c6f78d2105f607fc1e5829900ae3e74005800f0e5e4cea02dc00d08aa228438590b100a601545c140539bbe3fdc0298f8e80b3098c4ac4055871600149cb4051a096032c6fc404d800e481a01ec30514da024a01bc00f004d00be10f802e80130b8c16a82e50d86087c1888eb10c021b0c758837511da001420c8008805f00f4086804b05be003416a82e305ca00dc01784af009a289c0378af6809b012c08c82e5023a0b8c16a812500a20552024ce3903f2393201ec03b087e003402582e505c6001c5848b0716164bb4547403b85be012a01cc015054900de08e806d146100be092806d1425007e03d8061010601ec0308f610826018420d802f080600dc84e825b003e37a427581db0e1e1f2432e93751bcd007e030841b05f6104c030841b041600e40178403006e427412d82330a2602647cc801f07160d4c806401f89d6076c38886e70e1642c401d8917226e4a0c942865b003e497a01bc0611df201846d984e308364274030802f04b600dc7148e35082638dc32e84ab0d4100de24384e30cba0e7c0b484c9050e3b3a017c4f1009a018420d820b0072131c27f802f0596129402b402f8a02127c02a40258a4205da00ac417002a106c04a8025005e066c00a80590266107409d805f00ba003447382c9006d00be00a802f0876470493f803c805f106c3fe83b30305009620d810707661ff400ec48105c602fa00ccec91e063c1c45f8db4802b005420e841b082e009403084f5003a457c63982e500321c040b581eb009500760128061002a0074203841708360034017801105de498c02481cb00cd0126013809f02420b7435c914926122982017c30d004b005400e819b083610740068025043e0b9416a8313005e027c02489d706ea01cc14c4049882e107402d402f801a025c01780490771016e006809f1d62020c7b080490cba0ee403e4025803a101c20b841b00b600940029368804b01a40258085000a025c012405b803a107420d8455080e105c1c5805b00d2195c04280ad012e0cac488406985de0afc931806880e717140bb40698396222202dc015003a105c02d8069046e012c2ba804480d3056406b405b809602dc20b841b008a0eca00ec41b001a058420b841d003a018402d802708aa03ac17182ed011a004404f820914da1d343a787310f9e01cc13280c303fe0ddc22a8e2300d23eda039c02706ee0204039838b000a1ff2040c9650cba06ca039c06900e619747d981ff1da101ce7da81ff1da901a603c820507d614f41b481ff1e0d016e03386110f6623bc48d87ed0cba1684015401d883a105c006801d0092016c01782d90771016e02b861900920bb422a8161001a027c16c85110772242403e82350a320fac47480790cba3e7200ec015082e03ac04b802705c6023400880af0faa05c408980ed14c1005620d8033020e04ec02d8417083a0ddc00e86570a22005200ec4f5003a0024002808e80b710fc003403d82763ac201bc42b246500ce21f8056805f24241ad80ab241d00562eb80b0800f001c0178011273e001c017801502da004440080710ede00da017c0070a4a015c1868081071601c410f8f9b1d62005c77b8deb254a0ed430f87d9012e0e8c8034017808a23b2007c07100e6003a00ac2e3000e149402b8015007e05140404007800e012c00b8523005e00cc01e82e500e2065a01ec0170a4602940eb856100e2036a019c0c715224b34572402f800e023200bc071002d001e017821f000d00be3ea80a48023001c008807100da10fc5254011800e040c21f80c88013224424180a6800f001c0088033004e01bc0044011800e00440598b9d00de2962008c00702ca016c00381a100d212c40c49362800f04b4106802f002206e4034803d03724cfc3da843b000d00be0178b9c807b0634013402f80e20046059803d05d200cc05d810302da4b5c3d187a50f52428c3ed87cf005e0b5c1758131019a00cc35b814d013a0614008403d8166040c05d803300d2015c06880cf016600340818033007e0bb404e819f007a105480d40d18206034401f815325760202068c0330176033e0b687b4819301c406440cba26e3e8a062c55f2155030e0ff819881830ba400640bd8bae10643514099873e0d1a04ac04509aa0012044cef903ca4092020c04508720bf201cc2790a0e0032007c0d50072045400780cb0082014416a812e80a312bc021c2df0019010600780cb2292030201cc0d505ca1f54060401b85d60032007c00f00360b9c08a401b803603c4174800d00861f343f28039019e171428e40398fa61e043d5803902fe003c0e080f10086035435b92f109521204233846b0132054c21c80d1234a045c1b980bc807303544bd87a90f9e006e00780f101aa010c10f802f01b9003e02880c0801b003c00680d900360232006c00f001a02240618149043e048c2b082e5029611e40eb8523028d003e00d804b0112003435b83270036003c1728af4801f006c04481b9001a00e445380950d4e14841718a8b08f248fc5d987a30f4a1a0485187db001e010204ac43f0072006c0368a2480830b54577403985c600e40388a948073))) (q (q (ReplayFast.packedGroup 5 0x12c159909d00620874142800d01364b82016c0030016009c04f86ab04b60bbc0e8801100960acc0d180310ea20854142828b0dfe03fc16881b10282072c920802c806b002c12d8003057900ae96980950c210086000838b000a22d2001c00b04b60054025800b04b6427401580470cb210fc00380310006085402e828d03d2128c01081af0c7d00c62ba80448057012c194843b043a00c200cc00100323c22014c3b700510086000825b0052363422d810f001a261432b875705de42c48bb400d800200a46c6845b021e0e74998400b861a003417582e90016004400781b103da4524050400b801a0ba4008803d0e9a09d4139826700960a84157800708761c5484e821d004207740fe800b1b9d008600080270e6a1c54100852117be2dca005c0010d463cdc76980790002080479c8ee51c723b4c0d28f0e8003000400581ff04b60122005c00b003e082c01a845503b61c2c858800d007608240108b83003e000402a4021800200846ef400b8002017c006400180c20c34025820900160034139909d04ea00ac02781db0e1642c402d800100a20134151903100ca481a026c30d009608240268050800300ac19480050001002e12d801500a6007c105800a80a7014c033830d002200ac3148415000e030c41240538832019a005c00b00b2116c18688ab0096097c104806300a50126024800c80b73d147c090d91b9d014e00580591b1a043c22d88ab04be06f46d0402b80d2096c015838b05be012c104805b003e082c01a845503b61c2c8588b8300a501a6006802b03fe012600a804880570184015403181360002015c09104120e2c034825b05d209cc13a82eb213a013c0ed870b216200c4015821d00de10e4003402b841201c43f687b321b200aa038c209071601be8f0805080630244018821d08720c34008803d000e01ba018c091061a004401e874d0e6a01c421f82a3263a003c0ff81f9004e061c92a803107460bdc85e843917ad01c6008803d0e9e1f3c0038027013e00c41d190bd03fe1dbc0628bda80d30c34008801500d218a4003801300df009c3b784ba80d30034033c00b128d01960028d3c80c7021c6d040498016141c10587de80433e3c86c8ff68017002c20c800b00c60194006841b00ba007c010801f0091018e032800d0016005403191f880cb002c00f825b04ce017e16f804b0412016e48081ff204244dc7cd405183fe0142024c1ff0091002e005826d002901160228f74805b292c8808a608017002c186805b017218a413792a3000e004421d87d50059002e02f805b041609bc2d89299017216f4041800b06220c4c1fe828f052203fc05a80091191) (ReplayFast.packedGroup 3 0xb612d8038802b096c00a4001800201fa015c209101900a60008eea803b000477b4019800236ca009c0011df100360008ec6801700047784003861a00040058003002600740158001001a10e4005802d11a60874025400b8002003400580130006096c00a909d017a18a416c8161003a00c401084250032434422d8029021d00c60018013001a0bb400e8629013e00b40008f271e421974792402d801a00141d1804100950036009800c803b104c24880210039004e21f8003000200fc008804b002600c43a681dd00ea1642001c00b04b60054001400d9136002a001c003001e00d4001802d0cae176421c800b04b6)) (q (ReplayFast.packedGroup 2 0x28c53040018022000c00780130152006400690d900161c6c3af86d9130a00a400f8017000a0ed41c583a30001001e003802700ae009400e4011887e004400a80570006456c008801b005e0714016802b1d61006e03a801c802300cc021801b0182000c21f8011000e027c00e8077229201aa001c0610005) (ReplayFast.packedGroup 1 0x18011000e000401782e500060b8c00880090a26007c105802108aa003c01b81b103da00140368019001a008c014400581e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28125 : (runProg 6 (evenMask 217) (s28125,get4 s28125 0) p28125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h28 h40 h84 h86 h88 h94 h100 h106 h108 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R (R Z7658 u28 28) u118 118),(R u1 Z3 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4877,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5816,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3062 127),(R Z7006 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R (R Z7828 u40 40) u118 118),(R u65 Z238 65)⟩,⟨(R Z1364 u28 28),(R Z5051 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2373 u42 42),(R (R Z6174 u82 82) u85 85),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3241 63),(R Z7135 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4468,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6424 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R Z7250 u40 40) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),(R Z4712 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1918,Z5654,Z1918,Z1918⟩,⟨(R Z2881 u24 24),(R Z6667 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3686,(R Z7395 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3998,(R (R Z7685 u28 28) u118 118),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4918,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2180 106),(R Z5869 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3109 108),(R (R Z7034 u70 70) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4186,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1423,Z5113,Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7160,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4532,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2665 20),(R Z6489 u28 28),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3538,(R (R Z7274 u40 40) u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z753 79),Z4743,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1945 u40 40),Z5720,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2926 49),(R Z6888 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3756,(R (R Z7446 u40 40) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R (R Z7752 u40 40) u118 118),(R u1 Z44 1)⟩,⟨Z1254,Z4980,Z1254,Z1254⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6072 u70 70),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u63 Z3140 63),Z7055,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4366,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1464,(R Z5154 u100 100),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6242,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z618,(R (R Z4573 u100 100) u112 112),Z618,Z618⟩,⟨Z1783,Z5558,Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6564 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R Z7299 u85 85),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z787 79),Z4767,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2006,(R Z5749 u112 112),Z2006,Z2006⟩,⟨Z2972,(R (R Z6914 u70 70) u82 82),Z2972,Z2972⟩,⟨Z3813,(R Z7575 u28 28),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4098,(R Z7792 u118 118),(R Z139 u68 68)⟩,⟨Z1298,(R (R Z5017 u100 100) u112 112),Z1298,Z1298⟩,⟨Z2344,(R Z6124 u28 28),Z2344,Z2344⟩,⟨(R Z3200 u30 30),Z7098,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4428,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1538 94),Z5186,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2545 49),(R Z6286 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3373,(R (R Z7220 u40 40) u82 82),Z3373,Z3373⟩⟩,⟨⟨Z671,(R Z4634 u112 112),Z671,Z671⟩,⟨(R (R Z1839 u40 40) u44 44),Z5599,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R (R Z7341 u28 28) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z924 20),(R Z4849 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2080 u112 112),(R (R Z5779 u100 100) u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u106 Z3010 106),(R (R Z6973 u28 28) u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3854,Z7619,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3899,(R (R Z7665 u28 28) u118 118),(R u1 Z9 1)⟩,⟨Z1129,(R Z4898 u112 112),Z1129,Z1129⟩,⟨(R u106 Z2167 106),(R Z5828 u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3093 u28 28),(R (R Z7014 u70 70) u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z262,Z4146,(R (R Z7832 u40 40) u118 118),Z262⟩,⟨Z1371,Z5056,Z1371,Z1371⟩,⟨Z2382,(R (R Z6186 u28 28) u82 82),Z2382,Z2382⟩,⟨(R u127 Z3249 127),Z7141,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4498 u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5471 u100 100),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2633 113),(R Z6444 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z7256 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R Z4720 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z5669 u100 100),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6695 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3703,(R Z7415 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4007,Z7735,(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4955,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2203,Z5891,Z2203,Z2203⟩,⟨(R u108 Z3113 108),(R (R Z7038 u82 82) u85 85),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4318,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1430,(R Z5138 u100 100),Z1430,Z1430⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6219 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z7171,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4540 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R Z5538 u112 112),Z1712,Z1712⟩,⟨Z2678,Z6540,Z2678,Z2678⟩,⟨Z3553,(R Z7279 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z759 15),Z4748,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1961,Z5724,Z1961,Z1961⟩,⟨(R u49 Z2932 49),(R (R Z6894 u40 40) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3761,(R Z7462 u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,Z4062,(R Z7764 u118 118),Z88⟩,⟨Z1264,Z4993,Z1264,Z1264⟩,⟨Z2313,(R Z6088 u70 70),Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z7062,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4384 u100 100),Z406,Z406⟩,⟨(R u94 Z1479 94),Z5159,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2532 113),Z6254,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R (R Z7192 u82 82) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z633 15),(R Z4577 u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1788,Z5578,Z1788,Z1788⟩,⟨Z2755,Z6580,Z2755,Z2755⟩,⟨Z3614,Z7322,Z3614,Z3614⟩⟩,⟨⟨Z811,Z4811,Z811,Z811⟩,⟨Z2016,(R Z5753 u100 100),Z2016,Z2016⟩,⟨(R Z2986 u42 42),(R (R Z6920 u28 28) u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3823,(R Z7590 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4106 u112 112),(R Z7799 u40 40),(R u4 Z150 4)⟩,⟨Z1317,(R Z5025 u112 112),Z1317,Z1317⟩,⟨Z2350,Z6139,Z2350,Z2350⟩,⟨(R u94 Z3213 94),(R Z7105 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z455,Z4436,Z455,Z455⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5190,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7226 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z689,Z4675,Z689,Z689⟩,⟨Z1885,Z5606,Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z6627,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,Z7359,Z3649,Z3649⟩⟩,⟨⟨Z960,(R Z4855 u112 112),Z960,Z960⟩,⟨Z2095,(R (R Z5784 u100 100) u112 112),Z2095,Z2095⟩,⟨(R u63 Z3023 63),(R (R Z6978 u28 28) u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3862,(R Z7632 u118 118),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R (R (R Z7671 u28 28) u40 40) u118 118),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),Z4903,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),(R Z5853 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7019 u40 40) u70 70),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z271 u22 22),Z4160,(R Z7840 u118 118),(R Z271 u22 22)⟩,⟨Z1382,Z5100,Z1382,Z1382⟩,⟨(R u106 Z2392 106),(R Z6196 u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3253 127),Z7149,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z506,Z4508,Z506,Z506⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5484 u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2645,(R Z6460 u28 28),Z2645,Z2645⟩,⟨Z3495,(R (R Z7263 u82 82) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),Z4732,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,(R Z5708 u100 100),Z1931,Z1931⟩,⟨Z2902,(R Z6704 u118 118),Z2902,Z2902⟩,⟨Z3722,(R (R Z7425 u28 28) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4014,(R Z7741 u40 40),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4965,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2217 108),(R (R Z6034 u70 70) u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3117 108),(R Z7045 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4328,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1439,Z5143,Z1439,Z1439⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6226 u82 82) u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z7176 u28 28) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4548,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1736 u42 42),(R Z5542 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6547,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3566,(R Z7287 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z763 15),Z4754,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5731,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,(R (R Z7473 u40 40) u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4072,(R Z7776 u40 40),(R u1 Z100 1)⟩,⟨Z1282,Z5006,Z1282,Z1282⟩,⟨Z2329,(R (R Z6096 u70 70) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4404,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u85 85),Z5164,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2536 113),(R Z6268 u40 40),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R (R Z7198 u82 82) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),(R Z4581 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),(R Z5582 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2774,Z6592,Z2774,Z2774⟩,⟨Z3618,(R Z7330 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4821,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,(R Z5758 u100 100),Z2028,Z2028⟩,⟨Z2992,(R (R Z6930 u70 70) u118 118),Z2992,Z2992⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z4116,(R Z7813 u118 118),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1324,Z5033,Z1324,Z1324⟩,⟨Z2357,Z6155,Z2357,Z2357⟩,⟨(R Z3224 u118 118),(R (R Z7116 u28 28) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z471,Z4452,Z471,Z471⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R (R Z6323 u40 40) u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R (R (R Z7231 u28 28) u40 40) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u94 Z703 94),Z4686,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1896,(R (R Z5613 u100 100) u112 112),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z6640 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,(R Z7377 u40 40),Z3665,Z3665⟩⟩,⟨⟨(R Z965 u84 84),(R Z4859 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2107 u42 42),(R Z5792 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6992 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3868,(R Z7646 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R Z7677 u28 28),(R u65 Z23 65)⟩,⟨(R u88 Z1165 88),Z4912,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5860,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7024 u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4174 u112 112),(R Z7852 u118 118),(R u15 Z302 15)⟩,⟨Z1390,Z5109,Z1390,Z1390⟩,⟨Z2401,(R Z6203 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z7155 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4520,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2656 20),(R Z6480 u28 28),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3521,(R Z7269 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),Z4739,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,(R (R Z5713 u100 100) u112 112),Z1941,Z1941⟩,⟨(R Z2906 u118 118),(R Z6711 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3739,(R (R Z7430 u28 28) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4032,Z7747,(R u1 Z40 1)⟩,⟨Z1241,Z4974,Z1241,Z1241⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6040 u70 70),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3126 63),(R Z7050 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z349,(R Z4356 u112 112),Z349,Z349⟩,⟨(R Z1444 u84 84),Z5147,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2524 49),(R Z6231 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R (R Z7181 u40 40) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4554 u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1761 u100 100),(R Z5549 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2700,Z6558,Z2700,Z2700⟩,⟨Z3579,(R Z7291 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z767 15),Z4763,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,Z5741,Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R Z7568 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4084 u100 100),Z7783,(R u65 Z127 65)⟩,⟨Z1287,Z5010,Z1287,Z1287⟩,⟨Z2340,Z6106,Z2340,Z2340⟩,⟨Z3182,(R (R Z7075 u40 40) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),Z4418,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5179 u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2541,Z6278,Z2541,Z2541⟩,⟨Z3326,(R (R Z7215 u28 28) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),(R Z4588 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨(R Z2779 u22 22),Z6600,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3633,(R (R Z7336 u28 28) u40 40),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z879 20),Z4825,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2066,(R (R Z5764 u100 100) u112 112),Z2066,Z2066⟩,⟨(R u106 Z3003 106),(R Z6961 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3845,(R Z7614 u40 40),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4120,(R Z7819 u40 40),(R u1 Z200 1)⟩,⟨(R Z1338 u82 82),Z5044,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,(R Z6164 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z7130 u40 40),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4460,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5454 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6340 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u94 Z716 94),(R Z4696 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1905,(R Z5647 u112 112),Z1905,Z1905⟩,⟨Z2859,(R Z6651 u40 40),Z2859,Z2859⟩,⟨Z3672,(R Z7382 u40 40),Z3672,Z3672⟩⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z4866 u100 100),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u106 Z2115 106),(R Z5811 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R Z6998 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3878,(R Z7651 u28 28),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R Z7659 u28 28),(R u1 Z4 1)⟩,⟨Z1037,(R Z4890 u112 112),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5823,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z7009 u40 40) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4140,(R Z7829 u40 40),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1366 u28 28),(R Z5052 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u106 Z2379 106),(R (R Z6176 u82 82) u85 85),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3242 63),Z7136,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4470,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6435,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R Z7253 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R Z4714 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1919,Z5662,Z1919,Z1919⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6668 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,Z7396,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4000,(R Z7686 u28 28),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4920,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2182 106),(R Z5870 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3110,(R Z7035 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z317 15),Z4188,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1424,Z5114,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),Z7167,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4534,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2666 20),(R Z6492 u28 28),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3540,(R (R Z7275 u40 40) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),Z4745,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1951,(R Z5721 u112 112),Z1951,Z1951⟩,⟨(R u49 Z2927 49),(R (R Z6889 u28 28) u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,(R Z7450 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R Z7753 u40 40),(R u1 Z45 1)⟩,⟨Z1259,(R Z4981 u100 100),Z1259,Z1259⟩,⟨Z2295,(R (R Z6075 u40 40) u70 70),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z7056 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4370,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1465,(R Z5155 u100 100),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6243,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R Z7187 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4574 u100 100) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1785,(R Z5562 u112 112),Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6567,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R (R Z7300 u40 40) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z789 79),Z4799,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2007,Z5750,Z2007,Z2007⟩,⟨Z2976,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2976,Z2976⟩,⟨Z3814,(R (R Z7576 u28 28) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4100,Z7793,(R u4 Z146 4)⟩,⟨Z1308,(R Z5019 u100 100),Z1308,Z1308⟩,⟨Z2345,Z6131,Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R Z7100 u40 40),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4430 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5187 u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6288 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7223 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z676,(R Z4636 u112 112),Z676,Z676⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6620,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3642,(R Z7342 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z925 20),Z4850,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5780 u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3013,(R (R Z6974 u28 28) u70 70),Z3013,Z3013⟩,⟨Z3858,Z7627,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3902,(R Z7666 u28 28),(R u1 Z12 1)⟩,⟨Z1141,(R Z4899 u112 112),Z1141,Z1141⟩,⟨(R u106 Z2168 106),Z5831,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7015 u70 70),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z268 u22 22),Z4148,Z7837,(R Z268 u22 22)⟩,⟨Z1375,Z5088,Z1375,Z1375⟩,⟨Z2383,(R (R Z6188 u28 28) u82 82),Z2383,Z2383⟩,⟨(R u127 Z3250 127),Z7142,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4500 u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5472 u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R (R Z7258 u40 40) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),Z4722,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,(R Z5676 u112 112),Z1924,Z1924⟩,⟨Z2891,(R Z6696 u118 118),Z2891,Z2891⟩,⟨Z3704,(R (R Z7416 u40 40) u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4008,Z7737,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4958,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2204,(R Z5906 u28 28),Z2204,Z2204⟩,⟨(R u108 Z3114 108),(R (R Z7041 u28 28) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4320,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1432,Z5139,Z1432,Z1432⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6220 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R Z7172 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z562,Z4542,Z562,Z562⟩,⟨(R Z1733 u42 42),Z5539,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2684,(R Z6541 u40 40),Z2684,Z2684⟩,⟨Z3557,(R Z7280 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z760 15),Z4749,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1971 u118 118),Z5726,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2940 113),(R Z6898 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3762,(R Z7465 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4064,(R Z7766 u118 118),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1265,(R Z5002 u100 100),Z1265,Z1265⟩,⟨Z2318,(R Z6090 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7064,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4386,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1480 94),Z5160,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z7194 u82 82) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z4578 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨Z2761,Z6587,Z2761,Z2761⟩,⟨Z3615,(R Z7325 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4812,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2024,(R Z5755 u100 100),Z2024,Z2024⟩,⟨(R Z2989 u42 42),(R (R Z6925 u40 40) u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3826,Z7594,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z153 4) 20),(R Z4108 u112 112),(R (R Z7801 u40 40) u118 118),(R u20 (R u4 Z153 4) 20)⟩,⟨Z1318,Z5028,Z1318,Z1318⟩,⟨Z2351,(R Z6143 u40 40),Z2351,Z2351⟩,⟨(R u94 Z3216 94),(R Z7108 u28 28),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5191,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2550 49),(R Z6300 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R (R Z7228 u28 28) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z692 u30 30),Z4676,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1892,Z5607,Z1892,Z1892⟩,⟨(R u127 Z2840 127),(R Z6631 u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,Z7361,Z3651,Z3651⟩⟩,⟨⟨Z961,Z4856,Z961,Z961⟩,⟨Z2096,(R (R Z5785 u100 100) u112 112),Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R (R Z6979 u28 28) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3863,(R Z7643 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3930,(R (R Z7672 u28 28) u40 40),(R u65 Z20 65)⟩,⟨(R Z1154 u24 24),Z4906,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5856,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3099,(R (R (R Z7020 u40 40) u70 70) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z272 u22 22),Z4168,Z7841,(R Z272 u22 22)⟩,⟨Z1387,Z5104,Z1387,Z1387⟩,⟨(R u106 Z2393 106),(R Z6198 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R Z7150 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R Z4514 u100 100),Z512,Z512⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5495 u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2647,(R Z6464 u28 28),Z2647,Z2647⟩,⟨Z3496,(R Z7264 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z746 79),Z4733,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R Z5709 u100 100),Z1932,Z1932⟩,⟨(R u88 Z2903 88),Z6706,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3733,(R (R Z7426 u28 28) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4016,Z7744,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨(R u108 Z2223 108),(R (R Z6035 u70 70) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3119,(R (R Z7046 u40 40) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z343 79),(R Z4332 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1441 u84 84),(R Z5144 u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2510 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z7178 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4550,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1737 u42 42),(R Z5546 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6548,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3572,(R (R Z7288 u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z764 15),Z4757,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1976 u70 70) u118 118),Z5738,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R u113 Z2952 113),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3767,(R Z7483 u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4078,(R Z7779 u40 40),(R u1 Z103 1)⟩,⟨Z1283,Z5007,Z1283,Z1283⟩,⟨Z2330,(R Z6099 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z7069 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4408 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1527 94),Z5166,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2537 113),Z6270,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R (R Z7199 u82 82) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z648 79),(R Z4582 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),(R Z5583 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2776 u22 22),(R Z6595 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3619,Z7331,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4822 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R Z5759 u100 100),Z2029,Z2029⟩,⟨(R u106 Z2994 106),(R Z6931 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3831,Z7602,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4117,(R Z7815 u118 118),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u94 Z1326 94),Z5035,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2358,Z6158,Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7117 u28 28),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z476,(R Z4454 u112 112),Z476,Z476⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5427 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6335 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z7232 u28 28) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u94 Z707 94),Z4688,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1899,(R Z5615 u100 100),Z1899,Z1899⟩,⟨(R u127 Z2850 127),(R Z6644 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3666,(R Z7379 u40 40),Z3666,Z3666⟩⟩,⟨⟨(R Z966 u84 84),(R Z4862 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2108 u42 42),(R Z5803 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6993 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3873,(R Z7648 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3976,(R Z7682 u28 28),(R u65 Z24 65)⟩,⟨Z1174,Z4915,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5863 u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3106,(R (R Z7025 u70 70) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z308 15),(R Z4176 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z5110,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7156 u40 40) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4522,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2659,(R Z6482 u28 28),Z2659,Z2659⟩,⟨Z3524,(R (R Z7270 u82 82) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),Z4740,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R Z5714 u100 100),Z1942,Z1942⟩,⟨Z2912,(R Z6712 u118 118),Z2912,Z2912⟩,⟨Z3741,(R (R Z7431 u28 28) u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4034 u112 112),(R Z7748 u40 40),(R u1 Z41 1)⟩,⟨Z1242,(R Z4975 u112 112),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6056 u28 28) u70 70),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4358,Z353,Z353⟩,⟨(R Z1445 u84 84),(R Z5148 u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2525 113),(R Z6232 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z7182 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4556 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1765,Z5554,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6559,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z7292 u82 82) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z768 15),(R Z4764 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),Z5742,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R (R (R Z6910 u40 40) u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,(R Z7569 u28 28),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,Z7784,(R u65 Z128 65)⟩,⟨Z1288,Z5011,Z1288,Z1288⟩,⟨Z2341,Z6108,Z2341,Z2341⟩,⟨Z3188,(R Z7081 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z440 65),Z4420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5182,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2542 49),Z6280,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7217 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),Z4600,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u4 Z1822 4),(R Z5588 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R Z6604 u40 40),Z2806,Z2806⟩,⟨Z3635,(R Z7337 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z889 u22 22),(R Z4828 u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2072,(R Z5766 u100 100),Z2072,Z2072⟩,⟨(R u106 Z3005 106),(R (R Z6964 u40 40) u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3847,(R Z7615 u40 40),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4130,(R Z7820 u40 40),(R u1 Z201 1)⟩,⟨Z1341,Z5046,Z1341,Z1341⟩,⟨Z2368,Z6168,Z2368,Z2368⟩,⟨(R u63 Z3237 63),Z7131,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4462,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6404 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R (R Z7237 u28 28) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u70 70),Z4704,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1906,(R Z5648 u112 112),Z1906,Z1906⟩,⟨Z2860,Z6659,Z2860,Z2860⟩,⟨Z3680,Z7387,Z3680,Z3680⟩⟩,⟨⟨(R u20 Z974 20),(R Z4867 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u106 Z2116 106),(R Z5812 u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3879,(R (R Z7653 u28 28) u40 40),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7663 u28 28),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R Z4894 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5824 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3071,(R Z7012 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z249,Z4142,(R (R Z7830 u40 40) u118 118),Z249⟩,⟨Z1369,(R Z5053 u112 112),Z1369,Z1369⟩,⟨(R u106 Z2380 106),(R Z6182 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),(R Z7138 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z497,Z4472,Z497,Z497⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5464 u100 100),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2624 113),Z6438,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R Z7254 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),(R Z4716 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1920,(R Z5664 u100 100),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u40 40),Z6672,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3699,(R Z7397 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,(R (R Z7687 u28 28) u118 118),(R u65 Z29 65)⟩,⟨(R u88 Z1217 88),Z4952,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2187 106),(R Z5871 u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3111 108),(R (R Z7036 u70 70) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4314,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1426,Z5116,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7168 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2667 20),Z6536,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3542,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z755 79),Z4746,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1952,Z5722,Z1952,Z1952⟩,⟨(R u49 Z2929 49),(R Z6891 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3759,(R (R Z7454 u40 40) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,Z7756,(R u65 Z70 65)⟩,⟨Z1260,(R Z4987 u112 112),Z1260,Z1260⟩,⟨Z2300,(R Z6079 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z7058,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z399 88),Z4378,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1470 u30 30),(R Z5156 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),Z6244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R Z7189 u82 82) u85 85),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4575 u100 100) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1786,Z5564,Z1786,Z1786⟩,⟨(R u113 Z2743 113),Z6568,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R Z7304 u85 85),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z790 79),Z4801,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2009,Z5751,Z2009,Z2009⟩,⟨Z2978,(R (R Z6916 u70 70) u82 82),Z2978,Z2978⟩,⟨Z3816,(R Z7577 u28 28),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z147 4) 20),Z4102,(R Z7794 u118 118),(R u20 (R u4 Z147 4) 20)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5020 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2347,Z6132,Z2347,Z2347⟩,⟨(R Z3203 u30 30),Z7103,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4432 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5188 u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2547 49),Z6290,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,(R Z7224 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z678,Z4642,Z678,Z678⟩,⟨Z1873,(R Z5604 u112 112),Z1873,Z1873⟩,⟨(R u63 Z2826 63),(R Z6623 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z926 20),Z4853,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z5782 u100 100),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3018,(R (R (R Z6975 u28 28) u40 40) u70 70),Z3018,Z3018⟩,⟨Z3860,Z7629,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3903,(R (R Z7669 u28 28) u40 40),(R u1 Z15 1)⟩,⟨Z1142,(R Z4900 u112 112),Z1142,Z1142⟩,⟨(R u106 Z2169 106),(R Z5832 u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7016 u40 40) u70 70),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z269,(R Z4150 u100 100),(R Z7838 u118 118),Z269⟩,⟨Z1376,Z5091,Z1376,Z1376⟩,⟨Z2384,(R Z6194 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7144,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4502,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5477 u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2635 113),(R Z6455 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7261 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),Z4724,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,(R Z5683 u112 112),Z1929,Z1929⟩,⟨(R u88 Z2892 88),Z6700,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3706,(R Z7422 u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4010 u100 100),(R Z7739 u118 118),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4960,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2212 u44 44),Z5942,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3115,(R Z7043 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z335 79),Z4322,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1433,Z5140,Z1433,Z1433⟩,⟨(R Z2477 u44 44),(R Z6222 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z7173 u82 82) u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,Z4544,Z565,Z565⟩,⟨(R Z1734 u42 42),Z5540,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2694 u100 100),(R Z6543 u40 40),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3559,(R (R Z7281 u82 82) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z761 15),Z4750,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z5728 u112 112),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,(R Z7467 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4066,Z7767,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1273,Z5003,Z1273,Z1273⟩,⟨Z2319,(R Z6092 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z7065,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4390,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1483 94),(R Z5161 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2534 113),Z6260,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R (R (R Z7195 u40 40) u82 82) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),(R Z4579 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,Z5580,Z1791,Z1791⟩,⟨Z2764,Z6588,Z2764,Z2764⟩,⟨Z3616,Z7326,Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4815,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,(R Z5756 u100 100),Z2025,Z2025⟩,⟨(R Z2990 u42 42),(R Z6928 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3828,(R Z7595 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z4112,Z7804,(R u20 (R u4 Z158 4) 20)⟩,⟨(R u94 Z1320 94),Z5030,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2352,Z6147,Z2352,Z2352⟩,⟨(R u94 Z3219 94),(R (R Z7111 u28 28) u40 40),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z460,Z4448,Z460,Z460⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5192,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2551 49),(R (R Z6304 u28 28) u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R (R Z7229 u28 28) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z694 u30 30),(R Z4678 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1893,(R Z5608 u100 100),Z1893,Z1893⟩,⟨(R u127 Z2841 127),(R Z6632 u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3654,Z7374,Z3654,Z3654⟩⟩,⟨⟨Z963,Z4857,Z963,Z963⟩,⟨(R Z2104 u42 42),(R Z5787 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3864,(R Z7644 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u112 112),(R Z7675 u28 28),(R u65 Z21 65)⟩,⟨(R u88 Z1161 88),Z4910,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5857 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7021 u40 40) u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z273 u22 22),Z4169,(R Z7849 u118 118),(R Z273 u22 22)⟩,⟨Z1388,(R Z5105 u100 100),Z1388,Z1388⟩,⟨Z2394,(R Z6200 u82 82),Z2394,Z2394⟩,⟨(R u127 Z3255 127),(R Z7152 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4516 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u88 Z1649 88),(R Z5503 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2653,(R (R Z6468 u28 28) u40 40),Z2653,Z2653⟩,⟨Z3510,(R Z7266 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z747 79),Z4736,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R Z5711 u100 100),Z1933,Z1933⟩,⟨(R u88 Z2904 88),Z6707,(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3735,(R (R (R Z7427 u28 28) u40 40) u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4026,Z7745,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1236,(R Z4969 u100 100),Z1236,Z1236⟩,⟨(R u108 Z2224 108),(R (R Z6036 u70 70) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,(R Z7047 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1442 u84 84),Z5145,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2514 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z7179 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4551,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u106 Z1755 106),(R (R Z5547 u100 100) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6555,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3575,(R Z7289 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),(R Z4758 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z5739 u112 112),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3769,(R (R Z7486 u85 85) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R (R Z7780 u40 40) u118 118),(R u1 Z104 1)⟩,⟨Z1285,(R Z5008 u112 112),Z1285,Z1285⟩,⟨Z2331,(R Z6102 u82 82),Z2331,Z2331⟩,⟨Z3175,(R (R Z7070 u28 28) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4409,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5168 u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2538 113),Z6271,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),Z5584,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2777 u22 22),(R Z6596 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3620,(R Z7333 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4823,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2059,(R Z5760 u100 100),Z2059,Z2059⟩,⟨(R u106 Z2997 106),(R (R Z6938 u70 70) u85 85),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3832,Z7604,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z163 4),Z4118,Z7816,(R u4 Z163 4)⟩,⟨(R u94 Z1327 94),Z5042,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2362,Z6160,Z2362,Z2362⟩,⟨(R u63 Z3233 63),Z7128,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z480,(R Z4456 u112 112),Z480,Z480⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5430,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6336 u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3420,(R (R Z7234 u28 28) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z709 94),Z4692,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1900,(R Z5621 u112 112),Z1900,Z1900⟩,⟨(R u127 Z2852 127),(R (R Z6647 u40 40) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3668,(R Z7380 u40 40),Z3668,Z3668⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4864 u100 100) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2110 106),(R Z5807 u112 112),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),(R (R Z6994 u40 40) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3874,(R Z7649 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R (R Z7683 u28 28) u118 118),(R u65 Z25 65)⟩,⟨(R Z1181 u85 85),Z4916,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5865 u112 112),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3107 108),(R Z7031 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4182,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R Z5111 u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6206 u40 40) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7157 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4524,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5529,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,(R Z6484 u28 28),Z2661,Z2661⟩,⟨Z3525,(R Z7271 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z751 79),(R Z4741 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R Z5715 u100 100),Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3745,(R (R Z7433 u28 28) u85 85),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4036 u112 112),(R Z7750 u40 40),(R u1 Z42 1)⟩,⟨Z1247,Z4977,Z1247,Z1247⟩,⟨(R u108 Z2278 108),(R Z6063 u70 70),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3128 63),(R Z7052 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u4 Z354 4),Z4362,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1446 u84 84),(R Z5152 u100 100),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2526 113),(R Z6234 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7184 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4568 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1770,(R Z5555 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6560,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7294 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z785 79),Z4765,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),Z5746,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R (R Z6911 u70 70) u82 82),Z2965,Z2965⟩,⟨Z3794,(R (R Z7571 u28 28) u40 40),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R Z7785 u118 118),(R u65 Z129 65)⟩,⟨Z1296,(R Z5012 u100 100),Z1296,Z1296⟩,⟨Z2342,(R Z6112 u85 85),Z2342,Z2342⟩,⟨Z3194,(R Z7095 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1536 94),(R Z5183 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),Z6282,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7218 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z4608 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u4 Z1828 4),Z5589,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u63 Z2811 63),Z6607,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R Z7339 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z917,Z4838,Z917,Z917⟩,⟨(R (R Z2077 u100 100) u112 112),(R (R Z5775 u100 100) u112 112),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u106 Z3007 106),(R Z6970 u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3848,(R (R Z7616 u40 40) u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R Z7822 u40 40),(R u1 Z206 1)⟩,⟨Z1357,(R Z5047 u112 112),Z1357,Z1357⟩,⟨(R Z2369 u42 42),(R Z6170 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3238 63),Z7133,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4464,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5460 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6412,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z7248 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),Z4708,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1907,Z5650,Z1907,Z1907⟩,⟨Z2870,Z6663,Z2870,Z2870⟩,⟨Z3683,Z7392,Z3683,Z3683⟩⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R Z4872 u112 112),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z2125,(R Z5813 u112 112),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z7000 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3880,(R Z7656 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R Z7664 u28 28),(R u1 Z6 1)⟩,⟨(R Z1048 u22 22),Z4897,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5827,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3092 u44 44),(R Z7013 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z256,Z4144,(R Z7831 u40 40),Z256⟩,⟨Z1370,Z5055,Z1370,Z1370⟩,⟨(R u106 Z2381 106),(R Z6184 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),Z7139,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4496,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z5469 u100 100) u112 112),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2632 113),Z6440,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R Z7255 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),(R Z4718 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1922,(R (R Z5668 u100 100) u112 112),Z1922,Z1922⟩,⟨(R (R Z2884 u24 24) u40 40),Z6692,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3701,(R (R Z7411 u28 28) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4006,(R Z7734 u40 40),(R u65 Z30 65)⟩,⟨(R u88 Z1218 88),Z4954,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨Z3112,(R Z7037 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z320 15),Z4315,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1427,Z5127,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7170 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),(R Z4538 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z6539,Z2668,Z2668⟩,⟨Z3543,(R (R Z7277 u40 40) u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z757 79),(R Z4747 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1955,Z5723,Z1955,Z1955⟩,⟨(R u49 Z2930 49),(R Z6893 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3760,(R Z7458 u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z4052,Z7763,(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1262,Z4991,Z1262,Z1262⟩,⟨Z2312,(R Z6087 u70 70),Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z7061 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z4380,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R Z1471 u30 30),Z5157,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R Z6246 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3316 u112 112),(R (R (R Z7190 u28 28) u82 82) u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4576 u100 100) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1787,(R Z5577 u112 112),Z1787,Z1787⟩,⟨(R (R Z2750 u85 85) u118 118),Z6579,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3613,(R Z7306 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R Z810 u112 112),(R Z4809 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2010,Z5752,Z2010,Z2010⟩,⟨Z2980,(R Z6919 u70 70),Z2980,Z2980⟩,⟨Z3817,Z7588,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z149 4) 20),Z4104,Z7795,(R u20 (R u4 Z149 4) 20)⟩,⟨(R u94 Z1315 94),Z5024,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2348,Z6136,Z2348,Z2348⟩,⟨(R u94 Z3210 94),Z7104,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4434,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1542 94),(R Z5189 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2548 49),Z6291,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R (R Z7225 u82 82) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z682,Z4644,Z682,Z682⟩,⟨Z1874,Z5605,Z1874,Z1874⟩,⟨(R u127 Z2834 127),(R Z6624 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,(R Z7355 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z937,Z4854,Z937,Z937⟩,⟨Z2083,(R (R Z5783 u100 100) u112 112),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R (R Z6976 u28 28) u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3861,Z7631,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3919,(R (R Z7670 u28 28) u40 40),(R u1 Z18 1)⟩,⟨Z1145,Z4901,Z1145,Z1145⟩,⟨(R u106 Z2170 106),(R Z5833 u112 112),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7018 u40 40) u70 70),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4152 u100 100),Z7839,(R Z270 u22 22)⟩,⟨Z1381,(R Z5092 u100 100),Z1381,Z1381⟩,⟨(R u106 Z2391 106),(R Z6195 u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3252 127),Z7148,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4506,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 Z1645 94),Z5482,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2636 113),(R Z6456 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7262 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),Z4730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,(R Z5702 u112 112),Z1930,Z1930⟩,⟨(R u88 Z2895 88),(R Z6702 u118 118),(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3719,(R (R Z7424 u28 28) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4012 u100 100),Z7740,Z35⟩,⟨(R u88 Z1228 88),(R Z4962 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2214 u44 44),(R Z6031 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3116 108),(R Z7044 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4326,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1436,Z5142,Z1436,Z1436⟩,⟨(R Z2478 u40 40),(R Z6224 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),(R Z7175 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u4 Z576 4),Z4546,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1735,Z5541,Z1735,Z1735⟩,⟨(R Z2695 u84 84),(R Z6544 u40 40),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3561,(R Z7282 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z762 15),Z4753,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1974 u70 70) u118 118),Z5730,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u113 Z2946 113),(R (R Z6901 u70 70) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3764,(R (R Z7471 u40 40) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4070,(R Z7768 u118 118),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1274,Z5004,Z1274,Z1274⟩,⟨Z2326,(R (R Z6095 u70 70) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7066 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4398,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z5163,Z1492,Z1492⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z7196 u82 82) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R Z4580 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),(R Z5581 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2767,Z6590,Z2767,Z2767⟩,⟨Z3617,Z7328,Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4816 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R (R Z5757 u100 100) u112 112),Z2027,Z2027⟩,⟨(R Z2991 u42 42),(R Z6929 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3829,Z7596,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4114,Z7812,(R u4 Z159 4)⟩,⟨(R u94 Z1321 94),(R Z5032 u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2356,Z6148,Z2356,Z2356⟩,⟨(R u94 Z3222 94),(R Z7115 u28 28),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z470,Z4450,Z470,Z470⟩,⟨(R u94 Z1549 94),Z5419,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2569 113),(R Z6311 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R (R Z7230 u28 28) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z695 u30 30),(R Z4680 u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1894,(R Z5611 u100 100),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6639 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7376,Z3661,Z3661⟩⟩,⟨⟨(R Z964 u84 84),Z4858,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2105 u42 42),(R Z5788 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3036 63),(R (R Z6981 u28 28) u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3866,(R (R Z7645 u28 28) u40 40),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R (R Z7676 u28 28) u118 118),(R u65 Z22 65)⟩,⟨(R u88 Z1162 88),(R Z4911 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5859 u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3101,(R Z7023 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z300,Z4172,Z7850,Z300⟩,⟨Z1389,Z5106,Z1389,Z1389⟩,⟨(R Z2398 u112 112),(R Z6202 u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3256 127),(R Z7154 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4518,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,(R Z5504 u112 112),Z1659,Z1659⟩,⟨(R u20 Z2654 20),(R Z6472 u28 28),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3517,(R Z7268 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),Z4737,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R Z5712 u100 100),Z1934,Z1934⟩,⟨(R u88 Z2905 88),Z6708,(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3737,(R (R Z7428 u28 28) u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4028,(R Z7746 u118 118),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1239,Z4970,Z1239,Z1239⟩,⟨Z2241,(R Z6038 u70 70),Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R Z7049 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4354 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1443,Z5146,Z1443,Z1443⟩,⟨(R u49 Z2518 49),(R Z6230 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7180 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z603,Z4552,Z603,Z603⟩,⟨(R u106 Z1756 106),(R Z5548 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6556,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3578,(R (R Z7290 u82 82) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z766 15),Z4759,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,Z5740,Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3771,(R Z7487 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u100 100),(R Z7781 u40 40),(R u65 Z126 65)⟩,⟨Z1286,Z5009,Z1286,Z1286⟩,⟨Z2339,(R Z6104 u82 82),Z2339,Z2339⟩,⟨Z3177,(R Z7074 u85 85),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),Z4411,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5178,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7201 u82 82) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R Z4586 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z5585,Z1817,Z1817⟩,⟨(R Z2778 u22 22),Z6599,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3632,(R Z7335 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z878 20),Z4824,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2060,(R Z5762 u100 100),Z2060,Z2060⟩,⟨Z3002,(R (R Z6959 u28 28) u70 70),Z3002,Z3002⟩,⟨Z3842,Z7608,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z194,Z4119,(R Z7817 u118 118),Z194⟩,⟨(R u94 Z1333 94),(R Z5043 u112 112),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2363,(R Z6163 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z7129,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4458,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5444 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6338 u85 85),Z2594,Z2594⟩,⟨Z3434,(R (R Z7235 u28 28) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u94 Z713 94),(R Z4694 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1901,Z5640,Z1901,Z1901⟩,⟨Z2855,(R Z6649 u40 40),Z2855,Z2855⟩,⟨Z3670,(R (R Z7381 u40 40) u118 118),Z3670,Z3670⟩⟩,⟨⟨Z969,(R Z4865 u100 100),Z969,Z969⟩,⟨(R u106 Z2112 106),Z5810,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3050 127),(R Z6997 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3875,(R (R Z7650 u28 28) u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R Z7684 u28 28),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4917 u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),Z5867,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3108,(R (R Z7032 u70 70) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z314 15),Z4184,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1421,Z5112,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6208 u40 40) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7159,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4530,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R (R Z6488 u28 28) u118 118),Z2664,Z2664⟩,⟨Z3536,(R (R Z7272 u40 40) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z752 79),Z4742,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,(R Z5716 u100 100),Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z6885 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3746,(R Z7444 u85 85),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R Z7751 u40 40),(R u1 Z43 1)⟩,⟨Z1251,Z4978,Z1251,Z1251⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6064 u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3136 63),(R Z7053 u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u4 Z364 4),Z4364,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1447,(R (R Z5153 u100 100) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z6236 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7185 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4572 u100 100),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1771,Z5557,Z1771,Z1771⟩,⟨(R u49 Z2713 49),(R Z6563 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3593,(R (R Z7295 u28 28) u85 85),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z786 79),Z4766,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2004,(R Z5747 u112 112),Z2004,Z2004⟩,⟨Z2966,(R (R Z6913 u70 70) u82 82),Z2966,Z2966⟩,⟨Z3810,(R Z7574 u28 28),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,Z7791,(R u65 Z130 65)⟩,⟨Z1297,(R Z5015 u100 100),Z1297,Z1297⟩,⟨Z2343,Z6120,Z2343,Z2343⟩,⟨Z3198,Z7097,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5184,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2544 49),Z6284,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R Z7219 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z669,Z4616,Z669,Z669⟩,⟨(R u4 Z1834 4),(R Z5598 u100 100),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u63 Z2814 63),Z6615,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z7340 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z922 20),(R Z4839 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5777 u100 100),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u106 Z3008 106),(R (R Z6972 u28 28) u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3849,(R Z7617 u40 40),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R Z7827 u40 40),(R u1 Z213 1)⟩,⟨(R Z1363 u28 28),Z5050,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2370 u42 42),(R Z6172 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3239 63),Z7134,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4466,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5461,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6416,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z7249 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R Z4710 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z5653 u100 100),Z1911,Z1911⟩,⟨(R Z2880 u40 40),Z6664,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3684,Z7394,Z3684,Z3684⟩⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z4875,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z2135,Z5814,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R Z7002 u40 40) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3881,(R Z7657 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28125 ok28125)
