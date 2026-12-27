import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s29383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 1319057) (lf 9150449837458353291292) (lf 1319057) (lf 1319057)) (node (lf 1044949476249747652) (lf 954876376337989708) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621449416) (lf 108862791794726) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 1080969471201902632) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438002440724053245970) (lf 14966997074) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1085498367919587536) (lf 134153572876356) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422724115) (lf 105557411659811) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 9150666019036560490540) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 1098959680723648520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 945863679793578052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 7822347307946563190800) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601568) (lf 1117010363385823284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 8560117989505461846028) (lf 1990887) (lf 1990887)) (lf 2023615))) (node (node (node (lf 873778601320824964) (lf 3359035) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88859811084653856798556166) (lf 9150539909450900865052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 122608700391487) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 101166478721066) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136398098436) (lf 3309929) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 63225878437907) (lf 1080980466318344232) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972369477) (lf 1004418177570586674) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 15570960488) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645553156114) (lf 702640710196887568) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 67624059232299) (lf 7822320302841473335342) (lf 67624059232299) (lf 67624059232299)) (node (lf 12765696388745191374874) (lf 14764703752) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056435) (lf 1062963874825601098) (lf 2056435) (lf 2056435))) (node (node (lf 103914386186381) (lf 1080949679992406044) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 990906276626792460) (lf 15906676933) (lf 15906676933)) (lf 17248952513))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 1333122668064743432) (lf 95661001654312) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 61028197556295) (lf 1004413777510744084) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152620) (lf 11946098738) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140973575) (lf 3252619) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 954857684640104492) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 1062972120894373958) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 134155988795496) (lf 16443547861) (lf 16443547861))) (node (node (lf 1499287) (lf 7084324422609508073488) (lf 1499287) (lf 1499287)) (node (lf 35738222026805) (lf 900819985864507444) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 1062958370958917640) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248985309) (lf 9003074085033454960744) (lf 17248985309) (lf 17248985309))) (node (node (lf 8117414157133615890572) (lf 7084333436405832597532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435608825863) (lf 927847081589702720) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015)) (lf 3244301))) (node (node (node (lf 9740205152082650513412) (lf 3408207) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 837769590141796392) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 1004410480452206634) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 108864268189756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 774704900767768604) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9150449846254446313516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 129757338239064) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 882808886963765308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 1080943082922737680) (lf 3959660571) (lf 3959660571)) (node (lf 12953559213) (lf 1116998268757737524) (lf 12953559213) (lf 12953559213)) (node (lf 1585337443753328672) (lf 107761535320076) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 1056879)) (node (node (lf 1826971) (lf 1116978477548339228) (lf 1826971) (lf 1826971)) (node (lf 48933166964805) (lf 9150548936441364922432) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 8560172037099036901396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490077)))) (node (node (node (node (lf 548869) (lf 3359023) (lf 548869) (lf 548869)) (node (lf 352291) (lf 8043681221830785957916) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1117009263874179148) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 11140792358) (lf 7315742795) (lf 7315742795))) (node (node (lf 42332338626571) (lf 3473761) (lf 42332338626571) (lf 42332338626571)) (node (lf 11142328850567594819598) (lf 963880277192015912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211795902611) (lf 14967079004) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 127556637229126) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 136352529055796) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 1116988373152989230) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901719) (lf 882798990016725000) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315284712) (lf 9002956971651933814852) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477261) (lf 774704900767809564) (lf 33537319477261) (lf 33537319477261)) (node (lf 869299194305118368) (lf 7379562420672666271798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069)) (lf 2105473))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 94561490010152) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 122609103093768) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 11409227818) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720901) (lf 3309933) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 1080983764853276712) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 122608163684412) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 120960372670546) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312403) (lf 7822122127965194256400) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 981880382318805038) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 882806686598234120) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 120960238452824) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 6715389547731715719196) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 7822284280641524072506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876165) (lf 1098955282677694476) (lf 1876165) (lf 1876165)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 954858784151683112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1504262753983479822) (lf 1004423673115541524) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7584211023) (lf 134152364916786) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239495) (lf 3506553) (lf 3154239495) (lf 3154239495)) (node (lf 11363464596172608782356) (lf 1116987273641361452) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510330785989) (lf 122609103208522) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 1062947375842787378) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 9150359758868735950864) (lf 12282159239) (lf 12282159239)) (node (lf 33539064438813) (lf 900822184887795764) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853205) (lf 127550328864776) (lf 14832853205) (lf 14832853205)) (lf 16443613405)) (node (node (lf 221207) (lf 7895990175650529263644) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 1080969471202000960) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 115458653700116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375377))) (node (node (node (lf 1006739467) (lf 3539279) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 1080963973643681832) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595473) (lf 1004423674591936554) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657395039200723052) (lf 120958896275516) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 954848888546943004) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 8855337969871575646252) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1099008066416705644) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1098981670956761148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 7084387473004291375120) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 981894675969933364) (lf 532543) (lf 532543)) (node (lf 876645) (lf 115458116829196) (lf 876645) (lf 876645)) (lf 14093889000144529899582)) (node (node (lf 1564815) (lf 7084387479601361141788) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 954873077803089992) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205353373736) (lf 8117513229723985657876) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473695)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15302230148) (lf 963856087936237596) (lf 15302230148) (lf 15302230148)) (node (lf 99740291233316286277107722) (lf 1117024657037197388) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040960235) (lf 134151559610406) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 116553870311464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 15838576703) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 13556711498) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 954868679756480547) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 9150404811357684154414) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 12348489736) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186360) (lf 1098986069003272260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569869) (lf 837755296490520604) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 8855301946572114755638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 8560172032700990390284) (lf 7852630117) (lf 7852630117)) (lf 1056881))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504774) (lf 900814488306286632) (lf 126455515504774) (lf 126455515504774)) (node (lf 59929625468997) (lf 14966423564) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148748914294828) (lf 7305793452179133595690) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 6346382602072256233604) (lf 3441009) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133053390676114) (lf 7379481350381815316524) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327135158293) (lf 122608700555332) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724904574675183108148) (lf 14764703832) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14295474325) (lf 79168327188496) (lf 14295474325) (lf 14295474325)) (node (lf 138001260109979) (lf 7896161322331974303790) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 1044938474622779400) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 990907372917162066) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 774704902915325980) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 8043735281518988918842) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 105557411659816) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858300559) (lf 1004410480183771174) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 111063023042616) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 3309947) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 122609641062482) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 8707709980683172020280) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 7895990169053459496976) (lf 12416458901) (lf 12416458901)) (node (lf 33538661785629) (lf 1116994970222805044) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510666338460) (lf 91268860657676) (lf 121510666338460) (lf 121510666338460)) (lf 1153058959936815324)) (node (node (lf 1319067) (lf 837755296490618908) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 8855365002464456196160) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500755017) (lf 129752305074196) (lf 66527500755017) (lf 66527500755017)) (lf 3178773))) (node (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 1351139265865949196) (lf 1080966172666970152) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1080978823360086160) (lf 12819300408) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192107217) (lf 108864805060676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87970662170764) (lf 105557411561507) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 1080958476085723180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617969311018801217558) (lf 882782497342062600) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445950943288) (lf 8707755023276515573828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698127515) (lf 7822284257551779889168) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 117653516156980) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183)) (lf 2105567)) (node (node (lf 4362346525) (lf 8855274910680699322396) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 1117002666804346952) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1062930883168370708) (lf 136905372803301) (lf 136905372803301)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 7822347314543632957468) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 9150566961834990714964) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 8707755006783841157158) (lf 16040943819) (lf 16040943819))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 136347495530536) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 16376389748) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 134153975529546) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 116553870311459) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7822284274044454305838) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 13556596744) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 1044943972181147718) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663780156267462668) (lf 927827290380107804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 954863182198439990) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 909804096448970764) (lf 16443580645) (lf 16443580645)) (lf 2105585))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 963864884028997672) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249052438445024641036) (lf 14966489108) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177957) (lf 101167015591986) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907278172292) (lf 3539313) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864371) (lf 864785690750517292) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 1004413780866187334) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 127558113624156) (lf 16443662549) (lf 16443662549))) (node (node (lf 5838921751) (lf 1080943082922639376) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 8855401021365870575662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 107758045659144) (lf 1810525) (lf 1810525)) (node (lf 16846266589) (lf 9003056058540317540434) (lf 16846266589) (lf 16846266589))) (node (node (lf 8117288054694580748428) (lf 8043555121041219354652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 93468420816916) (lf 16577798375) (lf 16577798375)) (lf 3227913))) (node (node (node (lf 40133315338245) (lf 3293515) (lf 40133315338245) (lf 40133315338245)) (node (lf 1053944579064430763) (lf 117653515960360) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 131405532684431) (lf 1099000915765919782) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 127555697705016) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 864785691555921964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 1004423677276291154) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 936857586492817464) (lf 16577880247) (lf 16577880247))) (node (node (lf 12349259924) (lf 864770297587728400) (lf 12349259924) (lf 12349259924)) (node (lf 103916399599773) (lf 954868679756480564) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657805401) (lf 93467883945996) (lf 8657805401) (lf 8657805401)) (lf 1126034063100707004)) (node (node (lf 1826977) (lf 954848888547082268) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 8855392024062220468288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 9002857866071852417044) (lf 66528037642313) (lf 66528037642313)) (lf 3326231))) (node (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 927847081589604392) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 13154902084) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 13154058308) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114359947894926) (lf 94561490010147) (lf 114359947894926) (lf 114359947894926)) (node (lf 35737953558581) (lf 8855392013067104190508) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1062926485121237000) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955257345633878072) (lf 8707773037675025088580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111115) (lf 900799095412162576) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 1117005965339246644) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8707664920497642422284) (lf 1925349) (lf 1925349)) (lf 2056415)) (node (node (lf 532513) (lf 7822284264148849655836) (lf 532513) (lf 532513)) (node (lf 128106595147973) (lf 9150539933640156676168) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465828) (lf 97867675353126) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162411))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 90117) (lf 90117)) (node (lf 1581217) (lf 900805692481929244) (lf 1581217) (lf 1581217)) (node (lf 127556839325892) (lf 963886874261880908) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 111061815083046) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1116998268757737512) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1564760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837136) (lf 13960265798) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570207763) (lf 105557613084724) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 864786790262145070) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401685) (lf 11140382728) (lf 5973401685) (lf 5973401685)) (node (lf 141303956283577) (lf 8117513256112264724548) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537051025429) (lf 8043735258429244735504) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705568800) (lf 1117012562409111604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891)) (lf 1958111))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 9150566931048665137180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 122605478772744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 103365502009386) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 3178861) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 1117009263874179112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 1004423675128807474) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 15839395948) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 7084252365015470014480) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550665754) (lf 927837185985052718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191309338) (lf 15570108424) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056427) (lf 1062960569982320714) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 1116978477548240924) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 1062963870664851468) (lf 1941733) (lf 1941733)) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 864786790262095912) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 122609506353172) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 120958225186866) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3375481) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 963864884029063212) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 1099000917913403462) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498644) (lf 134156257230956) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1761431) (lf 7379472327789397770256) (lf 1761431) (lf 1761431)) (node (lf 35738222026797) (lf 954863182198259764) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 1062960569982205960) (lf 6241820749) (lf 6241820749)) (lf 17248985277)) (node (node (lf 270363) (lf 783712102170083356) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 954868679756578880) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 108861583835156) (lf 16577781959) (lf 16577781959)) (lf 3260685))) (node (node (node (lf 9740205152083120300038) (lf 3440975) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 864791188308672552) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 1004413778987139114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 111063291478076) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 774704902311346204) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 900814488574951468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 134155384815704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 8560172059089269456956) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 1116971880478572560) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 109956263641140) (lf 12953559197) (lf 12953559197)) (node (lf 193522637176864) (lf 108861046964236) (lf 193522637176864) (lf 193522637176864)) (lf 1007735)) (node (node (lf 1237135) (lf 7084369465202851627036) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 8855419045659984740416) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 8707745989688981749780) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522845)))) (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 417827) (lf 9150485866255372320796) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 981902372551442508) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 120957419880486) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932939) (lf 3490145) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971431) (lf 1080973869248479272) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 15570108479) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 129755660517446) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 864791188510081078) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 819750794793762862) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882121) (lf 891806189405683720) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360888) (lf 990899676335767620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 783712100156768284) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151800) (lf 864791189114060854) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 936856484028383244) (lf 7315726437) (lf 7315726437)) (lf 8658034801))) (node (node (node (lf 1409392645) (lf 3277117) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 819749693805658152) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625469003) (lf 122610311200776) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 127554758180906) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (node (lf 102266796662930) (lf 1117012562409111592) (lf 102266796662930) (lf 102266796662930)) (node (lf 51132995624981) (lf 1004411581708681284) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 127557442535506) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295408787) (lf 8855139796094808195088) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393267) (lf 1080959575597350958) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 1044936275599491080) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 127557308317784) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 6862963500321660567580) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 8043645209526441345082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8707854071681992327180) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 1116988373152940072) (lf 102816082665643) (lf 102816082665643)) (node (lf 1504262753983447054) (lf 1062972117538930708) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7584210991) (lf 103366441533496) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 7084369473998944649260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 1004423676739420234) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 7231970454783723536440) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642887) (lf 783705505100316688) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977645) (lf 102259682132020) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 129749620555784) (lf 121510733455517) (lf 121510733455517)) (lf 16443613373)) (node (node (lf 221199) (lf 8855220867485170778140) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 1116998268757835840) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 9932832788) (lf 1908841) (lf 1908841)) (lf 3457297))) (node (node (node (lf 2885787659) (lf 3162451) (lf 2885787659) (lf 2885787659)) (node (lf 1351112876580225036) (lf 1116992771199516712) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 132505178546321) (lf 1062972119015325738) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657395039200723048) (lf 127555966140476) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971768328) (lf 954848888547205148) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669463) (lf 9150485875051465343020) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 747674506507681800) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 8707854098070271393852) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361555) (lf 7822257235954015617040) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 1117002666804314164) (lf 516155) (lf 516155)) (node (lf 942181) (lf 9395961868) (lf 942181) (lf 942181)) (lf 2105595)) (node (node (lf 1826959) (lf 7379535384781250838556) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 963880277192048712) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 8560235087493820203028) (lf 136905372803303) (lf 136905372803303)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1106053) (lf 1106053)) (node (lf 1867908) (lf 981870486714155036) (lf 1867908) (lf 1867908)) (node (lf 99740291233317385788735498) (lf 9150548944137946316878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 8707664934791293583398) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 3195235) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 117653516156968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 15839256684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 120959835799626) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 954868679756505152) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 7822257252446690033710) (lf 16711622839) (lf 16711622839)) (node (lf 12691900403601495457864) (lf 12616957960) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058410180968632) (lf 8707854102468317904964) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127537679366701088780) (lf 864776894657396764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 9150449851752004452406) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (lf 8657969217))) (node (node (node (lf 1155205) (lf 3440961) (lf 1155205) (lf 1155205)) (node (lf 126456052375686) (lf 94563100622888) (lf 126456052375686) (lf 126456052375686)) (node (lf 51132458639373) (lf 1004393986301149204) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177963) (lf 7453367404769078444074) (lf 16175177963) (lf 16175177963))) (node (node (lf 702640716170477700) (lf 3457393) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376620322962) (lf 7822203208151649861676) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133264076869) (lf 1004423676336767044) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724918087123332661300) (lf 15570108504) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 14295408773) (lf 864770297587630096) (lf 14295408773) (lf 14295408773)) (node (lf 138001260044443) (lf 8043735274921919152174) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 909834881834975240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846332141) (lf 1062964968028831826) (lf 16846332141) (lf 16846332141))) (node (node (lf 121508719730837) (lf 7600833263271384809500) (lf 121508719730837) (lf 121508719730837)) (node (lf 117111478853765) (lf 8855392020763685584954) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 7231871355800711905300) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 891803995751956615) (lf 3162443) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 129205167038635) (lf 109955995041832) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967751) (lf 122606687289382) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 13960151096) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 7822257251347178405932) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 14966980696) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 7453367412465659838520) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 8855220860888101011472) (lf 101165808402580) (lf 101165808402580)) (node (lf 11658617006051033448476) (lf 900825483422728244) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1827035) (lf 6567788564747913576460) (lf 1827035) (lf 1827035)) (lf 1153058959936815292)) (node (node (lf 1319063) (lf 864776894657495068) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9150512907644345892928) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 134150351650836) (lf 66528037642341) (lf 66528037642341)) (lf 3277077))) (node (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 12684992683) (lf 1116994970222805032) (lf 12684992683) (lf 12684992683)) (node (lf 131955422773392) (lf 12616982588) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192074449) (lf 111063828348996) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233932) (lf 105557613084712) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 1116987273641558060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788950) (lf 909804095508938760) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950812216) (lf 936859786321412164) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627475) (lf 8043645186436697161744) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 119852807847988) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 134149814779916) (lf 942187) (lf 942187)) (lf 2105535)) (node (node (lf 270365) (lf 7379562406379015110684) (lf 270365) (lf 270365)) (node (lf 57730333745161) (lf 9150512912042392404040) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 9003001981259928535060) (lf 132506789388489) (lf 132506789388489)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 30239321546759) (lf 9150512887853136592924) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173398212802) (lf 9150666041026793046100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 9002956955159259398182) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 954876376337989672) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 860290894866645042) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 14094565458) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 702640709391581200) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 8043645202929371578414) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 1703944) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266875) (lf 1062958370959065158) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736230924) (lf 954848888546983964) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1116992771199696950) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8117477196528920117260) (lf 15638241477) (lf 15638241477)) (lf 2105537))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 981879282806915112) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124496039062568972) (lf 1004400583371014164) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823917) (lf 103366038880306) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774704907479523460) (lf 3178869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538661834773) (lf 900814488306352172) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 122609506762822) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777044238822162438) (lf 1116971880478474256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150619963546) (lf 9150548926545760272430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 1062957271447273480) (lf 6241869909) (lf 6241869909)) (node (lf 16846266557) (lf 1062970465587003480) (lf 16846266557) (lf 16846266557))) (node (node (lf 8117414157133615939732) (lf 8855211860285916020764) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 8043681241621995257920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 97866467393556) (lf 15638257863) (lf 15638257863)) (lf 3260681))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981860438154) (lf 119852807651368) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8781650092566125297862) (lf 12819185706) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 129754720993336) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3473791) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 7822284272944942678060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1062972121699680338) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 891813887195267128) (lf 16577781975) (lf 16577781975))) (node (node (lf 12349341846) (lf 79169937899536) (lf 12349341846) (lf 12349341846)) (node (lf 12685107373) (lf 963875879145439284) (lf 12685107373) (lf 12685107373)) (node (lf 6241853473) (lf 97865930522636) (lf 6241853473) (lf 6241853473)) (lf 1153055660864929980)) (node (node (lf 1269911) (lf 963856087936040988) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 9150539929242110165056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 7748515297854340235284) (lf 66528037642281) (lf 66528037642281)) (lf 3375389))) (node (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 12684992653) (lf 954868679756480552) (lf 12684992653) (lf 12684992653)) (node (lf 50033618231379) (lf 14966882372) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419314385) (lf 120959433146436) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114359947894924) (lf 94562496708652) (lf 114359947894924) (lf 114359947894924)) (node (lf 31339772813353) (lf 8855401020266358947884) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 9932275720) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 114362363347012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 954842291477512208) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 981901273039798324) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 7231952416195958210572) (lf 1990885) (lf 1990885)) (lf 2056383)) (node (node (lf 1319069) (lf 7896071240443822080028) (lf 1319069) (lf 1319069)) (node (lf 128107132035271) (lf 8043744296414825070664) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 101166210285606) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 7822320292945868685340) (lf 12953329809) (lf 12953329809)) (node (lf 127557309112518) (lf 981901273039798348) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449976939) (lf 13960003622) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 109956263641128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410953392339) (lf 1826904) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 13288276038) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 116553870114851) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 95662612316206) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426882133) (lf 1062940778772611080) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238713) (lf 8560235113882099269700) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 8855391997673941401616) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557171361) (lf 1117024657037197364) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 8707709956493916209164) (lf 1990851) (lf 1990851)) (lf 1958079))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150666010240467468316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 1564680) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 107763548586026) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 3195245) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031319405306755432466) (lf 1080981565829988392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 1062972119552196658) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306159669) (lf 16376266868) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 83418980840616371454885892) (lf 7379400270195359711248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 954858784151928878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 15838576648) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056411) (lf 1098989367538155594) (lf 2056411) (lf 2056411))) (node (node (lf 121508719730843) (lf 6420241642551826022428) (lf 121508719730843) (lf 121508719730843)) (node (lf 46734412161093) (lf 7379562422871689527354) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 990868890010189836) (lf 16443547845) (lf 16443547845)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 900815587817930792) (lf 32438747504683) (lf 32438747504683)) (node (lf 1504262753983479878) (lf 1004418175557320724) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7584211051) (lf 127555295051826) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 981879282806980652) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 122609506795594) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 6936804531906789441586) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 7822194185559232315408) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 1116992771199516724) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241820701) (lf 129756331606024) (lf 6241820701) (lf 6241820701)) (lf 17248919773)) (node (node (lf 270359) (lf 7600842270470639566876) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 963875879145537600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 111060607123476) (lf 16577781927) (lf 16577781927)) (lf 3293453))) (node (node (node (lf 9740205152083120300036) (lf 3457359) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59927477723179) (lf 900819985864507432) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595529) (lf 1004418177033715754) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084186217) (lf 13960183868) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224988445433233416) (lf 85767007526940) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 7600959372857044434988) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 1062972122370768988) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440295481) (lf 9002893916859104002108) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959644179) (lf 7084369458605781860368) (lf 3959644179) (lf 3959644179)) (node (lf 12684992669) (lf 954873077803057204) (lf 12684992669) (lf 12684992669)) (node (lf 193522637144096) (lf 111060070252556) (lf 193522637144096) (lf 193522637144096)) (lf 1007727)) (node (node (lf 1564823) (lf 819740899189112860) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 9002893894868871446548) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359007)))) (node (node (node (node (lf 155655) (lf 3506479) (lf 155655) (lf 155655)) (node (lf 1409156) (lf 927827290380402716) (lf 1409156) (lf 1409156)) (node (lf 58829979639883) (lf 1117010363385823308) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 127554489745446) (lf 8255266891) (lf 8255266891))) (node (node (lf 15944059559941) (lf 3514795) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971407) (lf 1117002666804314152) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410819158163) (lf 15570821224) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 134153707094086) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 105558217064483) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 7822239238048180518958) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 5973385289) (lf 1044928579017981960) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315284664) (lf 1044942872669519940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 85765396955164) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445602264933595545760) (lf 7822284278442500816950) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852597349) (lf 882782498684698636) (lf 7852597349) (lf 7852597349)) (lf 1056889))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 100067236438150) (lf 837764092583575592) (lf 100067236438150) (lf 100067236438150)) (node (lf 51132458688525) (lf 9395757068) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749316948012) (lf 129753781469226) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053390700723) (lf 1117024657037197352) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135158341) (lf 1004413780731969604) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272185396) (lf 129756465823826) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 117108525670547) (lf 9150287701274697891856) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399583387) (lf 1116988373153185838) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 882808885621522440) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 129756331606104) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 7084324429206577840156) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926681115941660810297348) (lf 8855301948771138011194) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 9003001976861882023948) (lf 7449944167) (lf 7449944167)) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3260743) (lf 11208417415) (lf 11208417415)) (node (lf 96218878664843) (lf 100059182432296) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858300615) (lf 1099000914557960212) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 107764488110136) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950966136852) (lf 7379517379178834346028) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785941) (lf 1062972121162809418) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 7305757431078695960632) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 7600842263873569800208) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 954865381221548084) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853149) (lf 1062977062656868360) (lf 14832853149) (lf 14832853149)) (lf 16443482301)) (node (node (lf 188431) (lf 9150368772665060474908) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 7822347334334842257472) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 120956211920916) (lf 66528037642343) (lf 66528037642343)) (lf 3490065))) (node (node (node (lf 5033271307) (lf 3195219) (lf 5033271307) (lf 5033271307)) (node (lf 1351139265865949226) (lf 864793387331960872) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 131955422773448) (lf 1099000916034355242) (lf 131955422773448) (lf 131955422773448)) (node (lf 1657395039200706664) (lf 129754989428796) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 114908697059469) (lf 94560953106467) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418983) (lf 954857684640301100) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 9395339272) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 9003074060844199149628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 7379562399781945344016) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 113254932774964) (lf 516151) (lf 516151)) (node (lf 827427) (lf 120955675049996) (lf 827427) (lf 827427)) (lf 2105591)) (node (node (lf 8191210140627507527822) (lf 837755297698627612) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745221) (lf 981894675969966152) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 8707809040083765051412) (lf 132506789404873) (lf 132506789404873)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 15302230148) (lf 1080949679992700956) (lf 15302230148) (lf 15302230148)) (node (lf 129207314800843) (lf 8043744303011894837332) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 7748515307749944885286) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932933) (lf 3228003) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664227982) (lf 119852807847976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 15839518828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 127556905664586) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 1116998268757737507) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 7379562416274619760686) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 13153894408) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 9003002007648207601732) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 900805692213231644) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 7822320307239519846454) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8560181039900245147660) (lf 7852564549) (lf 7852564549)) (lf 1056833))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 927836086473162792) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 1004396185324437524) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 8560172049193664806954) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286643) (lf 819749693805723692) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672078421) (lf 1062972120760156228) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114419) (lf 15838576728) (lf 16712114419) (lf 16712114419))) (node (node (lf 954848892909928580) (lf 79169937801232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 8855392014166615818286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 114362363183112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846332125) (lf 1098993765584666706) (lf 16846332125) (lf 16846332125))) (node (node (lf 121508719730829) (lf 7822194192156302082076) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276696404162) (lf 900825483691229248) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 7748380189865518874644) (lf 6912794663) (lf 6912794663)) (lf 3178761))) (node (node (node (lf 22541129293831) (lf 3244363) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816082649227) (lf 5100699688) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858267791) (lf 1004423674323501094) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 115461069619256) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 8855274919476792344620) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 115461539430482) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 8560172056890246201400) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738647188) (lf 9150368766067990708240) (lf 10738647188) (lf 10738647188)) (node (lf 106115557187757) (lf 105558217064500) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827031) (lf 6789149493632830849036) (lf 1827031) (lf 1827031)) (lf 1153058959936684220)) (node (node (lf 1319055) (lf 900805692213329948) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 7896161332227578953792) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454227497) (lf 7231970434992514236436) (lf 62129454227497) (lf 62129454227497)) (lf 3293461))) (node (node (node (lf 11476770955) (lf 3178841) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 900825483422728232) (lf 11611234445) (lf 11611234445)) (node (lf 1080978823360086160) (lf 12819333180) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347177) (lf 13960249412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114358941237388) (lf 5100601379) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653868811560468630) (lf 8855364991469339918380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713690646) (lf 114358604627976) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643491687329514818043960) (lf 909834882774548548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111123) (lf 8855301925681393827856) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 131948912148532) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 6789203536828359393292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056439)) (node (node (lf 4362346513) (lf 864776895462899740) (lf 4362346513) (lf 4362346513)) (node (lf 12101532535098123534344) (lf 7896161336625625464904) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835899593) (lf 9003056024455457079316) (lf 136904835899593) (lf 136904835899593)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 8043735265026314502172) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 9150566962934502342742) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 8707908129171172032550) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017453136398098442) (lf 3211625) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 30240126951443) (lf 1080977167783411752) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 1004410480989077554) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 1704024) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 6346382602065745772560) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232307) (lf 9150449847353957941294) (lf 67624059232307) (lf 67624059232307)) (node (lf 12765696388745191374922) (lf 14093533192) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8255135803) (lf 114362766000202) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 963856087935942684) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 8043735279319965663286) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 8707773006888699510796) (lf 1908965) (lf 1908965)) (lf 17249018097))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 1080958476085461032) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601103884) (lf 1004410478975811604) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177901) (lf 107764085456946) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 94563100688428) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610133) (lf 122608834773062) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712114389) (lf 134155183489116) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237139) (lf 6420241635954756255760) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 9150666020136072118318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 1098986069003108360) (lf 6241869901) (lf 6241869901)) (node (lf 16846135485) (lf 1098999263142838360) (lf 16846135485) (lf 16846135485))) (node (node (lf 8117414157133615939724) (lf 9150359765465805717532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 101165002326036) (lf 15638257831) (lf 15638257831)) (lf 3293449))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944578930204810) (lf 131948911951912) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8191291231262545068174) (lf 14966669354) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 134152767569976) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 3506559) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 8043645201829859950636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 1099000918718709842) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 8707773031077955321912) (lf 16577781943) (lf 16577781943))) (node (node (lf 12349341844) (lf 954842291477315600) (lf 12349341844) (lf 12349341844)) (node (lf 12685107357) (lf 981890277923356724) (lf 12685107357) (lf 12685107357)) (node (lf 193522637176920) (lf 101164465455116) (lf 193522637176920) (lf 193522637176920)) (lf 1056891)) (node (node (lf 1269903) (lf 981870486713958428) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 882786896731209748) (lf 62129453998121) (lf 62129453998121)) (lf 3391773))) (node (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 15906349229) (lf 963875879145439272) (lf 15906349229) (lf 15906349229)) (node (lf 63228026216531) (lf 14966931530) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445818464107210014928) (lf 127556503011396) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1543675923) (lf 954858784151683107) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 9150548925446248644652) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 882786895388639240) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 990906280384888900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618171440365453450) (lf 981863889644388368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 1080980466318344244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 7453313345080875483148) (lf 1876163) (lf 1876163)) (lf 2023663)) (node (node (lf 10805813393) (lf 8043645193033766928412) (lf 10805813393) (lf 10805813393)) (node (lf 128107132035269) (lf 9150548940839411433544) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 103365233573926) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 319523) (lf 7896107269240841109532) (lf 319523) (lf 319523)) (node (lf 127557309112516) (lf 1080980466318344268) (lf 127557309112516) (lf 127557309112516)) (node (lf 8255283307) (lf 115459861659686) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944059559947) (lf 3440993) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 954873077803057192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092925651) (lf 14765514844) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011597586640) (lf 120959567364166) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 116553870237748) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 954858784151732270) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973401673) (lf 11408850952) (lf 5973401673) (lf 5973401673)) (node (lf 141303956185273) (lf 8707809066472044118084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025421) (lf 9150539902853831098384) (lf 33537051025421) (lf 33537051025421)) (node (lf 141300197728441) (lf 7084387493895012302902) (lf 141300197728441) (lf 141300197728441)) (node (lf 1089999768121016514) (lf 7305793435686459179020) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 9445859000902036996286))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 783720896249823272) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 122608700391432) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 13960036394) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049483) (lf 3244397) (lf 95118293049483) (lf 95118293049483)) (node (lf 102816619585683) (lf 1117010363385823272) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1099000916571226162) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306044981) (lf 14093582418) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10182981059645553156100) (lf 702640711807500304) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399648939) (lf 963865983540887598) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 16375513096) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056379) (lf 8707854105766852788298) (lf 2056379) (lf 2056379))) (node (node (lf 88521223348365) (lf 774704901304713244) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943860034904130) (lf 864793388137316410) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 2007269) (lf 1062926485121859596) (lf 2007269) (lf 2007269)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 95662612267048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1504245711217672206) (lf 122605479329812) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7584211047) (lf 129754318340146) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 3449251) (lf 3154239499) (lf 3154239499)) (node (lf 64325524299797) (lf 1080958476085526572) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 1004418179181199434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 1062963873214988338) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 8855211853688846254096) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 864793387331960884) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241755165) (lf 1098993765584617480) (lf 6241755165) (lf 6241755165)) (lf 17248788669)) (node (node (lf 270351) (lf 7822203199355556839452) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 981890277923455040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 13959856148) (lf 15503777959) (lf 15503777959)) (lf 3326221))) (node (node (node (lf 1138699) (lf 3490127) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 100060658843688) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858284177) (lf 122606955724842) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792662171752) (lf 12617187388) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784716) (lf 85767007789084) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 7896107278036934131756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1099000919389798492) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1044938474623008828) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107127827) (lf 9150404794865009737744) (lf 6107127827) (lf 6107127827)) (node (lf 864795044787617948) (lf 963880277192015924) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 843877) (lf 13959790604) (lf 843877) (lf 843877)) (lf 974959)) (node (node (lf 1826967) (lf 7822239228152575868956) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 9150666030031676768320) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487591464) (lf 945837291514511380) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440927)))) (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 1867948) (lf 954848888547278876) (lf 1867948) (lf 1867948)) (node (lf 99740291179273090748661770) (lf 1117012562409111628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 129753513033766) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 113254932774952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 15571083368) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 13960298570) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 105558217089088) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 8855256906177794457646) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 11945787400) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933496) (lf 1062957271447437380) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569877) (lf 819740897712603164) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 8043645207327418089526) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 8117450174931155845132) (lf 7047258181) (lf 7047258181)) (lf 8658034753))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433063) (lf 864785690750451752) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551710733) (lf 12818939916) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 134151828045866) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 133053122240658) (lf 783720896652492844) (lf 133053122240658) (lf 133053122240658)) (node (lf 46734814781461) (lf 1004418178778546244) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 134154512400466) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312389) (lf 774698303698042896) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 7822347324439237607470) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 103359999082504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1062970472298020956) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 7379472334386467536924) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943859833552900) (lf 9150449853951027707962) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 9003074034455920082956) (lf 7986815079) (lf 7986815079)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 129204361732267) (lf 102258474123304) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967755) (lf 12819152934) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 108863999754296) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1099000918181838922) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 7748479288848530505784) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376981) (lf 7822203192758487072784) (lf 12416376981) (lf 12416376981)) (node (lf 35738221912093) (lf 1080966172666970164) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832803997) (lf 81373255860236) (lf 14832803997) (lf 14832803997)) (lf 15906611389)) (node (node (lf 10551816850932691550222) (lf 819740897712701468) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023060679) (lf 8043708263219759530048) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 127553281785876) (lf 62129454243881) (lf 62129454243881)) (lf 3522833))) (node (node (node (lf 5033517067) (lf 3277139) (lf 5033517067) (lf 5033517067)) (node (lf 1351139264859291660) (lf 102259682132008) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 114912791167120) (lf 12819251250) (lf 114912791167120) (lf 114912791167120)) (node (lf 132507192107241) (lf 134153036005436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817677) (lf 94562496643112) (lf 114909770817677) (lf 114909770817677)) (node (lf 7010591510958326464662) (lf 981879282807177260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788998) (lf 828739301008310280) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445950943320) (lf 891820484265033796) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550643867) (lf 864770298393133072) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 116553870311476) (lf 516143) (lf 516143)) (node (lf 876647) (lf 127552744914956) (lf 876647) (lf 876647)) (lf 2105583)) (node (node (lf 2214830097) (lf 7822257242551085383708) (lf 2214830097) (lf 2214830097)) (node (lf 48933166948361) (lf 1080973869248512072) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 9002956945263654748180) (lf 136904835915977) (lf 136904835915977)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1116978477548535836) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 9150548947436481200212) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 9002893904764476096550) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 131948912148520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 16376127604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 129755928952906) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 1116998268757762112) (lf 14161436819) (lf 14161436819)) (node (lf 136352328261814) (lf 864786791067549742) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278219) (lf 13288128520) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 9003056050843736145988) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280076) (lf 85767007567900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 9150485880549023481910) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 936859782563315724) (lf 15906709733) (lf 15906709733)) (lf 2105593))) (node (node (node (lf 1220741) (lf 3506497) (lf 1220741) (lf 1220741)) (node (lf 31338833174537) (lf 954857684640038952) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468941) (lf 12819005460) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726061) (lf 8560181056392919564330) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907479523466) (lf 3506545) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339638579221) (lf 837764092583641132) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076821) (lf 1099000917779185732) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320661) (lf 16375513176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691175955) (lf 954842291477217296) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 9150539919346505515054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 945863679390810120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846332093) (lf 9003002015344788996178) (lf 16846332093) (lf 16846332093))) (node (node (lf 6936696433977169445004) (lf 7895981168451274506268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 954873085387358340) (lf 7822320312737077985344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 9002758786880050085908) (lf 16040927463) (lf 16040927463)) (lf 3211529))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 22541129293829) (lf 22541129293829)) (node (lf 837765199746654346) (lf 116553870114856) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405532717255) (lf 1062972118746890278) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 12348751928) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 65424767508503) (lf 7379562415175108132908) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 122609640079442) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 8707746009480191049784) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402580) (lf 819734300642934800) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953559227) (lf 927847081589604404) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 8560036924712169029644) (lf 1827023) (lf 1827023)) (lf 1153058959399813308)) (node (node (lf 1564833) (lf 85767007666204) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 8043735284817523802176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 846758099712180244) (lf 66527500738633) (lf 66527500738633)) (lf 3326229))) (node (node (node (lf 13624254603) (lf 3211609) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 105558217064488) (lf 15906218155) (lf 15906218155)) (node (lf 131955422724240) (lf 14966816828) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507057856721) (lf 115461874925636) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936836693155233932) (lf 5100822568) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 8043735273822407524396) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1044912086343319560) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 8117477227315245695044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627467) (lf 9150449830861283524624) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 136347495530548) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 936846588423585804) (lf 1892581) (lf 1892581)) (lf 2056431)) (node (node (lf 270353) (lf 7600923335263932383260) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 8855392028460266979400) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 93469628776486) (lf 136905372803273) (lf 136905372803273)) (lf 3424553)))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8855392004271011168284) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 9150666042126304673878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 97867943788586) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 3260777) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32439150206995) (lf 963886874261880872) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133264076883) (lf 1004413779524010034) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 14765654108) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 6420169578360718196752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064422427) (lf 900815588086579246) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765561280206010400794) (lf 720904) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13946292525157864652858) (lf 990906280787542090) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 121506572230805) (lf 981870486713860124) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 9150539923744552026166) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 114358605250572) (lf 16443613413) (lf 16443613413)) (lf 17249018049))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 1116987273641295912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 13960101938) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973579) (lf 3309941) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 927836086473228332) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 1004423676470984774) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 129757942218856) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237127) (lf 774698304234946576) (lf 1237127) (lf 1237127)) (node (lf 1548349) (lf 864791188308672564) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 108857557303304) (lf 6241869853) (lf 6241869853)) (node (lf 17248985325) (lf 1099008059235991640) (lf 17248985325) (lf 17248985325))) (node (node (lf 8117414155484147122316) (lf 783712100559470620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 9150485886046581620800) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 103364025614356) (lf 16040911047) (lf 16040911047)) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064422538) (lf 136347495333928) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125297806) (lf 1004400584847409194) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 107764756545596) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 8855301941074556616748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 122610311200856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 8707908139066776682552) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 981863889644191760) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 1080969471201902644) (lf 106115557073053) (lf 106115557073053)) (node (lf 193520221224992) (lf 103363488743436) (lf 193520221224992) (lf 193520221224992)) (lf 1056887)) (node (node (lf 1564827) (lf 1080949679992504348) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 8117450179329202356244) (lf 66527500509225) (lf 66527500509225)) (lf 3473693))) (node (node (node (lf 13624369291) (lf 3473755) (lf 13624369291) (lf 13624369291)) (node (lf 15906218125) (lf 981890277923356712) (lf 15906218125) (lf 15906218125)) (node (lf 50033618214931) (lf 1704127) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 129755526299716) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1812111379) (lf 954858784151855150) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558569) (lf 8855419034664868462636) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 945837291111350280) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 1062963874422947908) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 1116971880478769168) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1117009263874179124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 8117396131735627300876) (lf 1925351) (lf 1925351)) (lf 2023647)) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 114362699792580) (lf 9150566955237920948296) (lf 114362699792580) (lf 114362699792580)) (node (lf 1117024664621465800) (lf 107763280150566) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p29383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6523f9c50f0ac11f2e3cd87568d9707dc3c8864b06de030c18c88831112235c45a87e5101223543e588b3203e0a2407380e90cd219ac12185b3008601ac012860b0b16092440087fd110223043d688950fe600442ba8223026e1b2c0e7876902be1c5419d501f8c960dbc0618286a03b0d8c80dc79b071d40663c88562a02f08141c75015815a029c3ad80490041404e2c8862ea02303ec3e8500f9fc61e5c3c3500d873a155c2aa83dca0171bfc3838786a01312f40914811849a093c21040fb919a204207ac0fb03aa03d20aec037042505660ac81d302b9401e08b849a85b70db416d500580520eac02e87b78f6e20fa801c59d04213f061b48fc0a00300a41d54fff873a012c06e83dc9ffb0b847ab4f299df610c47944ffb9df610d46cf4ff984ea3fde01982109feb0da43c88fc51fa23fce4178ff191ae20227f7c56303263fb644287dd91a61f727f5c2031fd3050c0ad4fe78f2219242258fe58cd6212442f4fe38e461c842c34aef8a7e2bba7f0c0d101f102ee30c8660816f02dc00a80ba9fab01dc20f4f219d46109c7474da39b463bfc7ea8ef29b473c8421484271b453c8679084351b2d0e461b883909fbf166435e85f89fbb166438285f89fb7072c0734fd98e4a15343ab4fd782c6148a7eac42f084e362a7e9c64b0cd53f4632582190511117e2ab80dd08bd3f3e03b84209a6b1ca4245853299eb34d46a2843519e93f367e68eff0866368a7e6c431086e362a797cda11e5e10d477e4fcb83f23f047e4c5631f8f20dc445c88d11153f161b682ff1f813f0e1b087529f8307e41c14fbf86da08643258289039a0b727dec031001200827ddc14104060c3c0ad4fb98e3a05a41914fb786e61cbc7dac64f0f0d3ece01c83b89f63084c01d803709c93ebe35e875483831a8408b82ae837f06fc0e881c09f3715d47cd862e9f5b0afc262810102493eae2da8047078d3ea6100815a8f6f233c3db4fa78caa1a0a7d2c47909b91c4e39387868e1f1c4c3b6870e9f471e643a84fa1844220f27cdc8a3119a22423e9c1fb02ad1eae42187ab0fa6047a7cac3ab1f1f18bc7c4c841114f230445347f99f121fe27c6c7ab117a1ac27c5c6df029a0bc27c4c8cd10793e0e2ca802f098a0eba33ac6750cde1e1a7bec4b1020604927bdc6df029a13f27bac8ad0fa53dce37d87010f0d3dae01a83b89ecb194c3414f4d8caa0a52719c7250a6521b62ce820e80b30e7c02c47a78b7a0b9e1738631809a08ca316c6310ad218b2343c151029e07b2340c6810ede1a1a083c609085618ba02cc6210102107a004c109020e07b2003c0c500ae01640038009004e1e9c2d4839b00460ee41dd849d10da3e2413f8ea31ba20fdc7b68eb51d163b0c7c78f8a90db16a40118f8904fe3dd23d3c02900461e9c73f88598b460852425c811119a22ea3f7c5e51f361fba3d3c27f1cfd00260128d671efa0e6c01185a907723d94012802707ee358c7c5884b0f4e21b46a780230b520e6c1dd849d1eda134400480051ae635a46b5868b1f05001e061805900ae031407080bd000e3e3222fc65f08bd0a4e1bb82928ff706c40d787588fe3155c32f84628eb706740d380a703da041c3f847598eb21dac3ad47f1816600840ce81a71e99001e7b58f730052009c6e08029004638cc130827518f231ec7128f950ff61e9c3f8884b000e3e2c6ff88591ce206740d380a7073a01440f68107004138ce2c58029004602ec05a81b1035e01d403b8e7b1cbe38cc7128f7b1ce53e7e2ab845e8feb3d7c0f647b38f661fd27bdc42b1ef5214e3b4866b11aa212646b88ae8f4b233442942218f4a2122003c007000216cc1104f9d90923e6e466889a9edb0e6c7b64f99919a1fe27c7c6e70b1a3e3c4244f738b523dca7cac0070006182c12348598052008c00380031bfe2164130827f04f609d473f8e250c16091c3fd87a710963e2c7388f9504253e5e2158e7a9f2b171c0288c790b4e08c41498f938ede1ddc3a94f91828607b27bdc0070006099412387f90f4a3dea719c60b0c1238ca7c7c7a5113622ec7c24f8d80463df42d4821290df1eac4374f8b801200042d883c49f1316a401182149f0f179444ec7a711393e162f285710d553dbe2cd8f6e9f0713a42404f818f4e212a7bfc6e71ae53df601480251ac13d96014802500463d946b78d611ede359a7bdc8a30c5d3de63178f7790a623344514f759d7e3dbc7514f738046084a7b8cd5f04fa35c27b7c39b07fa0ee27b6c5a509b60eea7b5c02900463dac109428f86ee0a3a42cc02301751ebe3d788589ed716742d48e7c9ed323343f7481f8fde233440f4f678b6617927b2c59d0b5236427b1c0eb1ec322240a4c8b50f9505160a48145004114c62a980d3019e008424685330a62187420f4f5f827e04f4010438f86e20e3a7aec72502e214ca7adc0c301d13d6634185970d093d5e028823287030da41c04f5582160aba535cf55060e0be41828a6a9eab3d545c982fb15053d5617e830914c53d4e0858edd8d2e0aba76bc1fb0282056a769ced71dba10d47694ed7885e10a476b4f518ee61dc40cf81a903d934fe1f183f107da34fa2c2c10b004216141584f4f8ee61dc40248f4d809a07b27a5c03507753d2601881349e8f12842598de89e8b0e4c25d83a89e8709a41328d589e773d0c6d384331e753d0e21a84311b49) (ReplayFast.packedGroup 6 0xda41bf437d86d20df21bdc36906f50eae1c983aa907700bc7a243a787260e9a1d7c393075d12061cc8480878b0e541e247e590761f9241cc83b107120a641d8828903b20ec40e480f9076203a3e7c83b0f9d073e44681ce8fc322343f0485d911a2172416c88d10cd1f3644687cc827720b409d4011905a00423e3c82d0f8d1efe41687be8f5b22043d647c591021f12459c8b51165219645a886490a322d4428480b916a202a403c8b5100d21c64638870902b231c40a4873918e21ca43ec8d310f9216e469885a9047234c411480591a62012448c8d711211ec646b87b090f7235c43d485f91ae217a410c8d71041205e46b8816915b22b445e4879915a21e2415c8ad1055215646088548f8323043e04877919e21da3f6c8cd0fd91e8e46687a290d72334435476991b61da244cc8df0ed1225e46c8768912723743b4489191aa1da238fc8d10e3d15d644985748fdb22442ba47eb913215d23f4c8970ae9073e3f581ce8fcf1fa40e747e58fda073a3ecc7e7039d1ec63f281ce82771f6409d40118f6200423d6c7ad00211ea63d480108f471e8c00850e58072135c1dd432386d60c8a192c36b064910461cb841089070e642414f4789763d1a857c39b215d42ae2a990aa9c2b07e470a4e338aa638ca7a5c39b1e9541b61cd906ca06f155481b505d86e64172833c3a120cd3ff62e38ffca1c707dc80c50e18f2a3f02818c60f2061401e35090069f9f0e7c7e74f8387263e0a7dcc36b1f713f561cf8fd49f570e547d54fb387363eca7b5c39b1ed534d62a98d349e9b0ddc7a64f5d8a9a3d7286fc03704190a461bb8290852f0ddc14b44638aae118a1dcc39b077114be2a9852e876f0e6c1db43bb87360eea1dac39b0769108e1cf8422883b0e7c20e441b873e106a22ec55708b9116e2ab845a88c3155c23042f386ea0bca17ac37505e9124e1d08492867b0dcc19e433786e60cda19ac3730669126e1d0849a892b0e8424a43db873a0f6a280c5550a0113fe2aa84fe89fb155427e42f186ea0bc21eec39d07b90f661ce83d887ab0e741ea43d7873a0f5a20fc39f083d10861cf842089330e8424c44f98aaa13e227dc55509f50e2e1b8838a871b0dc41c6438986e20e2229bc5530a6d14ce2a985328a6b154c29a50a7873a429a851c313214541ce2d19072a0cb0e8483250dd8b4e057280ec1ff20393dee2aa8f7a9f170dd47c54f6f806a3dba7b6c0391ed9436e0488b76a1b3195434250d781f2012411850d5912a08cc2de8402a1a7043409a50d1821a002481b8ffea19f00bc1d650cda0420eb23eac8810faa048a3fbc8c70fed432e0a181549033231c40c484b90960a8a864c6550cfd431e1258334a18b050418b8158a18707ec0aa50c1840203e285fc16f036d42f6116822f002615dc10950bb8d5e42e61d690b7908a22fa6dbc101210136ce6d98db6a16b080c1c750b3a04e22fa858c049214a08c2857c5a1077542b631986390b0d42ae0bc8e32a153014420150a780a2171c1ee50a581b2035401043ad87260eb2851c3750daa05041784e158f2a15826f3cdcd1cd2062c6b64ddd9bba128c25e84b91bb537766f384b1095a37726f3cde7098a3c026dac7250a9a1d5224bc3a1092d36ce6d98db5098a38526d9c4b1095a36ca850c54520f1427e1bb80d11e9942760a18e16a13707c41a28161032942662588f029e0b13142588f04a12f1e34287854521121f8e0f9888f032a20ec3f1507983f241e284ac1690e3a424e23d8520a12308040a9508f8b7a17f2846c6510c9e161a177c37502820bba845c887118b231c462508983e615142b050878b7a17e27abc5a91ead42166f98f15095e3cda841c76d0eea1d42840c393005e048c81083ac892f1a8424b507f82da029c0db4e1b8f3218f43a94e178aaa1b6c1e784fe9b6f36dc70d84af1c2d3abe7408dd3095e3aba24bc117092d41f63cc8fb520c6161a83dc403080e11341ee50798f2a15847e38380a0ef058c23d851ea0eb0e7c3108586a0e700cc13f821086730dcc19c507183a241be0ed8152900720b4401506d80760eea835c7d320d307ec0ed81baa0cf043424c50658aa6155424950638b8a17043c3506184960cda151c20b0545417e1d0810d092d417639383389f6b1e647da505b8742125a82cc5b1008a415e2f2905580c2414e45087bd91021ef2828c14105e5413e2de822ea09b030c1b6864b0f223f44424c66b10132124404504b81860a2219dc373067541261b987270675411e0b781bca08b1884040825c852b0ddc14a50438b4e08526accd591abe09946b85041840e010c112503f8b1e179281ec2911e33197432c85869e1b13a428943a987260ea2777c20900d609226cdc4070806114c1ee497992f2280c0478ae29b1f363c78683eb1ddd1fe613387f89b1f0fc41f28f189b1336246cd8d8f084e36aa6cdcd891b3610946c94d9d87e2163c1d64d9b885636266ce8d9b0862362281dc7750ed61c4281ccdff047639f281bc14309f93c4e21684291e2540d6016902ca06707440ed8154a06308240378248a05f09ec7fb502d8b260eba3fcc4350b26182c1c9820900d600b412487f9075d21164408844a05707440ed815aa05316a401d8212a04f22043ea502580660832811c393086606347c18fad2043211c3ebc82d0fad3d5e01d8210912b171c7ab47fd823a)) (q (ReplayFast.packedGroup 6 0x7dc8cd8377170a462c1358909203a2d845bb847308ee155c32f80dd052a46041498b51049a20448cb80af04f21d6c3ac91ad0a8614f45bf8b830d821ae47ae81710e4a14d483a848d045600828d6c79104d60da417b906aa32f09ac6b69197037d2e064b18b812357405456451a984ce19a28d3c03704292e06042896303ee466c5c2918b04d62ddc23984770cbe0374149914b16a220440df9197170209dc75d4b818c4a10d43ac8f6d1cf5204606e865f0a72153c2a690e316fe2e0c408888308c621ec1e48b80a34b20dc8d1c88b0ac946060b79180a34300b404f519ba3362c228cfd19f086610b4739519f9cf610a4749519d8c3e097a8cdcb850c96258c061918b0f2240745b0919501ce1f240a487cd1fe220d445b88cf21c219ac8ccc23914bd465680e8b610f22192c04291951592466433488af11723fc441c901f04c61f7a8ccc26904ce1f7c7f9901ea32b1e44135919521c614e40df8b77232f150c0988b7ea1cf439c0de51958c96220c4448ff11166407c33482430c4a0a028c9c0c30c9641828c7c24b22960774824518b96ee27842a38963012207bc8c5918f231609ac8c8c7a12169463e5b087950ac622240a4918d161219540f787950ac622240a4918d16124494073834f068a02f4564914b16a1463606180e6a3172ddc4f0854712c602440f78b8508e6438c444814923122d8489280e7069e0d1405e80c315922d44584865f2295462613591878f3642d28c2c24b0ed61dbc19d81dd2295460e44488b30292220c7f880c30c963f4c467823b01d14606125917fa2961ddc19d4f918aaa3e428bec1f5012645428bdc5cb219121464288888a2f304bc0948020a2ef21cc27a51758a2e2e0a8b9c1f9224945c658480d122b144468888668a2df121481b48a5913a22928b6c28f052a196412e513f8e4a44fa8b5cf610ac945a638e840b0a45459e0a282f2a2cb02f48ac51638196112a403c1f3011e438c40388890396052407351618c76161a8afc0ab014a00828aec1d503c6054a8adc6cd027213d28acc20101e1455e0a082f0a24719248915155818645428a9c031016545461c0826d01cd453e06780f8a22f192c88b514d81a2452e1258292a22f447c8898668a1e7065c87980e684d7445c3cc826aa29307548a3c1e302a92e0684a8b809fb73f6c0cb51458b7a08c28a1c5a3041d45060b88534a27f1214297513d8c92112289dc05b01d144e62e383daa22f09ac3b7876b0f122e1419f8b770e8e1e6c88b8b6113c207e4892835d06ca0e0429e8ac9106a2e0c31388b302e219a429a86490c9641145bc8b0901ba0a4a403c1f3100d44de0fd8131037144d60bd87310a6919b63be84fe8ccf19b43b08666a25b07cc2b1511f83e209c288bc33f03e6151c2b19125110a2d843ee911e84e31e4c1c0426b84d62dda136c7cd106d09ae19f826b06c62d841b28ac922662dac0fc8795070220d44598831100a20dc3e6835d16a209b45c2911712c6024c0738271018a030c3128b79225a2c22899c1f90f2a0e0441b888b0aca449428685070a7a2dfc5c08b83226315542428f5ca22f11ac88b426d8c4e09c413686690126090c122864312c62c24897c0d105251f7e3ca838084d7278488d89e114be09ac4b187df16ed201e8718fed032d1f7e0f9833f012244945b0836106ae2b245a88161032e1f7c3ee8149100e221407380eb04e2438c06280c300b618945c28b7916122dac896c4651f4d44ae2b1888b101944a608c815484d727840f9833f16ee44945b0836106ae2b245a8809702c2065c3ef880704e209ac3138243048a2e14584912781a24402892c7951f920e020abc14102ad448e0628448a24322cc335511f86c20d5c5648b51012e44760b08196a237151c5bb5119832e3fb42b15117a1f603d288ac7250a69444e41c88b8a223441c2b2510f9612443606880f0a217192433551098ac6441e44588b6a20b217c3e4510381a2092c880c655052543fe32f82929d5f19341444ddd9bba3aba87ecd1f1a2a12e469350fb84f640921dac59b076943e607490f7a0b219aa87ac19701d643ce0a487dea1e304c40aa50efa1c6200e7b080e88fd321143f447eb90061faa876c03721d7167410950e99cb6388472687f91ab9439e0b88b82a1a31eb43f450c78b2e17e285dc20307213d8e7b190e2a0f7073c449506181ce19a482cc7cf117141462ca90baa097165c843503d8ca619f281ac3c909fd40b606280e8a047194c342501581262dda804cced1a4a099c68350059ade3afc1338e2aa00303541474fef88d61a027e5c1170d420ac27e2c013003a04d2365c3730d953ed61bb90d09f5f00c480a4531819a14c27d6c39f20f53e561c98f949f0b16347c24f4586ea4142797c37720793c4e1f590589b3b07cc7f748df8726401246ec02720111fce3c687f286d30da47e548db9f9a3cba46cc373218d235e2178f1291ab10d481a48d380523672468c7231f69233e1b7904a919b0ddc83048c7872640b2460c393200122f6017902290230e7c40848b58f2a3f12446c02f1f5922063cb8fae87070da41c1428786de0a1a124c2090491091e104824688270e5c209486783ea3d6a1e3c395078d0b761b682dc8447081c1114225840e0892144c36f0511103e1cb840e85bf0db416f42d986da0b62142c36f05090a9610582a486ff) (ReplayFast.packedGroup 6 0x9725bcc1fb037921f643e888492c7031407343398b4e1b0a137c1a304de2b248c48b6112c609ac732834f13c20d0c5a8816f20920ce403a803301692c2632480c520c11fd62bc8ff68673068c56490151acd09be8c48963067209bc5bb80a7015e02145b081f7034609ac48487950fea3a7c8da85430a7a2e145bf8b8302e238cc69a848d00422de475191930c7e18dc13c8b090b0e08ac7974b799d3e18942188759099e39d2137c1a31ace09ac4848e69161209bc5a88b45170a2ddc5bc85390a8614f48738433037e2dfc5c181d11cea13447194b7983463a7c871854d11062e0c43d871d02d245a42918b790812117a734cb610f2a068c6b381f704d6030c8ca8b850f3218f434182810c861ddc1218757050e14e48954b6b83f606da5a2c7990c7a3e9a19cc9e104c246245b0896303ee068c1358e65068a2d4419c8085168a2c241258e27209207740bd817705262e0c32186550cb2197c5c2842316f21e4c74780c5081a40c420580e720c23e643e688a3116e18bc2c5866a968b258c4f0918916c20ce404281f7231a052444487952236158a52fd18504960e3c0e881d522fd21863bb914a8673068c4f090db1acd068e0d1833904d6405c5b081f903460ce4135901716c21e545bb84691212440c564915513c22dac1a18b5102de4174393904900b2218412a80d11e9a297c73480a922662d1418b81c105fe14dc72a836922ea3942899c227054e0082734c1fd01e121861358ac903460ce45bb915513c22dac1a18b5102de412412187990f2a11a45bc8b090c9a032c43080a304b60a1c319880d1cd2222c2b14b6b83460ce42358b6b22662dda430c1a303fa1e545bb90e70ac6220c42f8860a2ab151c1a79124a207068c19c826b202e2d843ca8b772206278405691b50ac6220c42f886122e145362ce85fc90c3068c0fe833908d22de45bb80cb235e21842a68b82a207068c19c826b202e2d843ca846916f22ddc2a38563224a220c1a28ff110be2d448818b09019646bc4028b830486443e0bd9048a02f1e8480b48b985ee3d7c7d44339867207e45b081f323010ce60d18b8516ee45344f0915516c21e448878ac90c4e0ce433486670c922de42338b6b0bba297a19cc1a303fa09ac48488b71172222c41c85630fbe14f487383431706028c05480ed16a2154c0b88f5d0e4a0dcc0f68339028a0702887c1a3170a2ddc8a689e103fa45545b080ad21ce4594887416d82d605b40105165834602b48b2918aa1cf09ac873518b8c961e442b18369110622247f888b3231619aa8a6d15516c21e442a38563224a220c4448345069e3fc44598b5115922d843c88369034609ac8cc8b09229a092c32190490cd2057c3129197050146665b0879106d2068c135864b0cd6462c05e81cb22b2465e17b80851b3a046413a90712091462e8cc8288a1cf14e429e90e6a2ab45540d15181a03a27828aac26b2035411e0a184fea037081480d47e782921f9a430c26b208e06f45a8815f02e22e0c8d7916910fa2182835c8af0cd139a6135853d1fb22e0a5c0c64b018621a442f87cf101e22bc5c04c878c96030c44188891fe205244598b81a03e46a407348d98eda1dd43ab48ab8c5e1d6e3e388aa84df46040ea826e85bf35b46b084251ac909be0b788d9230206dc08580372149068e4b181f7231609ac484826f17022d843ca91ab0eb62b2416f8b7703461e6464383771cd2150c29e8b7f1706154c7ae81710e4a3f6429a848b0c663f5485680dd20c63d32734c3770f3209ac5c08b610f2a07dc4848c891cd2158c1a1888916a205240b7872720ba039c3ab8755017a1a5c7a690632159321e3cc8ac904d62c248aa834316a205bc39390490eae01d4319825a8347258c56482df04d62e045b0879503ee14e40d18563224a22241a1814916a2039c8c683730e4e41743cc9049017a031458480751e9a2de432a80b50aae1e1c00b82ed0d360aba16fc26b17022d843ca81f7186230bc6af834316a21e640b7872720ba0a645bb91970a72158c443888910320524073918d017a07345848f4d0caa085c3c386c505da0b7c5a2475ba35609ac8c5826f17022d843ca896303ee24248d980af014e2ddc3fa91b5190e32242b1836911120bdc0a480e7231a02f45848f4d0eb641aa8dac26b0a7a2e0c3cc863d1fb11fd65b08795121214e40d181ab0ac622240a480e7231a02f40628b0916f20ddc2ab87f4a36746ac135918b04de2e045b0879512c607dc5bb91970a7246cc2b18b091112052407387990c7a02f406290c91e9a2de42ce8465211d46ae4b191ab010a09ac8c5826f12c607dc8db8b09236a19545bb808504d62e045b087950a72158c441887b0f32153c2a6863d17060a0433f824b0b3a2d44836871d02d2148c21791b9885239fa8dbc08504de462c13591b3236b06fc31e90dd0eb146ce4b180c316ee09ac8c5826f17022d843ca81f70a72158c441885f0f32153c2a6863d16fe2e0c8d78b790ca6119433f8b6b0b3a14341d2906d1cf146c636b8786a35f102c8d6c64d0891466e34d8786970307fc408c7a1071d2016326828684df258c0fb918b04d62e148cd8b8110222b245bb84730cbe03741498243235a01d405a803104de14e429e8b8302e207ec0dd426f8c4e438c442880504dd46b65c28ac916ee189c6b886170b461902408cb8112c6))) (q (q (ReplayFast.packedGroup 6 0x33946708cdb196a10a428b858f005a302c1d78509107a303c43587110626120c7a98ca4a48b09dc9494855808e16d41e247a98f52215492252b3a1161bda958c27b25312dce4eb853f16e54abe2d090e4a55b10a41d752ab89a21252954c5550aa6155c20e841b003e4a9e2c1849aa45f48bc42352a585024a4a951c5530aae02043108422a5431a5c158529f8aa6155c20e841b002a15e41dd529d88961d842b1529b915a1aaa94cc5a71fed4a5e2aa85530aae0f541eb857f0036108a94ac433075d20160658804a52700dc8215291a50a158a8d4d17317a921de43b883e9f831e547e080cb0c9a46a2947c1e703b20552946c3650ead4a2e3c9864903ea4a268908382a50f1e448719285a20e19aa941c7c10f51208e38e882322ed4a063c9837ca243448441a527f802615dc1dc527d821a126a93dc5a302b912562aa85530929419634a9064892b043424a4f8d9f1a210a93cc3a1200d49de13e9142a4eb09f4939c5a3234d49c62a98557244f185420d519f8b26489a16fd19f05bd49be6a78dc508523702936c203062a0e4289cc051227149ae2328460a4d3422c37952678f3a1c42389c7990e25404680882a4a4ab1bb411c85e48fab1f5492a52658b7a4922208c06d085a1042931c319056149862dd83d88f873dd43e1525f8f3a1c2492ec77d0cf9496623c853924b13df6163818b1ef9496e392852ea4b314bc28b842d1809495e28b8c04a4ab22fc35852538c2a107a928c6e70d55493e3108420a48b01b43049244a49b16c41f58045078948961639225031622fc8138f7ca497182c1338eeea4930b8411951898b664622923c5b107d61792922c42f081d490e17082aea483050c27d523f886a0eaa793c6df1e4d48f62bc8577089a0f6400d841e9ef301b4304842f1ef2103a91dc031026a007c05c52398a4a419a91bc7950ac5087600f80b48437081c10d821d21a1120e082868f090548d621386090c5d48ce00782a4a4630e0c465c839119548be3eb81229027040401788128f671ecc423522b86e60dd4156857b245640bc617522ba41248ac312877b0ee61d4a915d22b192548b613a8256a45741cc6175229802e007c0595227875e3e243154cd5897612bc66a522589621a2c358522386e60dd48b8522180860182208c5170821485e1f59216a43f414c2f1521d8d2a416a90dc7b7075942f61ba8377209d313e85e8c4ea43305740aa47eb8c1e1fac8185211847a00a490850bd86ea0ddc85e4211802608426dbc4c51b6d47661ba837123b1485e0228060a42b01ac04d52138756484642387bf00c1483e3de8060a41b182c3f6520b8afe107a8d1d1a3103542ce08082bf0d5e42cc46e520986e60dd48f646af8b1a0afc35752078f2a14f41b446af8d1a1aba902c7a30f6a0182901c5c700a208d2900c5f70e1147fe0d78754a3fb18547e751fb803602ca8fcc44d00b147de2928fce80df01bc3078410a3eb01b404f46af8dce12f435751f38b4a13547a551f186e60dd4159c1170d420aca8f7c46901f1095e1b9837704ad47b634b82aca3d701ac04f51e98d2a479e2cc86c29e9306c47a4425780ea095a8f2c3eb0b6201141e351e387c616c481f51e18b760f6a409c2a30faa204a8ecd1d9062d477e0f281d702b5477634a9066a3b707940eb8154a3b31dcc3c08708a3af169c10951d58c9619a28e9c79322a307d48a8519b8d3e466a16cc6c905360bf416c50ff8042429487f51d1812207bc0cb51cf8d721b0478c51ad819646b28e6c76d0efa19fa8e5c203071147261f6903ea38f010c01480610f6e0ea2398c17b0e6214ca8e2c7970d7a1c328e1c0cd019e0082136c26d070547061ad9048a37f1b7417a51bd8f2a46ea4b1c1f712c546ee0fb8564912f1b3409c82dc9047208c44b4fbd80ea3ef2885c5db22153c9e0a685009def1b1c37941159b12235c77b84351e4d044608a811103d946de7918da708523c3a79dcf3b1e1546d6009801b017146ce1b9816f03d92e0e06d8653170546be0b7833aa357197c06e8460a16f42dc3555133827244ca5b0cb61075546a67f982868fbf07e43ef519982de41724b3c2f912cd41ae0fa901f0f263fc441783829fb7058c2a087fc8c03224483545ff8bfe15dc30047e183de1f343f08fdaa32f3d840734b098f2207dc584519581b2089c14a518d825604cc01047e78fce039a8c5c48509f946260218222a2ab197c8aa518583c60bd28c0c5a921c945fe4328888a2ef0a6c7dc517585360c8a8b8c10b055545960a684fea2ab037414a51338d9a0b6a431d17710c5441688280e8a2571f8441340b1806202c287fc24d052540560a190349fc312147bd416582ca0c8a52fc35514bd3ba606e90fe9cd3026c6ebc7c7108d34d63d6880096ef21543d44b618bca2d4644e883e95931dec3ab49e1806a42ba484cee91bae131477048b983ba03e2137c63d016d09ae31e8682834709bc45c81fd034609ac7328909159246245b0834316a205bc82480f501461fd47f0825a921322e413780ad1a6922e680a826f1cd2029405589e104d6406c5b08b771212151c3ca88b906d1446e7af815aa2073c8473a5015a02a2b22873c5790b061b0a86dc5a7041d4186106820f002a15e412d501593c209bc0d1826b203639941a78b609cd309bc69ac1a301e92e16439888697070f342304b7f8e46) (ReplayFast.packedGroup 6 0x1d2464c447fa51e0044647847f09d6136464c44eb8b1631f464c9293006e0984455885718f613ac642447f802211fc400886f18f922ae2d483ba90df323c2c58609085e22ac217806d0aa6027c0bf855090af10bc3048f8e900311fc94780110aa609a463b81b30aa111fe3518c8f0b1600449478495093a135c63d8c7d190a320423f86e70d1642da0f5c1eb107d156e1f888c08ab333048538c568a370fc490845179442023c4c344ed8c2e097224ac4cd092911fe23f84eb88520fb41d544db83f21e541c18fc71c2911fe6588cc919c6335c25692ac88fb0f8c1d644439bae0eaa0dec20b0fda1a3c3468c4509963132083c3f11845004604281d903c200440838c49188206e40de44418aaa155c2d985b11866429c61f41bd885a313464787710efe311c38486e7090611fa083c011020e06f42208443085a4aac3b8877f0aa61c2423e84db09d6145c24f8c1889d7337425a8c0889b711fc09884838a7e285a23fc553181d11f6216855319ae145c6074443820e00440de8441085a4aac647844308fa1b9c66b85170aa61de43b881311426064465492750ea111f66718cdd0a2e15542a985091815110e2aa85530886338c66e849f0905110e64787790dce335c25492588883323c667844308821b9c66444438ee21dfc3844441999e4aac66384a9191e33249558cc7198a110422183f31851110e2a98bff17f214fc0988a0a888315542a983f7197213a460e853d1819103606281f722d603a21e1c5550aae16cc2d88c51214e32aa0dec107002206f46568c8f196e32c43738c210efe1dc438485550aa6155c613802507e60f0c62890a71956100c5f98bff17fa110c220855b0ab2146c28c84ed09d641ea1e1ccb107e632dc373858d0b6611fa0dec77f00221dc43848107191e0f0c0de86e7190906f620681bc882315542ab8c53214e32f21e1cc8f082216cc2d883c28823323c23e8ccf0efe1dc438481bd09b610443d7c57b02b9136e67185550aa6137466e84838a2e142460a447d897e12cc671440d805a163c2b885b30b620f0c25f90b725290f0e2aa855718b2429c66141bd886600b42c783930aaa154c0de8ccf19c612cc94a883d0f4a0f0c23e83a1200e1254653820b0fda303c2ab840d0a7e04c450d447d8aa6137466e8517183110462aa855324f90f0e2aa85530ae61a24208927d19b906f6016858f0ef21dc42a984bf252a210c45681bd09ba306429f86ab14421a24346868b0eaa0d746318ca0837b12fc2c785550aa6043424d86890d55041e00885550aa606f40838cd9021a126c2bd8fb0820f332c00881bd07863e946478ce70b1a1dc43bf92ab19b21c2466f86e7020e0fcc6154107820e15542ab847d09d232fc8538c55185611fe021823b20ad11f62aa85530aae3074609840b181906f60de83c3804a30aa0decce7092a33643458c8f0b1a332c036847d037a120c65984ad085215542a985571806301460083af08fe10341e1883c890700e4857447d892a3364672842f19ce323c3b8877f0e12337c25186e7181106f61048c690b4609dc8d341078aaa155c2d985b118aa429c65f4011991e00442418f6d0f5e041c0de8cb287871e941cb83c3081d06f6214802d191e163c8328cd900da0e5c2aa85530aae06f46018c05180224641d7847d08fe103441e83c38f461fb401e83c3257906f68328cd90942337a083c7af0ef206f42c78801020e41942598cd6820f10b48328085020e136c66d4801894e49620dec42d20ca02143bc81d903c2154c657851724b2151450981bd06ca4a4a3d7d065010a331c6658cad0866129c3d78ccd09b707640f08553180a14fc26d8a0e8f5f41946638ccb195a129c21987790ee2154c31292b7180a2bb429f928d141d136e3a581bc8907419404281d903c2154c6248c410372311428b8483143a127c6234483988231248328c450ef2151492c4011802230e20f5c89d0bc1004624e8085191e07ac0f084db09a649140418c5f00224ad4133860b09064aec18c8eef0ff220046578cad19661ebc20844838c16162c035820909a6136c24e8c89086e120c6638cad193e1a3c01683af107a211c43592c28907041c65785170822215c43784831939041e21b802d075e210445381068023323c24e84db09a6491462f806b04124ae466f8cd9199632cc1cc860f0b1e00b421483af107a211c43592bf2576328c082868f090200443f684e9007a4af62d5900d197d4ae6647849d09b6134c9228c5f00d6082404281e103d6020c3bc92bd198e3324656858f005a10cc1d7883d108e21ac960857325864ae464f52c389a6331c1cc8cc9093a0414240801109d200f465c839d23194b06435839900d6082495f92bb193e0414347848100221fb4274803d0b56403465c52bf8ef2078495f52bd8ef2078430792bd195e145c208885710de120c95c8c9ca57f49d419d52bd8c1e10b42c7802d075e20f43d2841119014aee34b8c6382160ac262fc77903c231846318c6518d2163c0168517255a20f4420886b114e120c0838c5f18d64ae634b810b05621d2c19d524589a6136c24e87710aaa1dfc2a99245256a4ae46588caf195a32cc28b88d70c12302c208850910ae303c43787110626120c7a98c9ca57332241c988d51082229c647858b18fa041e08392b784c24a4a95acc8f0ee215543bf8553199a)) (q (ReplayFast.packedGroup 6 0xbf44ac4cd98d1a204a05ac0770169335e7e582f499a71e346544cd180a208c23dbc0430f6d333e6a48d3f1a7133060ee8cc1051d0ca619482b0999b1dbc3be87108f4f1e9c0f64ccba15208ca664c7b31095331e21388c0998b10bc2244cb383f232ca0d0c073034202e265fca35197e28c2428c8510ac9330e41e8221078d3306196807d22d932fe1df8a38997b07cc6544cbb8d921bca650c44f00b2328265cc54f016d32de0f180f0996b38547e3837c99671e548d2837c996308141c84caf8cbe11ca656c111093532ae3b7877d0e1132a62888ca7a5661592050c44f00b1027636486f680070284001809c8f6f00a402f87b7118132968458564994707440ee80f099431984800841e993f07f40db4c9d889e3f5264cc2bf1b6d32563468c8f82020a92644c00f013d14c60ee85309437163c50d47eb872e1faa642c5931f2932062c8922498fb1e4c88b4c558972315261cc5b7187130ae0898c2a983307dc60c49878a7e261a425c58f1095156615f85588e270dcc3894c7b80563df263bc593246931b60b4916898d707dc8924c698a8241da633c36f1fa131661338c5898cb1e841c84c618476462262fc65324d523561c988d491a70e4c469437d8f2a0df262ec4d323b92e0e2328b828aa7154c7ae455b8b1e156a62cc06b0c16091a62bc3ef09760eb262ac59507de0eb2629c5250841314601b81b3026900260048134989b1b7c8b24c4b8b6e16e43c34c498d920b6a623c24b221d311603a80710525310e2b1917f089506ae00f801701de06ac0594c4182e214ca61fc1fb21e130f60ed81d3037130ee30c8422987318442cb8586986b16fc1ec4c33809607b2223c0c5088d30c686e815d0b3a4762615c1e103be30a68cd82b0984f155c06981ec90df142443742cb85360b2a611c621010215342104c2186c2406a60ec6570b0d3066061919721c50da63ca8368982b0314324844a8a5301fc2948420982701d412e4c0b8ede1ddc3a84bff8f2e1c225fdc79f24d92d4629e90e2953f1924943498782c6065a48cc1f30329065e0f9819691570d5c1b082ab002e0832437c78d1ded213e447883921c1212e1f190ce8eff2d448e447798a122a7a3b8c69509351abe2d385758066084a2acc1010d1a212c35741e7849647020ecc10b026900460f381d92252004224ac1190021110624e86aa882301d412d43c38f7e213a1cfc4a7084a495a083c5a11ed5004661c839f20e6041c1cf81b10aa615440838495073e0f0c2208cd1020e0e7c1e1801108210f0e26c81b100661de43b883c30ea609ec81780b90aee006c806441189b21dc43bc85550aae110465d83d50aee40bc3a940118efe041c26c87710e12135c1cf81b10a72323c1de83c3082200442748cd308831e0c3b885570cfe11b2008c0110aaa154c5fe8a0717f61e340b18d9c88230f9c1f18cb08787135c201439f802230c21ccc1f71ec506f6104858b2419041e00887790ee2041c3a887570b4e40bc6184107802241cc6184011802249c41cc8c47073215640088c8f0ef21dc41e18751189a4a8c61a860b0882162c1cf8107205212742aa8553187a138c1c988d5200e20f40de8c3a820f4a8c61a858b253e30f4016810717fe12e41d643c380224a8c1cc8c35191e15642c584110aea31141e1929f187a00b408384a117fe0eb21e1d2a3186a182c133858b09aa30f40168435078515d6265906488230e642ac8011254630d46478411188a41942678c3d020e21ba208c5590732312421b808503b207840dc85a708f2104426f803b188615542a983b907ee30fc2748c0b0a7e2842208c559086e0e6400892a3186a182c1338c8f0b164a7c61e802d0787041c7ca4399991e15642c580112546154c2ab88ab130e12542088c13123231841e18caf0412182c1cc85751f02107420d801b0afe403465583e709d20f1c0228c269233323c00885591156261c6098411092a4a8c60a89190942319248cd2a3123231b42c5802d086a0fb41d58843115a494260acc8f0ab2162c0168435002222ac4c3841107da099c3058f949827104424a858b254615cc3448c13005a10d41f683ab107a3e6460a868b0d1e24646538c6d0216498c9254c158b1600b421a92a318ca099c7ca4411892a104466b92a30d1624646714c13892a1de40f08caf0d161a3c65b8c9d0e9a0cec95d441199624a8c6338393092a162c95182090c16335c48c8ce3095a235441e87ed0b6616c42084919810a24625ffc60b04ce10d47c74bf396a240fa510c3190ff1286e1f691c916a20eaa4c3c7790ee243743a8486f8c16099c21a802d0b163e5242bc0251e2515660088c8f189615642c788ab19691566647801118964aa466d92a318d6215c2ac80850aa6155c20d86030af222ac65a802d10de20f41d583ad086612b46728ce912331d34952486f841221bc13091a69157154c2ab841b0af21de43b88f6d21ca1d422acc5550aae16cc2d8855890df0e647cc87ed1dde1a3c3458319194a4aec674485787be4a5c66083e719c111fe42387c724290046008928f08fe46040168c7a89d716a4836447f88fe325494784eb04c249ca275c011251e4abc2758c7b092a323c2c68c7d190201b4214868b095a49d41d78c77107a211c4218f990f8e22b404f927304ee317481883470d6120061d78dd7013d13ae23f8011192a) (ReplayFast.packedGroup 6 0x4b5633792d4a60b396c72684351ab94c0e2df85868ac31e342b053019f120e9a23fc47f0755120e2418c0ea5ff4afc37586ed1d814bf62878bf597f214245fa52fba5ba12e425d8dd29e3b3ad46e88ebf1c8e15647614efb8c32106a6cfcd9f1e3a10a477d52f98b2e190279cc9f90a7e2f5a6cbc4251b2d37d679c84af1be942e62ca802f098a42e435952f7886639d297ad2f51ba612fc6e052f58986130474052f383e2444a2e0c5c1045d44263c891090cd14bc626484ea94c329841a2898ea227444c96152d3a5a62a0267bcd111cb208ec6fd45b78b6e16742fd4ceb99ee08e4675503f953229dc1808a669c3b080407880d1207d341670e8d4d0472341270ec23d046e3872977c59d1bd94bb61b48a76a5d732dc7d452e98402451a973d11304e14b960fc81f313254b8e72c8e4d07e23442970c5df0bba306a889d1131d21351e85592529a7b0c2c1818aca9a6f040c25790809a0317041184cff9d8613146e848df808a237a67ecd3719fa33fc2568d009a6f34dc26284af1a8d34de69e84b11a6d4b7e75b84c51b954b767408e79097a3702742ce851cf20f9468f52db9d3a346c1f78e74a5b33a1468f83eb1d654b5e68f8eb3047638227d2c1f31f494b562db85970bf54b4e538834513414b4668d8ea107e239d2931c79125212a26546850915113046288926288af177c2ee8c1084b70a2c12d40bb88ae02ea70cc04500863862967c045008638024b3c6a112cd4b366678d3f9a7e4b2e69183ef1cf934fe1f98d3f1a29388e71182671cd93d0e1318f431c594b263c8928490a307cc42851218f26448488f4c058a7e3012963cf630bb24a12962c5d90cd537a66f484ad1bbd24660b1853f12314b0e3c98382a583151c6b64e918f2619a21cfceb11cf23a441cf8ea6a20f441c33352bf9cae3acc3748eb6a2231e4488852bd83f21e542b292b99f8e1f7a88cd11304e10e6e1ce839b08053f6608b84e29e4b15ec1584c49868e3ee48958fda85972054165482986ca3f621d0c487074120763c68509194a21ba1b5c36b0d920bf414d8899103a20a462481c906453be62a487509b5304640ac4d8983ee446246bcda9085e3c9208acd89022a235c21b84331df1446604885472231011e02382229a5f34b469752b783f21592795c4771e554ad62a28ef0a55f1ddc3b7827f04f61d4a956c63f0b0d3df63ca8f7c994f1e343638509194d3c9e1e48c4c99b7195c1e48f2692cf045c24c495792ae336c4bb495792ce0c1c180895692cf259c0d152ab86c21f2a954c1f719a532f63c68cbc9f871ddc3b78fc2a54b043426e52a388e60ffa8fdc3cd00a545a600991fa9dcf1ddc3b7916890a305847d243298f0a1e0c3be82f503da21441944d7d868e2eba5d2c347174921463c28783021e35f21fac85107e93b8e29f8bc69dc31b0c3a84d318b7e0f724f8c9f116be2eb41a389fe97431b1c3648ba09a5b34c41f683f31a5934c677183ef1a6134be7738ee107e234ba94fc61b04bd4a5e00f82b0a52b16fc1ea4cb783a632da941c577250546260e99188a48b1a5c9224b97860e2e5a6cdcd9b0b7e100a5dcc5110a122ee2946c50717c14a0e2bc8660969f1b0460549f193e2277c1a28b4e93e30d341a089f0846b1e143bb87830ede08d293ec619083d49c6039807103d949b6009801501bd363e02583d8877f1b1c1df8d8f09e9096e30d825aa4d70a6c89952698a8e2a42931c507154d3d768838f5c846b418c11a50318a1e40c292cc19d0171495e15882f49173074445c5245a22e138a07bc1d301ed48d686b82f4a44b151c6ce5211869a3f6a906c219112d47763b7877d240147664168836a3930efc2b2917f22c5218e0658862a28f451c8ac437f83e20d341bf4ef1860e3bc2670c48f0aa52ade67089a7068a2ada670c34d068226aa3eccce10fb146260f180f881ef078c07b51818a8e2bc28b6c1d1071d45ae0b083470ff945a635c8750a2cb151c55e5129a1161bd2892cfcb1ef537b62db85f8983b196c60e4de39bda12846f14f27a22e3c9a88ed17f08890e862c383a1073a13e288bc3a10d42161a878c14106263ea257ec30714511d7e288850715f91be62ec85df1479121e24390368deb1be43af86f4a15f121c7bd509781223632671c14319c541de06f81eca0631e34354854320613df60fc834d1ef941b623580f49f4b3e942af5065886e36327cac4ff1f2a13e282bc07904b5218e09c83bf0d9a218a81fc41104b601e40785031a4d2157280dcfcb09c54036941809ea00f1b2441150018f1a15927ffc091135d3f460a682f486933fb41a44fc9827213ca411c36d10451f8e3f185629f631e345564fa59fda065a431c86308953e560a38498869307cc1a4911c9f1f14d4297817520b53df62a38f7c9f031e547becfc906f93d8e3c885649ebb1e442ae4f1b90320b726c7c1cd0895333e6c78cce9da70d444ff4cb38a2232ca6c1c0d308ce43026bec11303d935ee7698d831af6109c6be4f1393760d345634ef1869a32d26dbc17b02e61262179c14d05e5352e18a8cb0902f205c16e4d4982260ca269cc1110931070e0cd8d4b1a820f8469d419b83363bc41f48f0e83370f941f78f1a833306640e1819a99d3047484b4ce788f2131a672c0911465338e1de84fe99c320646244cdfa14e3ffc1474cdd87b203641474cdb92ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3a9ddc52509c54ee62878bc2a76f14245e253b583aa0a529d9c02f07554ec606980cd083d104613a8410a4670c6c9198248a75f3a9474e84b91ce94eb60688294a7571b4c27e487d82c621f29d4c1f30a7e158a9d3d3a717fd09e630b827918254a76062929c967f0c0c59f53a7a69e1aec80753238d6e4c8a800c1f720014e963cc90c8a19b050431842a38d1a0ae41514121a19a04827a1c33f1e8635627e8c6df1fa12fce1f88bf30ab54e8e7618d7304ce38ba9d0c20302ad49562d992549fff010c7ff539f840211ca7ffc23700c1250e7ff8942a71f132c9c7539d89ce126a293c61d0a4e10829cdc44d1c694e662f8932ca72f01ec228841ca53708cc8278049052521ae21a90291c79213626884ea878f13a42d886e709461a2c435800d078e4a6c426520ba47a11341dc8013002a482c1ec486b8d16164427486e7090221ac45d86aaa72b11341ec5393844249329c8c43f24994e3e34a852509314e3601d83b6a717078c0ea813302a94c9636a9324a6df15141b448499092407a8d8c79f26dd21f60f9853f203221f42904d2d9a5a333a26ac4d509d506e61b981d703be0dc413e81b906cd31b62928c5c902300bc91745558b0215ec2fe44498aaa46c20e3c361102105a6205871d02d231b49c0887f038e2194224435f869a068a0ffc1ff06bd4e262728c5309c54e1e2d283ba81d7189c74840e581ca071c0755385818a474a9c1c53d08164e02882c0c5220a30529c0c56310fa148a7cbc4271f2d4dfe39387caa6fb0d848e5537ba04a03d2658c7a119614de62e0904f0d09441e88390e29a73037499c8d38a6ef1e342b15375861643823c1c7770f061dbc6258fdca50b192c7a0c791250a48c2799c791190e48c2783c615084137c62c9858f0b2a3d026f1c57f0af217e2654cc4d19a20bca615d08d0cfd027e015818b013d230e2d985e2902f205c6f88f0f095e3cca40bcde309761294783433182820dd43c382f5066230aa0e2c5110f1a177c1818219013a32a446181c5102d4dce17f82191bf5458e305862e9137458c6a7818f1abd0a8e2d982d10472179444d8f6901f6088c00682a2a00700dc801535380764d4a9b8c20900d61e8a734ce691181479627491e49f8f1e8433f42cb8596209235fd2311f8e4b0a35bc6bf0d6e161a32ec3770cba1e1a9b1d08d0d090f562dd83d482f305e49b1435f86be20429b7c31507154db636990349197232c378536b8d2a40da9b4c3c918bd4d9e2fb8684a6cb00e41dd536382ea00829b0c7250a6d1ca6394872d0b0d11860698460a6bf01fc210535d806a01dc059535b8c2618542975359801e02629abc79d26454d56134862ca473133491c487590d621d29a9c5a9077148860139220a6a31b4c81b4b858dda0fcc2f4451b8086146a27acf63170a13d2948c5910c513e0606592908fb307e47c040ff81fe03f408087d8a69f1ad435d8c1ca69b0dd436a8786a6971b143be82dd268f085c14a51618c6a4582927c081249d38d602893469c6317c42f58586843b005c10e4d099c6238d41f58d08a6934d2449f809712414d260488093134d3ffe0498ffea68f171c1ec53458db613fa5bfc32f16fd4cde32a8f4d266e0a429a1c57f0af217f29a0d19b05594cfe1f08d168f4f1e9c7a6533d803603541198f4ca6773aec749842f1ad94ce634e86990f0d140636b87870d3a140299bc0d504b94cd6139886ca66749842dd8d8f00a23d32998c5bd0465312614d8c488d270c5450b46918d261a443c3433d8e4e0cf289dc1f522754cbe3ce8fa69d5f032c757532d8da21b3c2c352ad8c6e4ab2995c79d215a1b3c35a870aa6531924334426d83ea09b2993c1f5018a1e4c32490f8829b1b7c0a6532586263d12991c6d30e114c862fb926684db09b407442db853a0b6a7e9c5ef1fa53e5639287210eea2ffc35e86bb1f2a0f3c7f1531f8d7a2ffa98ec63d219148c63c891ba90df1e34183923110dd105e20b84629fa717d47f14c678f2e1d42404c5db0f16030c7e9880918cd4c6e3c591bb110e222446288b30dde1d3e3b3866a83731d3c0dc53198d6a2ffa032c6d309fd018e032800100c54b2e9658d1f1d660fc473c53179d6e3af42598e80a5974b2c1f983ed1a294c469888a86a62b170c3c34ee18af2160c770450ba06606e21dfc50b077d4a5689c82950cbe4a52770c7231dc11dc6272877109bd4bee0fa8380a5bf192c334880905114b163c592c4a52319348d6929105110efe324878b0bb219ac45888b710e60efa78bc26d01cd0efe41683be9beb37d478b52dda5f64b7c96e53138b02363a97ad2f51cf63af42628dcca6232a8c2ec8aa0a61f39ec75484af1b994c362a78758a6170d848c353098eee1dac33f52c78bda17cc7f15125a24a3e2a66bc78b258d05360a68c4d1ef6334466b53078ed61dd438451a58f1e07e4870851123494c0e3bb876b0d054bf62f885eb1fc54b260a082f4a52320b440641278f3a1a12090c127000a04828ccc79103e64a428b1c18d032236fa1cec39d260540fe2a2853b13f9315e0138c56990300ac6404d9b8c9a458a62ac02918a9121e36b848685e71b7c1794cd18b8e334264ec61919392ff61ae919887370e6c6cd4bf597ea4bf42818bfc973740fc5cd92c917952e6e17f830b17354b261818b8a98234b247b14a8998222a2261ac4531869) (ReplayFast.packedGroup 6 0x47543358043004a10dc305858b07e608ec8dbc62f241e22a27bbc547236d01be8b18f7700dd365624284fa87c30f846ca54339ebe0552619c04f186548662fa85ef0b0d44b63c8912c8fc302443f05151811e45428fec16f2431418e8fe84210c3a1d5a008d0630b7a0042165c2cb22ed50c606d8020a85f0d3c8b9542d814602a47af4c39a38a4c7c35e900b1872302a9c0c16303e64e02877c1f721dd50ae26991e8800300040068122a85316f42dd80530041509e3ba84cd09a61d42a12c7250ea54966039925881e704a4079542386ca06fa2f4c695099e416a2f3c5bd0b321c047b986910c3e161a2b3c5e90ace179aa10c02700c14c562df93148c2f0c147be40198032185a6eac0191ba94ab600c92aca7bf00649ef539980324e62991c01926451ade00c86b68e5300643944c2b803230aa0bcc01902f14d8e00c936282db00640b64fd380323f4a7cac0191f294bf600c92fca6570064995532d80324cb28b3c01922cd4d3e00c934ea58f00649634e31803238c28b0c01922c1446e00c911a983b006460e4c39803230e28e7c019239d43fe00c90fea38700648e15179803245e28c6c01923193ef600c8fbc9e33006478c50b1803242c2856c0192159423600c908ca0fb006483e4f2f80323cba7d7c0191f5d403e00c900e9fc700647f14145803205127afc0191ebd14c600c85308043006401045878032161a81ec79d2079507e01683a8a83b1ddc34241e183be0782922c57b2489500e0f99402a7ff0c2c9ff44a3896a128aa0dc64b27e1463e1ad918e837341cc0dc47838f0a1e0a77cc7251df10b6e09b82daa277031489d48638a0e218a95bc795256d4e8618793a0a63307d496152ff8d9e4c62905c3f72415429600c90a48fc707cc3f152458b0249128e4c2f725fd336e32d8cda8fd7141c8e4420984121faa8fdc0db23f548460f8921099bf3ba466f47c983ea1f240a48ff1106a233c3b08382a3271e448c94fd78a7e3f5a8cbd1970ac501960a18064a1ef1e4432490f712c5506629f9172867b0cf41b3541782c23622136c0c504d950562ee9288a8270c2c2ed9288a7eb07d49fa4e918c923a4281ec5f7207950362a39172a8170beca0640f38032080409791792386028c0794feb862a3faa8afc01901ea4304067915ea7ff176ca0551bda7fe46f2a08c65f24f9503e00c86bd0eea3f4c5ff540b83f2192494451ef81a647baa04c07722a54e9e33886790d211de62878778a4330d740dd45c9805e17223d5c02f020617263d583ac824f078c093806508aa155c329879d03d24d4499c86d30b91184e3ca826c8b9300643ce855703d2194c3c386851c62184c3414127a432194c3ce81e903c607542ab81270f0e1b4436781550cfe00648b090de824f0c4c3299219024e115406e80db045a1dd42e4801903d2155c9d34db3847636ca90cc5f11bcd3c0e00c872b0e5e38c26f3c1e303aa486244dc0291909128e25c84a31e05127e25a84b3093e3c2222dc89b1bcd049ea04865301b6035c0f48557024e402c2fb85eb07b6116c30e8420824f194c0935409a812502aa06c81924d5502e329879d03d2078c0ea81dd0aae1c9429a85370f0e152499c86d320be0552a04c6530f3a07a42ab84510e4a402c3424d659aca39cc21a8e96a5131e4c94454078b2a0eb28c9c1f72325218e32688629a971e746a554058a860da2900c79d2401212e3ca884a909f1b3442754038a8a45aaa00c09301cd4ae695c91bc9c6f0fc471b53ff9ec2219a9fec203061e1e6c1ab838ca42700a490953fb8f1a15727e4c72706b6386a749cebb1f2e3a4a427c47b1f91212e42792b68fd3163c42585b10fd14fe610181c6a7ef194c33f486f83f221ba799c1f71e65200e0fb8802a39319348e4520d85f648326efcf471bbe129478153f58c924b9a9f9c49f1bb521d67268e51084e396a240cf0d09d204143478875090121de43b83a8a7e31e4c33553ef86ae46c29e6c163279946de0488c189b331b5438648318fba20c41bd41e183c21e1a6c6d1b71b323bd42178d8ca7db460c3654d99884e10d46cc438b8f3e0e2a9f5c4e30e9a137a663c593198d3e867d083ac9183164c133862b1f12230235fc7750ed61c322dac1f50d7d011e2da8046a7d31dd43a953e7812603929f2c1f722114f8e9be8214a1f31e2c87c516d829222242b150f9818a19242ed90f8a1770ba4119457d8f3642ea00cc57d0032084a79ec79b06ae45b482e41698a7a05a266bc51119ad0e6604883989e631b549334f0b9e623c2c2568f3c8fe303743f853e1a5423f2c0898e32a7bf15dc2c085eb18554d5e2fb9356a7bb0c4c0ab53db945e2bf657e8a3ea7b307ec8d953d784061e841878390a7ab14442868bdaa7a71c9498f8498a7a31d1439c8786a79f4ce424c435986b242fa0e2c6c903890fd63c885d90a220fd29e6c1f30a7e1f8a9dac53d0a8e150c50e4a79948629e48bf8d9a8c2318443098786a0ef49c483b438fa76a0e3a30bcf190b0e185c14953cb8e661ce427253c98e7e1d1427253c78daa4712897c6110c2e44ba9e2d15524fa4f121c3cb7f070e1e1a9e2c05905214f0e24493ab828e4eaa772c7970e21376634a84989bab1ad435d8586921324247728dd509723762772c4bb097a3b929e0c37701aa01fc0f64aa78a1e140c55353bf8b861b4c1ee53bda526)) (q (ReplayFast.packedGroup 6 0x35bc1348ebea9bf314c6ee54dd8c6618e47f1949aa9b7473493354d98ca2375465553638f3218e49b154d79c4a35841338e7ea9ab487c03154d38b1e162c73f45ab8b5616cc2d883d91c0153461b48bc2a99f356c4358e46a99b212c5da54cb89ee137aa64c6d905e131961018c64a98f1b648ab54c58be217ac37f900ea66f097499b85bd2679530e130886ca30b46147a64811898a2042a60d1491e99486624484fa8e5f46240aa472b8e5e1cac90c54bf98963f72a5ed08f237d52ee0188158a97316747fb54b78f161bdaa5ac07708c552ce348933909c519063088640a963527492cc03124b13c8e2128f22a95f167481754898efa1dbc3864fb79816403a77fcfb7291135167968d4507de3bfaa55c775295552b69968708865f187c19754ab8c461b62a54d2710171477632786b723b9529e24a83dc865f0cbc12c54a583ae07a407854a38f3219faa0ec76b2839429e89290a681bf007c06f4aa78ef22a9aa50c04d0459527ea4e927102f9343639e8d0ca93b03bc07681eca9371b643c3549986ee0a4414980491b21525e02482329b0f03648c681548dbb004c36e43e19b0e0f846675495912a100aa49c7972421520e106820f0026520a1c3c46b070d524632a83770f3a4cb43c34d91802208ca6c3cd871b220fac678548f97ae14f45e1548d8982376aa45cddb098a4212a44c72b0b0d521e22486db0b0d0f861f683e0a8ff100c2038465214d38de32a83770c7251e26a6c1e303aa056a6a0c03702a934363a387868dbb4c541ec46d98dba1b642c3432d86ee0954196947e8e0718743c346fd8dfa1c0c3c347f583824902208c7f508212e265c482fd177d342e0eb81e901f134263b987850cfd0f8e68483e31c6e342a1f1c3e307ca34320cdc19b199e35341f38d408e174cb43854925812e024c49242a38dd216341514c9f9946327aa42c799258e1d4aa41c577046542ee2e290baa337023c4fa42ed842e313c8cd82ed0c22161aa40d3610aa151fe7af81eca8fb1e5c3a9416d846605b40a281eca89f07740ea81ba98af12ec62b85c9108e0034a27547b9dd211ca9c8d39100b14e9e0fd8f908ec718e43cc93a70e661d8aa2fcc550dce517c41f5479a65a403aa3bc79b071d51d639f8690a8e7118c2394f858dce12e47c28c54a8e31a442c34ccd8b8a1c4a342c79d199a1a12995c79d0e4e18e499687870cea194499547638022161a278d2670e1e167c99644ef821600820e4c887110621cc43d84ef09e21d8c0e48520a8df3f8c3a847d39ebe1f4aa36c1790a6551ae823875ea8d31db43be86829903399c6b58eb71d6a32047534ae795ce068aa33d19b055d519630e84228a5b14b40f04f038e4a05f25b3c3731e061e1a573c51116cd1d7e3af8aeb0a122b9a0bbc17702e60082a31c70d0d9e0abaa30c50716b5517e44e8566820f041c07a517b8c964b123e4c2ff04321f2269cc6c50eda45ec669465986261b543cb91c51dca1c342f785f51baa403c32c8d38a8bb080406881eca8b70c9c7e55459a2f202ca867c787092a30d2810c44d214d0136026804903d911f62c684c508f93d9e08b86a1248537ce2c68f669bdf1654867488d898a223481094069bd300240ce81ec9bcb13647a44ddb9bd237946f784bf1bb5379625384a91bc937a66f48df2870f19543d08371040a405c65880d1213e0e1c0f687a705ce3f1c9ecc73b00210e1e8938cb1202e19543d08371065a01f41c384ed04ba432437f9342986701f40f64a4d94d629340d1830114a1125624a8c328bcf12542f35315892a4c5261cc49518714e9e24a93a6a68312549a053c1892a4f0283bc49520ed184624a8610a79f12549e753d1892a4f629a6c49527a10e1e24a83868cbb125432e4331892a0cc2280c4950a0130a624a8c288f4f12543d35271892a49c299cc49526711a4624a8690a42312549a64009892a0022625c49518951c4e24a8712a33712548cd51b3892a46ca7dec4951f79044624a81109f6b12547da48d1892a234283ec49520f93ebe24a8faea0171254805500f892a403a7b9c4951ee519d624a86749f6f12547db4687892a1a1a3c3c4950f0d07b624a81ec954f2a9c5514b7986ca05c42a68b78906307c41a68831242132b624a9339195900160078005013548be91783a89f0308647c043c787ce16341e34c178b0215ec2fd4b678a122d9a347c507182d0a9634782a4a8af0ffc2dd85f8a8ab15ec2fc54538a12068a64cc595193151462ca9080a89f1efca10528f84ea4092664c5810d85011e6648046892b1254947544d802608c2a25c5bb07b951262de85fa892b43b424a4121805e0482358c6b1288f15cc80954458bb217744d143af8b1e00bc1d7481190223e0aa21c9e70a7e2e72a20c51b0ab550fe4448149286d3b8e14c90a2980b3b8c4fa4a13942615146024a13942614ec507543d8b421902844c50f211134e618986d5264a1c442de823102b23b5c7e245578cbe155c1bb8d3884d71e64135523399a2313245dc68d0b22182c35888bb1f3203ec919543b81ae036c8c643a78dce0fb41d38f85908620fc456889d1f094d9e2329366a87310dc73f51378da61c32837c1fb226e04c4837543783ee039aa1ac7910cd5483e2a58420970338cc21147cf83ee030c3c8864b10d2217c5c0880f0f9e220c457901f051203a407392310ac6) (ReplayFast.packedGroup 6 0x1f4342436b8c721e648568fe3089107f684f879921b2432410b8c4f0f3218e431987630e1503fe8a792608117521c3c3407da6f6022c10b8c4f00fa1e8480b830f070e1704117904f27b219fa03ec20100be00d49bd846b146211a40458217189e0bdc51781f90802449c32a80d101fe1e9c33b807d298a28fc9a18d39266d03fe02f803526f611a423584010caa1e640458217189e432407f912f224e022c0fe8e1c81ff08a4a6e40cb8f3a4f7a04ac217189e22e40264011842e313c86b9145283a0042045c2f7006a017c84f84ed1a96405c187901d144e23b44778a29147e0cfc1ab8a2b13120dbc51686c902c214c4234846b146a28cc51880cb0c9a151c3c6851103e632f44288c430fc60dac2e885d7011602541e080ff0e321c6c868453180be00d480e8989202e0d5c516833f1a9628fc514820123de28d432681610d92017c01a90c10f1a33a44118a3714764e2c2a4853089db427c01a805f26f611a4235840189da0bdc5178401146113b617b83131456289c5148a2f146a28c4519879503f2032c32688631efa28e44c48065077a310c29e8543147644c451b4401a34a28fa13cd1891a1641b42f086808423050c6ca4107820e28c20d0d32d263d055e8668201009a517411840ef8f321d5a01ac035040252e405cd0df228d00d610080ef006a02e486f8156817308040d091270caa03448ac8ff7188a00cc05c41a1845e0844116403581de085c62781a102820ba401a91270caa0344a2e915921824e9433c8f4f04f100d607781a105d205049eb82f710b2017c668803528d64b64526403581de085c627846b20da3fbc01a840083430bdc42c81a101a243041c38316817313b405c41fd8caa449c0fe8ccd04f106860778895042e313c10091ef00be08bca50822d0aee22e4651801308d63dac0d090171dcd03be42c820100be4cbc23586dd19621d7c07791cd1e8a34f472b46dd8402437c60986dc949b212c56b46dda65e2934338805f0f0a1ddc3b7846b1eae427c10091ef0dba2b945588acd15c608647c08e0f084e37fa526ca4d21be46d61008c1382820552526c859149a3f1c18b4a4da1be0804839914690b3216452685eb219a3ea442c8a4d0bd6433410b8c4f04020c4c0aa9331019e013492c9158949b21643ce8a4d01de432454740efa0e603ba526c8590626293459fc6550b812936189879d0cfe293442c912701a244bc8ac8c1303fa1b4438941fd846607f48da4a4d90b20c4c526846b112a0bdc5fd820123de017c59f8ee7a59a3b9a42cc79d10b21e14a5294b9267921664369325213e2fec3ce820123de017c997846b29aa4dcc42c87770db9216699e867f01df32dc0778858a9ab2fec3ce82f7041e168c98486dd1dcf3b9c56b54c3a65a52b43998786a9770c249808ae0a89b0cac1565373959a2ac49b98ad6a6f301fc20e533da0e619fa99bc71304b94cbe340907301e946ce1958c288dbb3d5c10686dd2599041e0838680949b1e749bc91270caa4cbc89790d91eb2293499b44ed8aee15e499e8631236609720fec1fd224e034484f933d0c6246cc2764107820e4b42894c78d0d5244a484453b58d22479a980c3050616068a773cab1159a2b9487082191dcd49fe39287869fe71ddc3ab4ee79fe63aba3afcfe90ebd34f669e8ae105fe2b420a9c593260218aa07bc153285a03da5a7cb4f1dcd49a610b822f24bb313c0084ac3a8a62b0a773cee7211948ce35d908c9fa348cc7e8503f9f82055202fc05f04c2450a79cd03f1e71492e0ed80830289267e29e8547133d27461a1834f13a105ce19d817328ce0cda4f0c01f24a51786203803593c200d42f04a13a76a284a90cd11b132e150c4cd511b8a8a49a25f5cbeb0a122fc2280c501268a161a0a3c147243112462488e32917b359c73a8ea51b8e38fc45e8e9e949b4cb45b3407594d6293202fc05f00ea1a02867cdd50ea5424601880089f83013c0a183dc9c031db492e4a8f841e08342bb944c8f7b52ec88d407584c252e403a45e1840230fca54447d94ee2a3c7e08a4680eb03d402fc07521e2017a1ecc20f0b4e1c2202fc261204a01d4371846b08d2098433180e11eae530c848820f041a15dc2c485a70026008c01b823307b2427c83093a32012401496785ab0bc222843de884500be08ec6ff8e0108fa36c2848d4c304c23d5c96543e38f3a19fc32794d887c34af453b42118aee08420cdc3e107c6099c0cd4ff9841e08342bc8015083d3d3e19987869e873f4471a8c4c967f08bc93f822c949b29340d1830b167d388e53a8a85132a331e2a38368840b45cc5da407584c2409403a416f87e234920b6ce6b1a2608ec6fe407580ea449ca618d09261247341308f5708d611a433180e119464024802816d0f423f1c10290cf0c9e194407892cd041a033c9d88023046216ac96794d300ba53543df823b108e37fc7018cc71c1d05b61308f57200a534c8048cb701c205b4107820d0aee15ec009801700460f6411892cd259e0bd42d582b106320174a6a87b504763e646a88df72496383a0b6ccb704c2083418b80ef806e424203ad4c31a1209847118ff9006603bc0768075082215dc2bc825d0172432484f816f1e9e05b2711c261041e15e470e4d599e86388c6ac54e98b721b82a73cef9293d096699e8258a9cb31e461283f11919538e3cc8752a9c3))) (q (q (ReplayFast.packedGroup 6 0x8b4668822f02964d126cbc64b22212ef62dd85fa821f043c15845d19e8e377c25b93f28a3f2efc2ed8bbc885b174428f842c9a730da456d446190f611822dfcce90b7e2e5a39fc73f0e6634e228fc4331b2d11860b1851e83a7076c0e9445d88ba118432b85289db305e429b4ddb986e325c4118c6e9a8339947528e3f1c4e1eac75144c38efa52aa255cdbf1cde0afc71d44019b8e0b1c752410f821e100204ac0951bb6130c2554aeb8daa1c222efc5df1a812ba65188aeb0bb62ba2746c41f1af514b6381841a806b14b401a4e699b9e3b0415f8e44950b138c27293890a4a4a9a22bca8508ae2a5c2ec8a989cc31c0c2104e379b7a397415f8e389c3b47d46e24d659aca3584a1c8e7a9acb359421884331ae1359675d84351ad932fe65f8d649c27186430e900b1bc537963cd927e9b434eec27247038c321c0a61dd465187648426c5cdc31d1a0b1c7304afd95fa00bc0168d4e885b362c2168ef29afb1cdc9834d53a42236426a5c6bd0e1d350e97f8f19172d19b60858fd88b3f1e5c2cf87088a0319b42804ae39aa621ac70945df8bbe2b8c5f34d4195c62a0269ec7970ea934e61ba949a99e7007c82d4cbf997e46e46b84ce9a5fe4ab265fc427197d333693e841f083a1cb437e45278a4e1e1a65fc42f1ac132f673c8d6b086a3ad2659c54d037d2ac61278ab099633ba482287f0993b15fc2bc85fa8ab3156471d4c579cce09a46b54c458b025152609c4a71e690a9e97a82a697134c5c5c48e79097e3ac25cbc79729852e2625c84b51cf52e160eb81b6944b511451285df13412dae8e492bf1cb21b9c72e4b679e320a5257ecd6100563702542ca8517e2176c5f74ae5a32a43fa571c5dd0bb22a0a320ca150bb6285a2cfc59f0e7e1902566ce751c7e3a944118dc6956f302454885db180d2ac61148586949b33442e38cde9477399c75b82c71b9528e67408e99085235ca0f5c58f03d60eb251ad1612399074e0e981b693a30fbc62b48ef87e23e12476c3ed28bd235e3ce8b668cb30dd432c48c1869e454245dc53f270122360a092568f570af445d44af895e1eaa37ac7210de91b7621a86dc90c72adc1a589d090b318cc71b48518ca24772411c02f11191e9e7e98f948ee3160c9224585806e161234fc69f2899104613a84108ec70ddca2e475f8f1a42220dcd27503710c9e193857b04e615e494b825c8e37085c92e470b805239a237ac77527a51b7630588c08d1f1e2c885468583ee4a72314c5472331178611e8b848a1707ec28545d79cea3a3c2148d6688d73fec79641538c16054a153c45b141d055e017922e81ff4edc5e540cd9d6a39e471487f91ad5004607f80cd214603fc1ba801102ae02b4055814104021e6431e82a70d024c2433f815501da52746f48c9d021218a4a4f8fc906b61a12153c0110c7a080407f8141019a1784153846b0bda175a2f0c0110c7a1e6410080ff0282055c05580ad06ea15dc2cc8fc90d1e03b42f0949c8d1f004431e820101fe05042ebcb450bad1a166f287568c533be42a484d30a5d17860aa810929ce37a22ebc0cd01fe51a491a4145828a0bc20abc0110c7a055a276d17916d5055e65180ff06ea32dc27680cd239a4c2417a81570aee160483e45d19e3e36842148efc89db033407f80f5196e11ac2ce82a7a97a17f2089c113054e0c1c9808a98854f29dc1848bca822729549808b54819b03fc00884ed019a044c05582130b4e3f22089c0ff028213b400880cd054e08048ac8d41238503360a08375019a02ac089949c8b0b318c2bd8212819b08040a09159019e03340aa80370b09044e0898f25042513b607f8201028213b400844ab8956523478445319ace39d421a8ea289e3006c11844eda2be042c0aa44df91ae3cfa234c35b1f964faa224cb8905f22e5a13ccf890c5103fe0088279014a03fc10087bc8803044c0f643d5992610d461743878f3a1c32176c63509e109e665b80ff1f51089e0a190470f0214020fecd2707de3a020b4cd7d0345041e9ea8bbf0a1e2eda07fc011184203fc083831702234bf43828e1a81ff43ec07f4107802218f461087990cfe4c2418b864f0ca2433a07fc011294a03d4610831701fe19cca6240ff802218f461083e3062d03ce0688cf3084e33e2068c4350852350a04ad085291642646ed407d89be04443b8405f97ea1434288868e806b04449e74011806a017c03e8cb1145e03cc3ca80ff15fa05041ba805f00fa32c401a8a2f03f208043ce93250daa428c9908a31002211a451a8e3500ca28e43f58a27224e0344113945d22b23ef48384011812a004432a82291f4e3d6417640ff806a017c03e8cb1145e03cc51582f9145103ce08385cb01fe01f4658803500be28bc51f878f0f3203cc234846b0ce619dc51a8a33146214440fc8cb3256e334c19f88870d8a1d9c46287130dea28b43518169284a28ea079c03501fe017c51f807d020e172c1008fe9218245748a78a39019a03cc284918d131228a48948a36820f03fc03e8cb1006a017c5178a3f020e11ac8d28a30820f017c01a8279020d03fe100807d006a017c0fe85f7146203fc2348fe9147232fc1ea85071db503fe02f803503fa17dc100807d070e03fc0328cbf1db10e1e10091ee83fb01f4658803500be28bc3ca81f9070e11a42358a35146207f451387eb14720f063698ee4870f) (ReplayFast.packedGroup 6 0x1dc67748e351e5e4c4c147473f9e5e160466f469da4de0b1c51c465d895639bc6df90b91cbd18fe0f98a8c8baf39ac6898e5f1dce37f22e0c54f284510062008e648b7f4bdc6b344ed8f66318222ac1dd03aa06da216c40708aa100a1e5d0a505250e7681b87810d390a9e8e1915883c70a3c0ea81e301aa361a0d0c2a7034218fc0ae863705ee084c18b8013002e1e5ca568ce9265a476c81987490e661bf41ce921d0cba38cc1cd934f1df611b42eb8b1e834318fc153863703420c5a153c6370c7e1b641ba82f702ba0a9c98f8bff25fe16fc5cb8d4304261d24399934f0806313400a942313c211b458f841f0a5e10b2153c63f02ba09f431b8213002600540a0903309da055482481d504021dc42e0814d054e101c5fa8e9c854f1b641ba847707960e6c7d6934d0e7e0b7c15345c185ee3ba42e08293051e504420382e11e8637ac5fa8d9e8ee318fc0ae827d206641241098013002a005c31b86d906ea0bdc9e493cb0f0e3b546808ba30ee2223276ac63f0b823c64a0890af080e175c6f5cbeb29991706774939f221a51ea116c3bd18290126668822d0b8201242314a798ac60da453c4d55983e118a449c64b1125307e06b9430974f2d544fa8347174d2fbe098942293d70d044f543cb879611da549c50915252c7e3128bb517de2c7c0fc8dea97474b2418b4ba197422e8c3668c1e9a8f351c91349e18926416c4f08f8e8a5314a46aa4df5833e05525ded4070b2a42da0d4c5971779067e0d4819f03d9128e2518b2092d725c4494834512d536de4ae8b59160e2df40fa8dea9827150c29d8bc6940b287c4fc892927ea286225fc01d2491128e5fb8bb7140a192c979449f893e128a254c9d90a8e2dba24fc49f182612fc2544c13893e304c7884d05a6a23dec18b469d828613f43b68d048a03085c44a8c4f09fe1db42804337a21e259c19b44a39e16128c78a84a11e6d0cde19b83350d3a36da6f5c64b222537862ed86669a57212c53d43cb880e0f2c2014d058eea1df404543cb879611ca675cf55055e04f40aa40e581220392619c967188e3f2a5cdc7750efa1e040454a4f8c2a4d7a254c4a91e0118d6592897b173230246038809152110b67838551085918ae79293da8bc7178c31542ed845e1c6c3938217189e08bc11694a10e36006c00e8f0284df293c4c6834514a1054e31a8b9b04de0bb40a94b4196821a02256cdf51e0a37ac2568de0973f18cc9954b9b84de3ea431ac26f0f3a17ac79a81530cde18d48b093990e1a477c348463b8e5214da137c26f1e6a056409781530c76084a5a1cb9b16860c1c17c8b9e97372d0c5c682fd17b52d069fb846e95b311948114a8d83ee248a476c8ed06d22b62476c3691a5509be137815318ca2d0479a426f84de30cc33181591cae39646888e4d11da437472e426f9e6a30cc632826f19d633dc5468b9b168318d431d8b4100e92e6e63291cd1a0a3d1421a8b9a84df00441378152994b1e549e646ef8f1a32943c686ee9687068c5ac830116853a367f187529bf707ec05387bc986721b431e815280a73d7c0294b418db23d124bcd2c71c35136e2a284da889311244bc4ad180f230ca4bcc1a316820c045a949439eb22b440d18303156902c693880b0924b25e449289429aaf42343414cef8da233ba6aac45103d934ae8cd896e9a53355c4cb808f1269333e03894b4948b10d45224c419ba236e41338d4e94cb1dd48b34a45805a467a2f1cf89075511f60f1924a843f26b4048894083d71234620415398ca07ac7a391cd24ce087c0a993a519a2333c5298e5683d731940f58f47239a499c10f93a51ff507ae0ac8f47239a499c10f8153274a34a4331814b19a22fd47268d111cb2393c24e80290b6243745b581ea843f054c7a38f35080e100c2328cd1112a19546a6914b214d054e7a391cd24ce31947a2807502a635347a68f47239a3d149718cf70cc629145328e4d1a2237ec72c821f1aaa00a402190550bc5054e7a391cd1e8a319493380751cae3d1c67b868108ca0f7c6a68f4d18ca05648e6926700223cd41308d2b154e1274098815302ba15dc2bc8ef3003645a474641538cc611f412181529a573d1c6a691cd02b240ac6849037274e04346958037026934ae8e69037261213342698fa28d731ae436085869337266c53d911b06d134a66958ed507e634a2695c3ed07de34aa836ca77132e2a5429f83689c4349c405941539cb639340a98e20a02f19545724f47a1da0562546cd15046e37fa53ac03321d509e62c982790759294e7a38a7514a60c1c5464ffb80ea32a45738a8906120c149468f469fef1c3c7f7cf6d02b13f662ee8b009f7b3ef404b809312513ef6507808f12f510962128e96873b050c04585010efa4dac1ce4fa9a77a05627cac54518d53e160a18c4d268a08ca7c0ca930a062a427b5c01108dd3d6651f8a2b05fa28a27a7c3d100a52966a298a589e8f4c045df830916a53cd686f81589e4b4c04a5d8ab895a30c2417d8ad09e3f036c8a24f099896161a6abc0970126246a677c6d307b533ae6778ceb047a08dc6ab4efd8b7a4a6a779c403080e11941ee487790ee144a76fce7f1cbe09a46b04d81805201726aac58f0b263b7a677cd8119de08ec6aa46b399a20ffa356c6b30ad61ab2773c5b317e53b6e37d900e9bbf3dec44a84f909f61714318414b9952)) (q (ReplayFast.packedGroup 6 0x51845a945df9096147e2ef851e8d6728fc37c8a3087870f0c92645298ef61d4a22ecc2701a6117429484628907288c24142e3980a151c3d542a9910e222446288b30e9e1bc20d9ce7f1d86391c4118dd082fb3a047128e3d092239fa0a6ccad1e161e6477c814d1e2a0e143a98751099a04ac359922302a206cc682831705ca343487682e108060e6c171801b092a0aa40be46b3829a1e646568f0b029e3c5418b90ed0d6532b60a68979a7f2437a476d39726f23e42359c97921923f421c2d2c726110536785814d11da1e6427186810d063e9c2f685f30c9e1acc88b83850c7523b62fb925e870b3c2c3d0814d0d023d942f68203207e0ffa0a6c14d09ca153c05b8f0b0f323be429c84e3070a119417b8cad23e249e47b381c10dbe313429683fb197e23b4792906c995b3c2c23282f710da02dc3cc8d09261247343a9852d067e32fc4768db31a790e160a68f0b0f423be478385ed0be63a341c290cb19593c1e3d0837126123f1c3a983851e0d32b627187a106e23cdc3398cac9e6f3f1c1068013073525e68e6947f05e9126e626849a829b138c78587991df225e478a814d0ce60fec18b91db2966313424d801721d5053678a84e31f923f2c3cc91cd21920c5c5d1814d28fd3cbe11d8ec092f33c2c7e1836112f23f1a78ac5f71e292dc65b881a2948b182c5224f259e0235ba78ad1cd240134ce6838d131a4e12446874cf19a7634cc2178cf09df739d477d8e9c8feb31343fa4f1186d22d626d9cd4f1ae60afc6ad44a38946519a6a4ce111b620afc6fc44599b9a390c15f8ebc86534404a4b829085c71e141718d490652125422c8d3099fb280428489fa895b33f46d984ac9e172e148a14f078806055498a84531f813c1693b91869e0708ec7034f0199da08ec6a84efb8976371a779c77d05253b9e86e81589dab1bb450d4ed38bda171c2014b858c7a2e12738c1fb286534f63ec8b54995b45246564cf3825233ca5cdd44b07fd1eae29e89fc87432e6c1d0476b847234f236dc27320c1152e3b58e70892309943d5417582ea12421e7c6db079d07ae2a581ea9bcb0dc46f2428d8c360a3274fc79127d93a160f790f29bd300c46f447e980ee418a1cac3950fd139c63bb91b29c731e5c8674e35a6c61a02609cc13291d2e7e1b98b9e9bd714fc555447d9da62b7a178c47d05e1370e4d689bb0b6a24724a2c09112890e9e2c684b9074d36f681984032196529a5c2cb85228536de0478abc9b6b024c490428d851a415a6aac1d3218534f63748df299e7085c6278fae99bb4e4c41e4b9b8eda2e6a5f7c54f17dd32de0fb895899670fec2314b85970a49ec0ac43998a8e0e625b9d457080d288e2a3853d144513e65b984f8994743940ac4c9f806e002260bce4b1cba0af471c4b7396e6374c1608e6e96e70b0c1628dbe89f3392c72e82c71b790f3e1e784f893bb27745b94b718a122dc24eec53d0a8e27725fcc28b22892fde11d8db08db31b6423b4b85a0520252446c9a30a122672024c8950fe201221f5ccfb1b9e0fac6e14771a2920a4a3b1c3f70e8b355423947399efe35ba36cc3f728e5197673586e71cdd18ee36c83168c6f005c2cbd2430b024922251c373055505e60bc863a892709346f543e99cfa373c7608c991c8906a65fb85db17f1025604a83d703524b2c04a41a9812a0f7c0d441a18342480a1ebce8507ae0fbc99f43d79a2a0fa473841e189ba078424d41a19dd2068216fd29501b203741eb41a18ee238d42bb8cdc822f0f348c64095a616068408b809506ca02b48768c9e812b09fc08b94a50342165c31282f7012a17fc96a94490e0a1bfc9d6934d171243b416f84a2812b045c07a8ca3196e529431b81a10b2e119c04a86ff0bde403c3b18660812b03d42338ca3196e52942cb90c71bda31142dc8e17269a43b416f809524a633cc6a34095a22a025216fc4e527924f2ca5f409585ee284c24982df0d86025216fc2df29a1078695284e4822f19741b281a10b2e078423b85ff0352305ca2486e30e0a1c1c7418e051cea346c74e8ea5275e36d40148c55177a20f4345868d04423a6c71f8fab022e4e7234ec1b123b5078632e836502fe0684876827f04ee32cc22a81bf0b821ce43a281e1111a0a3c876874925ba14e431282f729a243ac6db80151e0e1a72446c6ff0e9243b485e934d111a197c566d145002643aa446c47307fe3ff456641e18b2e431c6f685b9189607845c2465d8cba0d6c0d090ed04ee40cc824405380a6008232ec1a10b2e19742ff92d50bf611dc38386ff18fe312c9a687251d3e284c87693ca8cbb06844468fd30e0a1894876827d21d634f400b85390cb21c1437185cb05ee0aac8ed865d201627c4321919906d2441c491488d8b2e412c8638c45062e16e4446801704253a9e5098e9e9bd742941474dd79c0a3a8411d8d1a9b3f07cc2b24bf58ee233420d0d30b03411576a1f855c8d3b1a745fa4d87802a084a6a1c78d0de5292e54c8f77149533a6057943281bf3f1400480df0269337e6eb855a97eb357c72f84291cc52d26774924f0fe1129e2e8930f1d4e129c73c41a184ee068258fcc090a12300a546c0a7015e07ec8bc943294f34b9453c4a3996922d4c1a289d4834309fc0d04a09960e0d045894991868226424f0cb5917520d1c4fc47b38a7a151c50446d98db22e8a39fca4d0e7d) (ReplayFast.packedGroup 6 0x143c4db89b5206e411c24283bd1372310c154c53d136107165fb89bb0f42002448e8203055214e42a1853d136a26e43928ae3038a19548c3949917da0d5c82290010a5e142424289b695c70aa429e89b90a8626d45fb89bb001224740fb878d1fc20c3c4db91cb0a122fb42b241c5934a269c004891d03ee26243c686e313520bb40e2821915c626dc28491a324192b8e4d489a7001202dc2438485213a1cc485689ab055a0a6c5714bf7801224740fb89890bb60aa44d385390a8614f418489b51372329c39289b7090a3f848b787310a6614bc6ef89a90efa0774822904d052e2692154c78d001224740fb8563111222cc4c482a91bc226ec5f691908553461c31289a706121e34004891d03ee158c44488b3110620843cd833f06ae2fdc4d589bb0bb61a3c154866b194e26cc35186a90ece26dc4da92a91df226bc4dc8f2722ee26a25fbc78d03ee158c5f6c8831042221c40c89a706ae26ac19f8c6527ae262417b89a924d645dc36482d9136e26e4818821704321c944da89a50a9212146608532974b1e447d84b9b9736101a565cd9307de33e2544c3fb24c129e63058248888700b422191a094734464a0d472f8e5e3cea46fc76f1fe522e61b09476906317d4991472f8e5e419478747559e523cb23a9c6731ee64ed2397c4330862369a370c5bb07f64e5227ecf7b09fa3bcc90146998e0e19ec2ff45c3801202ca2cdc65304d515663c382e5268114de15f8c9489ef09dc8a144ad8c7a0252233c2e9045d064e0f780910325115e67f8e7e8857156473743e19d02349c1f88ec087b71e341ed416f82de39fa153c039054d0f766b984351d010f6e3c88b00876f1d9c66942a78b360ee2100c42b1de903b626483ba819f1b4c5ff40ab804a00ac67d40a58b66088a051c4f70b861a64370400981da029400480cf040202ac3bd8773014604a47a487548403002405280ab035e5292084cc4523cd03e68b98b5481ef3e041f040ed8012033c056929881734bb425694d081570024051820101da02ac097812901ea50b407c40ab81da02ac05c40ed8012028c10080a501ee50b407640f7a5d602ae00480a3040202ac07b814f025e04a407a80f9a38637a207bc0ab07b903b60768de8819f02940048129025e0a9a05cc009040203da055c0a5029e0024094812f015652c415340ab801202b415340a5801208040aa9149285a4562004c0b91a16115c06780090b3602e4051820101f24d948a44009817208041db80cf0172028c100801108ce32741ed80a5015650cc09a8009021a04249d893610aa23a9a233cc2101720ffc06780b9040203e46c1914f22be4524a25810d1a09033e067845787b6028c91d80b907bb080439743db817203d2067c0b90402033c1dbd18902b5033e1ee80b901ea02ac05183b725a2029410080f92292033c27788b904f630841ed43dd8172101c20280a3040203e46c1914f22924d942bb83dd11be457a1edc3db1cc907960ad870504123f7205cc201017207940ad8c3123b502e605c82011a9a0564051909125d502e681480b887b741744f540f1a62a0f6a069d2ff19d502e605c80d3204902e606982010171034e051820108ce08040788011012a0bdc05192e902ba43748768037193e15dc2c48579026a07740698d8f021a4ec461080a3002203841eb8cbf0ea62d8c5da8a0317d2115c41893070a6e2fb24f5ca39174a0d344f540f181460804078846781da02940559091286503c6233820101e2033c8a4815d21da00dc2bb840323860f7446fc10d184234123f1c043195903ce0798cf08f8737ac4d147bda11652da3d5cdcf17ee33ea3c4c60b19b906a698892e103511d4e73e8d231d124b3446f45df869a2b0228fc8a722c51176028802087a741e45284331860a0bec56542098aee33220f1c7251f1d05f62a287e281531f0c08f40a382fa04c410087ab0152028ca1941e198f253946ed417d8f5629d43d58a89041240a420384670ea60504100837524e205540ad815d0156100c8c690a904ea078c00892830af616248eb827b07a200f4a4e815f0232025417b83bd1f760f7c8788085093a0384684817d05ca1614198817b0f12078429c8a7925ae0da46ce8cfc84131d4c7dd8753028208040ad87bd002240a4544809505ee04ac3d580ab04c21d4c878814104020dd4938849d01c2309c13d827502ba475c8c6915f0b1215e401e846d1c460f4c2ef8d0902fa4abc3ac82e10b0a14e4266845d247a0c6428f8eab04121a2c7604d099cbe32b468945df8bbe3aca1e9c3d318992a263a9814106ea1eac10087bd026652a23ded1b50ea505f60be8cad1a6634923a9c7ab1a1202ac8758d09151208043d580ab014a50cc00890290f7a02546108753062d08261048d3da9a637c473e4209841232b468f8d251a32109c5f542099ce639f46ff8e250b6608225d2cba513e52b263b98ac899bb16443178f891f052b5e66e89af069a2b5a684d0250f5533761a5835113e532b66c080292435309e81492ca95d310c47914a89a1f61eaa37cd0472482134c84146b38d662ba437c8fd8838b26944c489af137a07144d447ab8f564ba228fc51f151108161028a030a7e2fb2549ca9915260f823a9d31f0eda1dd446c84d90ea5301666e88d2944716547c6458d8b1a49423d5c12b02660a9a3a7c3690e9d147e1b4851e8e9f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c70d85f30bda17dc0ff859b0b0e1a5c8758a750026074c3c0863b217a45143a98b448f03532411981528b370d941da92c71c361e6431e87570a9e17dc87343b5a1da1e041da859a8f0329d42e0459b8f0200442cd846f168a2b323c0c36502a604442aa91e70b3618f41b2801108de4c0ca71459ba1da0d942ce859b0aea11522cdc36521da194c3c0854f076a166c3f4859d0c7a1e6441485fd268616ec2318c231f9e0a023f4c63d0f324bf4088947d0ea642f40a947818ca618f43cc882906ca1d643ab94230b323f8c3f485bb289e118a0b5c1dd02d650a2399d08f02a51be635a8c2a8cfb4bf4984466f8412169ca38465b80da110a146cb7f051a1e1a326d1eb0eb6458a29ace31260d14be4a28aec89b313fc27d876d0eea14d49e744bf893a416c24f44878af615dc25f924287f31e642cc87330c6619bca3a8f08877f4554999433380220532196c16321250aa67b5846c817702ec4714297862a3cd205dc0bb1e69086616e81c5842e455205dc009123a23844d680bb137607d40e282f7258620cc3fb82a9137a0c4c14b89891352172c993823f1366085c10c915513490aa6004891d11c226b40fa80bb13760bdc961883711161e4c0e282a9136a09b44db89af1366050c1e48d9515c50a5e18989a911c2002405d891d135a07d44dd82f7258620dc3e688331032071430983bf017a07349a5931e8177262419688e1135a0714004891d0f2a184c13680bd018626cc4d28333137a26c41bb88e1135a0da429c80bb052e26e43cc87250f0e1af436888591f450cce4da82a9135e4da44db432d91c226b418289a6852f238490389ac838b0a5c0ac82f7229207144db80bb055226f41898315131226a44d689a721c220cc40c920d112e4d1c4d24297838a26dc47180bb025604cc4d38f3505ee054415489bd06260c544c489a9135a0da4870853910662064906926b112e26944d5821706ee429414b832d0d0e0ccc44042a98a12196a0e2c8e30012050c29789af055226ec0e28d9524820fe462e84d1029a3cd21fcc1c5028631343f5815502b2080c18b41c58286238c0e2815523b6056415489bb0a5e26bc10189ad05ee050c70b8009017626c405b879906d6121c33e836907f23f32243c2f707ee053435c836911a214e4a6541c59e6a238c4d3852f135e0f244d987eb137a1e340a181c5135a121c1bb878106ea0dcc4d2918b135226ac431864d200e26e2243c15111c614bc4d782a91376050c70b8487001202c44d890ad02a204cc1e883c900121be41fb814d09a6136481b81150eea51b447646f980121be41fc84d11c0240da37cc14d09b2236a0e2c7eb03890aa63f589bd0a5e26bc4718009123a30443c086df13520aa486586f91366293c1de8c1510be22bc3478988949f238c29789af0fd626f460887810dbe26a415490cb0df20024331924109a24a8a37cc487028602ec1e4943b1b2a118c9208f912472293c37c42a98f16050c004891d040626b41808369263220dc41a87cd184e26cc1e48d95055226e2613c8b3001224744b19329086e26c2608c8e3208e0ef4004891d0a5e26bc0a190351366305442f888323162b8e4dc8b5113611fae3f5852f801214bc48e49b58a22196a4b3c40b2245238e4da865b0a1e140c28689bd136e1fae4d793510da602ec3cb87a724221e1c4d381c113520dc41b989ad1356218c1b3829b1935196e3f589bb11c6196c9eb89ac8cb7238c4c492b71096220c185887b0cb626f2471c9a91312269c17d884b135a23865fd81c5937a07144d847eb8fd626f4004891d03ee3d8c4478839111222cc47188e113124dd46f085db135a304498d81c50c8a191c2c88f9b0d4a269a3f5c009123a07dc7b1888310f6198c32d89a90fd626b46e182f9134d1fae004891d03ee3d8c441882110f6196c4d48887103202ec8d8833f06ae269c4d591771372379436989b724d60bec4c4465b8daa428c18980bb292647143938725136a26ac4dc89670a7642549a889b6877f3d6c4d240bb8cb626f405d89af0a220efc4dd86531366004448e865b137a02ec4d7878d081a14be02d8988877f196c4de80bb135e190c3be92c5116e20b4004891d15c60efc2978c148cb7196c29c87eb1376194432787770ede375463386390cde52b23f5c009123a07dc05d89af0ede190c3be87eb238a26d42868c110b961c423f5c009123a07dc05d89af0c860bdc18a89ad282a262232dc009123a02ec4d786430cb626ec94385dd1311196e32d879517f626b232dc009123a194c4d980c50caa26940fb80bb135e190c3be87eb188614be67189b681771df405d89bb0c9e194429789bd1baa480205dc663017614be32d89b3001214bc48e4bf7a22620dc3e6882d198a039a05dc86d0175196e3be90150cb502ee4dd89bd0eee1dbc321877d00122474388870905ee0c545fb89ad136a07d46e183690a06444c29c853b136e18943ab89b925fe1aec823909d06ce3c6405d913497ef1df498f465b936e10fc329865f0cb6195c5fb8ae3184d2fde5fb8c27801224725fbc9bd13761e444d280c303ee26248c18bfb0aca26b42818ff5136a26a435b831329112fb6284900095c726cc32f89a50ca626ec3c586430efa07dc66b89af202a26dc284900123062622297c1f7018a14bc4d881c5135a212c18389a68a5f1e34321877d0a12) (ReplayFast.packedGroup 6 0x537c97a45e596e6167420343d990da0f62144c64b05110dd61ba86df11a116c69668d111c9a393c72c855b008a16c466145899b9616a46e08589117e211462a8cfa8b131f5438c87d50b5237046e584b90b121b9c35183ed0d5a1aac27c85710d1617923eac5a91b82372c25c8dbb0d1a163238cc3271b7216a46e08dcb097216242d18dd10dce1aac3458dc91f960c643fc90fb1a9d17966e481c11ece0b3c6d8871919f5144e273851287cf16c41f385e48f0b002423b477b8c160094642477382021a343ea46dda0523a542138e7c8a8300248b444af87de12ba0f4c009014d00d60ef803480f307a403c432d8a820cb2251c77d09451b6e232903c882f0d5c9bf40d781ae105a2a5c77b0a9518fe0fc80090c7d18660fb8e9e8bc7186465043738b26178a0b9c37302e500d60e88034816306bc05846838b323b6a2d5c009125d0dc61629450869307cc2a38097069240620e3c6bd18cd05367858682827f194c154413da0521dcc3c28fc70ca2080c4bc83710ca636f40aa8fc1027a04fc0a693d7167e1e8486491910cc64b343f781c70dba1b6c7e386530cc643ec57e9009200a4b3c03094d30b56487a36ed0fb0db64024802823b1e0212961338df6838f198c0e387ab25ae43ec36d86dd094a127425d92dd243a39da36ec6dd19da341c5228d148dbb1b7411d8f011bee29146ff41c7838e28c23f7cebf1a4a38647078dd129a608ec461905328411b766b78e2b0dba39f20a6d01d0ee61e147e386530d024734632820300221fbc81b90cb0072134c0a682a88fdf1dcc3c28fc70f424324101865306e20044865803701bd1e16985886c807300e426890d28ee749dc8c846d99a5202ec672892e8cc33534231458581d24164a1a44bf8f1a1e545df43ab80560eac42387d7097e110a26cc02b013e062c25fc00f023d124611d921288df1674a24442587e649548298ffe8677402c79a42ef860e2b1a168c89f115a16320bcc01500ee05e20f6ccd5186d068605d854715dd03662188424814f4094025c1af0062029c0ae814f02a215dc0f68de9009633cc91490b08097029c025830f062606bc0a8814f03da37a40ee815d0af6437413a827f04f641243f48c631745012e13d80a7029e00c40d7815124e209fc13a81a121ba43b4814815d0aee15e42bd81ed1eaa51640d78de903ba49c4130801d01b6012c06c8f490cc2100c20f847709b212fc6a042359c8a3afc71584911d8107b60d780a702a200c40a781311c41029e13a81ed0b0a47040f68031021609ec13a85850aea15ec15780a7028206bc0e88e20814f00c405391af19e629920f6c03121d64374387827504f6437481492cb16d6472c0d18c1714d6294c7c582ef149a100a0d0c1ed05a209fc19d91cd22ae1a0413a902902a633cc8b490d5034250248b48d4d220208d423182a8867700c487541ed84fe43b434081af0062053c0a8927122a606740989179025207b424a84eb183e100c23742d184ea09fc13d81af0062042c16890ed2612053c0a892710b0a00848d7916885a340ac13d827504fe43b4984833b2576386a0d8c009016d06be0d790dd192e0b440d886d918f10b46042922b245a1dcc6378c7518b612441688c928ee7437464b46d98972320a0d7c085245609ec0d741b180121b6486e877b0ee606c48ff46d98fde1e140f4935d0db231fa3f7c7850ee643b499e42d184fe49ca12bcc4f06e60dd41b88c6f18ea0b445308a62835f095c0ef8371035e0cf238cc23b0fde3182150c36513a5059638c82a102c9200601688008e7f1fd424b4359a1b60d941ac469ba052169c139873f080512ce25984c109763ac2259cdcb096637321acd0db03f641fc6748d54837707ec81981ba851b38f46e082bf1d01034e0fd869b02aa034c34d835910d901e603c828c81a707ec34d93dd01a62ff23d7d17312e10d6609f81fb151a0d6234dc69b17fa0c4c0fd87af19d51a6e76b812906e62ff47a982af291216042bd869b201d1ffe7a994628fd71854a1e417782ee412201ec00b007a091c14182308fa740a42ce87328f3f1af42a784e088cf1dd43b6871b08cd128e3b682e509450c463cf83111b310efe43088cc86ef2e9c1bb89ed0682275a1bbc345069a2d2a16fc377077e0b7c99c8dde8f0313146f7475b95123ba48a247338e6617fa3a2c525249d1a7625d83ef024117063b687a117450d4e3ff882b06a5166e75f8d25180a3a2a294c06d18ee1d6c8d043b58806113420341ff970a0d940ff85a50a5217048f9859b0769170629485c109d514a67b681fe833f1d640cf8f510a5107fe1b2930d09d507ae7c994a283cb029c674416b801211ca096ccb31f3d02b65c28781014e02bc056902903fe0d943f5859902d606c40d388df03d6378c2ff85f90b7604b40f284d30aa62dcc7e7874483cb1e040b581a703fe02bc3f580a703c904b6096810883d71af40f2cf5f03c905ae3c080af0fd6029c0b587050fa505ae1b281ff20521e0405680af0fd61a742cc80a71bc617fc6f685f9210e17b42dd906916e611cc0b591fb037600840ea84631f9e1c940f581088d3b1a7456447eb86ca1e0405787590362029c73847e98eda4fa23c0c36521da35522f6c7410e6a1a44784459ba0d230fa1dac0af077507fe1b287990c7a0ed496387570a9e13ac87687990c7a0d941da92c70eae)) (q (ReplayFast.packedGroup 6 0x9de01585a70aea3c0486d826123ae005c8149039046e234c42387c70fae0fc42c7823b0472382c3a4874d271e05b465f84d8847310cc0c683aa846f08dc3d584bb25ad08de86e852f09724b5a103c23d046e38320decf031d5500ae8148d150056349c86e87ab037a12ec68f41bd9a46340c11c8cf7037a063c69241bd9a4600ac69391d700663c0486d826121ba1eac8148d150b1e10d446a8841114e06f40b6827322c6341a0ded0291a2a235442387c70fae10d486d826109b100ae69190291a2a1a8c2b487ab098a0e5400b80331e0200ac692843511aa06f442085730d121a3434588a71a1e347415883190ff2341ca2d816d012b09a4809402b835e348c35185690f560e540198f01002e0054681823919ee40a468a84c50b1e450c93b8261012a09dc0b68d07058e062c015806b1a1e200425184290866346c68c8d210cf219c429341bd9a461a8c2b487ab072a00cc7808d0320523454262858f072616cc103843511aa20f4421884101f606f43f688ad114e341c3048d190ad6411410783190a6e343c193816d058e1fba2b5c2610ad90e566818d23205234542628207042608342bc85a304c234942b58ced04ea341c3058789084e10c468d8d191a4247dc4308d1d1a2e1a2c1ca456b9a06348c10985a31a4a083413090291a2a13141c985b3086a235441e8843108222b4453856b037a341c2b6c27302da0b1c358456b841a084c2d18d252052345421a88d51082229c13094468ad3348c8148d150a5e437c93d826121fa34940f48f01086a235442088a7288e348c8148d15005a4b2c96b86e7177914be6938f2f1c2109466fc8d0f0476391210ac02104a20852243c487042512463738dd287ab002449243bf95ae2aec5a9834f13a907ae31e81ea872f3ef429780ba866b0dbc44942eb84960cd40ee83be8547098479a4257818650da122ca5514ee0bdc17c8f4514cd07b61ae8a4714ee2a5c519833f14de09143ef882f1fe2407c0f0c0091269077e32a8cae827f04fc23b41d78026006ca1941b9872e01b43d441b78b523d2a0d7d0290ad615a462781af18e208e42e58c7903ae077c04294e5184a0784a208c970372482486e81b704ad078663c802d035e31c42b4858f189e0a8c3b58c6f114247c4911884503da0eb20d7c009092231e417581af1e160f520d7c5690b9602140d780b7253248ac0bf81e085d70bac2568c7907aa1246627856918f2163c2e594e5184a010c248456b85d630ba0dccc79256206e41ea4569a3b643b4646449b8b1e2d821aac00912ad0bae0d791da85bf1fac62f92528387485404d8069050d06ce374823d248d063e81484ad228506061f98eb48237475c00b92a081a315d4140404b8012012a054c009126102661f994208113002449d403d807a40a473f403d9a4a034481490ed007a022404c8eb507de06ca04cd0ed23b603444368a7520521674351870501320d84056874d0e861cdc31d8317297e0dd475a8d6519fa285c508886f13ad0266382886d14ea40a42ce8281013218ec5d1831721ce094c31082eb187e39b465f837681331c1487691db10da43ac00a8a750502026407e85c12169026646f88d917461f2c45c8f3d2339022604490ed23b6046c43690eb002e29d4814859d013209847618eb503020d541f784bb1aca39b4a0f88470fae1f1c26c4099a1d6005c044811b01a221b4130801314ea40a426285951d6a0fbc25783ab1d5a3a8c65f8d650a4a070435086e10935022653a8d70807b046c06890eb002629d481490ed0b7a4cc49329145059e00f46d38acb1af212ec41181010b9236bc2b58fdd1026195415d8d85266a1dc201ed0eb00264994011886d04c2034408d803d01323b24814881114ea11ac044828101521d6c0e1882281330fbc25d8098815329d4814872f0e9a3cfa044c03d21d6004c9989145023603444368261004640a4876859d17f22ac4044818f01330b7c02e800b001a02a404c42df8f761ee47ba87c126b2047a0c7c3df0386351444f869905bd02260c78cfe807b40a443690eb0026008c068811b102249942de839304c229d404485971d6a12ec40b85c9023e15a42b687d10f463e64022803d1c5a3a2c75191f9197d205e0808e46902309842cb8eb5097620ec42387d70f8e1e0e644811e8b2f0fbc75a418f8d2a205a08dd0ed1ba103f62ce87050b2d03468768dd121d6004c53a90291d6a03f408d818f19f234ec15f8101193220440e18d450dc203420c7c2bf020223747ba884318aa39fa08dc18f0235165e3c18de30bd9046e53a811b1cd9063e4368a75067e3dc40c68ec30e9a3aea07ec0fd1c8e43b48ed90eb002e21b453a859d031e3b0c1aac35b2541063e0c781811dda062c6d7418189461a5c3a087350f0e4234a5f40fd94ea03f408dc18b1ae103f67368e471d6a34948758013002e165c99a886d004629d48148f71115e060417b81ef01c6024473f8c911c5a383c7c18393008620f49b880fd0236040c0e78ead106e3f2c1bd835516a922be25e8e7f1c1e0fbc2ca87e28fab13143ea489f87be17ec2dd81c290c708ec6f94861889a3f522b0c5090ac1216621a87ee90571b9c720418f9056063c0c58daa905736140c68eea8fdf09a4358c5910d6104963738e0c8057062c01581010d1a0c6c80881248fab1a3451194068e333b043468e448d5b) (ReplayFast.packedGroup 6 0x142e586ff0e0e1cac9448643057905c65248021166a001c5fd8b190f2605c4002821719a2052c16d8b310012253c0038bfb163207d41c18e4f1cae20cc27488191caa225c24b841282e300244a7800717f62c640fa8021043605c45c28b3507be172c1fd83fd05b64a2c9448d111cb6393c726864700aa015c1e285931f410b6e1828b06843705c45c28007043617bc2fa82db16320d0c7a34413a1462c321a1c00705ee1c1437f83690a721ac216dc171000e089618a937c843729242028cd1000905c60b8800710da09420b8c0070eea1df40d580070eea1e5c11a8a4901d749a40024021800e17dc97f80211c69036e31c86330c21008600385f70012253c2328b25165e031409e8b190f2a00845598b8507c500860038009129e45f44608343138e034c5894007800e008458c40bf9e96100a003c009129e07d405f80070ed62cdc87088370f9a2c941b4884b0a8e14f42848799138e2ccc598817119c242742c490ad017a20a4a008ab2817f2cdc010875b1631008609e8007966e008458c875b164a2cd40108b190012253c98c8835116620dc42e87cd01b62acc0fa876b07be2cdc07580930c4e08943b4864501ce199c6f080c1017e001c03087b50f7e1e9442388d3087a10ec29e841281b700240108b19166a1dac59b894f170a086c16d8b2f01b616d41b485090a722cc480a836511b10b6e004894f166a008458c8b370eb6089459242d98d46420a10dcb350042086c58c89c70012253c98c88371116438c2a38b248437008458c80db8eb62cda010cb350ed62cdc47e88ff0012253c0fb8a490bb61dc417b830f194e2c345838b3101ae2cbc80a877d0041035e364836d0bb607dc3c5864921ee1a3c87c8a9f10a6009445888b700aa2064462882d05b61bc489186a70d4a01b428c860d04361eb416c871e80430c3c84e822f0286008406d8f4e80430f2492086d70286080c0aa9067021a035c01b80208ee32cdc59a8a490bb600244a781f704062c1c1848ca71fd22cc23b5cb21166e1dc409e8b190a221daa3b8cb37164200244a781f70ee111c600484708ee32cd4524816d06122c1a3b5c75b10951da6004894f27ce2aca3adc307160d1d4e2e580048a5b0af4392852c8e3301342ec4323845246fa0d7c161064503f60d780fc8e1706bc568466f835e19ba2f6c1af0bd90fe60d783f88ab306bc2ac40f1835e03c2381c1af0ea51bf60d78c9e8d6306bc7db4699835e37d206fc1af01bd1a0e0d786828d2306bc7304689835e384a2cfc1af0b3d1a1e0d787028a5b06bc2964679835e333233ac1af1aa5196e0d794c480fb06bc03e436b835e0daa045c1af011518460d78b968bcf06bc68645d9835e36422e0c1af0df916260d793a68adb06bca3c404d835e013224ac1af092915ae0d785e68ad306bc98a4537835e30e2297c1af20ed149e0d78610895f06bc9e744a5835e30a2249c1af0d2110ce0d78f90886306bc6254429835e23421dbc1af20150eae0d78f72872b06bc33a433b835e1a1a15ec1af0f0d00d60d793510da600d49d34175803e439c3618175084509de14d8d7484bf06bc568825e84a3436c5ff4237a576056211ac86d06261b54772422583ea19240628bf72631081e7368d5f086a397a0decd7b1c9a357472881bd1cb1070e15d82bd1ba506f62c7865a835706bc19d41898eea3bfa0c3c1af0e6e52fa0b6ccd70bb20eda090c01502410536004896e827736545a44121803e124a087c6530299012e0258dce80d335840c58e5e809716246e9402b827a0c5a002c1af005640a481c8237024200146b7907321f64a3c0198575204a3afc0b68e2b23ae15e42bd82610c1614bc11a804b0f56337436e84311faa3f3c75c8dd708a2443c08781ab05610016090802b040e33dc002818f1d7d00160de816d005604847068043191640a481c82370052164c13488d5086a20f4423884310823da43eb87c7115a229c28f84d90f56057486e857b0a5e2164809862d057a15bc2b986050c0e39143558f550f160b3c11288490f8e000c00281c30136061c0c4880d101601a40e787690d8e04ea0dec085024200ac8149039046e49dc75f88d5107a03ec0de82511c56401413b4251841a0054107857921be1eac86d8121064e097412887191cd20c64647427791aa211c3e384350052485402d877a837b235442088a7086a164c130827322c638aa090c02b205240e411b823b0b1e234c4218841115a229c09087ab21be49ec86e82611c1e14bc0de8f01086a404c31685730bb61aaa0dec12103d21eaa090c02b205240e411b88d31082229c1f8823b04ee14bc0908d5120e643ec94790251c1e05b46fb8261058e182c85c85db2521048613b852f005640a481c823711a6211c3e387bf107a0fc42c7823b075604840b692771c1e10a402a8c991bf20e5408181bd28b63f2c5108df6872b00a41c9839526e210cc1074429a4ee383c2148395041e32646c08df900160c9c252870a88670c9c6fb4429801a3602090c3f10b1e0b1c0c58120875709dc297802b205240e411b88d3108e1f5c11d8435085210cc7078e031c16168c93b8615042605b400a8c7b18a606f213bc02b205240e411b88d3108e1f1c41e858f0476169c86d85751e0209dc7038103072a05b40c584af25ad0e561308029072609f41398e0f1bee10d49b880552429))) (q (q (ReplayFast.packedGroup 6 0x17ac2f883fb0ce6478412e82bd0e5212bc81b426f809e3c2c3ce826f08ca013c9df85fd240109be61a867e809f004402790c322d109763ba86d301e1096612c825c84bf17c43ce81530e1a15ac5fa4251a15a1d4200cc5a3003109165f585070a22303211bc2bd0e521a42119c04d016d07fe5c2852725f2167a0f6c1a30a12276a0f5ca5d148226347bb80a883a709bc0e98993068e29b20e9c34d132106d600282070bad06b62ef8ada82e306b40b890da834b1df412841718d2e0d6c1588017270e1a5c1ad82ad0e861cdc0b89211067105c634b835b056200741568fcb1ef605c40d285990735069634b835b055a05c432c86c282e306d40e982350e9a1cdc3a581b5038e43749c686bb205e069434b874303a6484460e908d06b63f2c0b885d1022a2fa423692da834b00240da81d3034a0d6c11a41a58e96069434b81b50d761d0c39b81d3242230743a681c71f964f840b8839e83a71a5c0e941e58b8205620e9d1ed055e0d6c00b9042836b1a5c2d386c3035b169c10790dd205211a20b8c74d0e861a5c15893e102e106963a181a50e6e06b42ac8236835b169434b81a50562005c60e83b9055a3f2c7bd801d1a6206d420285a50d2e06b460e8472836b06b434b81a50562005c39b8743086216947ef83ba835b1a5c0d292bb0b4a1d0c39b908d0ab205620d2c35b1ead05d638d823082e3007c2118c3b0af205d20a2cf61246104a624a93be81d70c6c56940af8e861cdc15e404d815e013494c80eb015e0134949850a81d702bc026874d01d607ec949845481d702bc94c804c815f2e140ff8365009a00240bf81fb026205140578b7917de06fc14081d3217e493c3a090e70cde097c0ef8128815f02bc1b280eb028b43740264131809a1aec0ae8358825f13bc0a241299b463a3c7328e751d46359c1348528817332046e540ad8ec6101203cc62b026208d41988a2f05f228aa026c0ad21be02b4436901d009a1e5c01a404d82e204a41ae80ad203a04bc7ab9143041a083c00a80170af215ec12e8c412746013429c854d0a9e108424c8cbf1bba2dbc5e182c506d10136056820d002e04a41ae820f0af60ac400a857904ba15dc00991431eae04bc0268009187a302c841867f05ea08c47748473117901360569143009a1ddc09480ad203a302c29c81ad036a15342a781a50e3200143be8f57041a083c00a80170af215ec2108499197e091405c404d825202b480e81e52286013439e81eb00f20a4481280051eae35940f640798eea0cbc03c829483d702b4a41404d815a04a41ae901d03ca450c3a882bd035a06d42a681a503d61714026823283d700147ab820d041e00542bc842104ba32fc14881ec83cb450c33f419f8cfa48420b8c12906ba02b480e819f03d61e5c0b890fb041a083c43680130aee0794517800515d608ca0f2c86d0f2e1b8c0f28a2d15d621b473491431eae520c5158d49053616cc71e8d0f299e2fca0f2c20f0aee0834009886d0f2e0c140028e3704660ba41ec417182520d747e5817102520d747e581eb015a40740f2879f15b507960568129067e0d747e581eb0fbe20bc410879f03c905c60b88ddc83d7407401a41e586ba2b4c19f82991f963ee42a98af6833f407401a80ad0252407455c835d03ca08d40cf41e58f2e02b4094833f203a2ae4004893f037a1f7c41b888b0ea21c9433e8ac5158e2d4455e41bd8a7245ca0cfc797067e1f7c41a88b30f2a28a4312873b033e2b1c8ea8e910cce2abc55f85cb000a32c402885d8833f1e5c319863929224cb49348395000904c655c8a290c560bfc11a8ab4825f02b48124129815a40946aa40ad83ca12b409881e5095a04bc0948365015a07ac0ff8261001240740bf847708e60f7c5c28c1f0eb21fa40cf828117fe053c0a08c2300ea06f2256c1ff0ff612b46fd413183ca04c405681ff203a4b447528ea11cea346c2038e9d275e2fa45db88ef0b7e08f41b441e583f60d945c2875903ca115622a81d30d3107960fd81e48c1b40ac29945fd9e161e7435d86f88b27166424985868b13080c865451987924902274c7410579125e004813e887b166433d83ab087710c42fe43ed87da163c1d64413889a0aa21e2c10d18a10d0e2ca940720a220fc2b88f8685b700b42c9923e84032ba41008f0e84831b5499041878e86061a0b8c49d09d5049e98c91d9182903ae0fd907f2865034e0fa8f16806b43148614021a69e0af2003c0070012253c07582f7062a2c640fa802106f60cfc069402180422c84004894f000e03ac524805b062a2c6417b88370f9a44ec597817104362cd43ce81271096141c5988035138e0394592421b90661fdc02d85dd048105c60108b210012253c00380eb062a2c6452488370f9a44ec59788351166190c3298b350bba4fc2069c00701d62c1c18a8b1902e2034c4e3834d00422c84004894f1492016c68941718012253c00380eb062a2c640fa8b0706262c3417b8b1314120a6c1bd8833103244cc59893511f9638ea075c00717f62924003879702e23b9481d86d501d505c679a8009129e2c640fa80211642292402d85cb015a271c5838305069a0dec41987f70481008610d8021166a001c5fd8b1902e20c4c5248b0d160e0b6c598909d00ca1b4c80a83d1045e2a2400242db8012253c0fa879305ee0e0c4198819000e49ac44b8b13042e) (ReplayFast.packedGroup 6 0x211c3df83f10b963a740238e831ffa38140029220808f234c41e8221008e479474d40478b9607047b382cf1c0a001402340f5871e3a946e38e3f020239d468d88d31082229c1bb85cb25a2163c84085c9057605fc73292b11ace03d41ca8ea30a62436c130827322c6389a1cac27d12490e3e6e38e3f1cea172c9688c9886ef172c203436b8d4639d474e93af07da1b9c3bf435d89da234a1acc091012602ea19cc0211b6a02ea198cebf1d861b9c75a40a78012029c0ac432f88e62e6a195ce631cbe109c736432984e64a4a192c7971df10c6e1fe935285eb0af419584a485db2e147ab426f886215a4201426d8f8a409c0c684370f05097e02a93708313097c32a865b1e161e7432a819f04be17c42f5865506521a0c35f9491049e062212fc65501b509660fb858484ab203c44c412182424f1210dd1e51f3a0f9a0d5c6c5112106263ce85f10bd606ac19481890c3e09620aac3a5212d036e06d83e2828f051c44a83571961051e02682ec81af1bec3438592819717dc06590c9045e0012041c29104e60e3a01cc73509d10086010803913ea020c4254039827a02b2010c0391422142401040ad80722844010850900421b8c4cb8641142a020c01c8a110d8e52dc464888b00120a4c49340838436008201cc08313ea051c01080391406020c8d289f481070c6c010821b0106279401c8a03004207dc0b693d71429020e04182f50072280c01083012349020e01c825f004100e6041813d0012249c01086e311ca239c50a81430406265c7dd8fe902aa19044f282f7209a275c4e180d7141a0f2406e87f1248210cc9e080390a56100c6f18420804309bc17b80ad142a285c0048313062a265c4f289d713ea22d401088331422206444b920d04aa09b218dc009124d0bfe2bb8579106109be0568a15142e265c13789f500422844192831b13ca1b3417f88b5106620bc40c8ff1112e3efc12a431b84de27d44cb831b142e02b450a826f13ea00845088009124e16d428193c7141d09b60568a15141a192449381f702721b3417f88b5251209b4419823b1e350c9600480ad08e6265c13789f50636394a137cbfb142d02b60568c650d2602b212ac1c5138502b64fa80ad04aa0bdc4254255815a0954506865313ea285c42592bd06ee09bc46b89970daa0bfc4f2426f864a09bc50180ad13ea00444938a170f3a43244cb89c300b646f2192c9f5015a4af41bb8b9f142d09be12a8a0d064a285a056c255141a194c4fa8a170f3a09bc0569367140502b650b8507015a2842137c255141a194c4fa8a1705ee438441b888b064a280c283826f14210c9678586da84ab004449389f5142e265c1928a03010617dc508832f21c2212c41985031032283c6a5831313ca095444b432f85ee0bfc99086d513c90c96062879500b610343098507028e2842136c927142a1e4c1368a0c86370c144eb42f5827a27d2149c5092461097e10d8a03142a002449381f702d9095610b80048437275c1848996828f0bdc0568293142d02b6369935104361e7438692670d2a10a47184083a13a27d40418a170da6086c9ab85f7264209547b68313199600144cb408393ea0a4c3c786e30012249c0fa8383106e20b405683bd0792020c5068c15142902b63c78009124e07d41c18835116620dc4458833118a427492090470efa212c2878a0f028e097c50a90e30a720ab42e58403099e0ec41d990830742185405642ad8d8a199c378862505b1097e9208255007243b42014255828605640aa903305ee080c4fa884b06d214e412a8a0f142612d425b850f0e4a38cc2478dd3142e48cc2e0425593ea0bdc12a877d10a2020c8234255a13a14e41b582550d7a1ae41ba83168107285c3c78009124e07d41c18837105a1f344458379077a0f441e48a0d018a258c8dd8d9b0896111c34280850a1e270c32184090a72283c0418159213a0dac12a86b906ea097a12ac79906660ec4a374083826604ac8c690a5055a07440a8808304aa09341bb83671c950ab60a1870b22010a4e18389d684372854010c065077a00244938143052628349b68a0300420bdc98c821b132d0086156888f107200244938065077a0a4c50686d30f260de497d83770f2e1c9c0109136855b050c004892700ca0ef41498a0d26da280c36992b70a1a47145074293818a30547f388690b9620e498c82f7078109be0a1936d14064d44369879d057a4adc2868a0f27864bf437a425f862e019444a94c084bb39fc7cb8e72846f2c7c2878503181908761fd85fe834f3a8411e8d1a826b00dc0268134833b16643cc83f91aad04a644188891042052419281cb01d102fe7ae943481674af456f4073997e178c298401d9e161e74039867f0c9e4734065801d0e121adc059879d027e01ce2fb86730be217ac00e879d0552333c05f8071046e1b3c0399398817f19cc7b7865b02a502ce20185a5017d01ce03886870c3a114483a86d5052649a2038c4630fe23c7a027c6d524d100c62598dc1096e39e200ec011003a00c40278465025245a405993bf00e201cc19d93208253013c23283fb0f3a007478581a7033a04a424a9321029e0044864852e827f00447858b40803b0074785879d009e0fec428867e809f3c2c3ce8011027e2d047b7865b0f3a054c12f80510eea19d200ec04f002248a400e8a8d0439013e3ce804f04de)) (q (ReplayFast.packedGroup 6 0x1424070c0bb15e207742a380e11b4909de1018009128e0e241ab827685df0b7c14b83da85bf01345638adf076202ec8c0917315bd09de56a81611b122bc2128d16d01c908061008af9009a02ec2a282df15be0da4128827685bf0b7c5fd8b0085bf2b1c08e82df0a8a1d7c28786a9110e21c423484c685bf1b1436f86d3159e2c043af850f110e231456382fd05bb1aa46a14201809a0804004894701760b742a48aff15e207740b182df0da60f6c912811902b2162417b836915bd0b7e05d8009128e0b74578854915fe08040fb814309fe0ef41d08af5202a0fe216ec0bb040200244a380b703ba35b2100c04d040109de1778b0084a308d456782f9158d08068c080ba83ff3c4c56f40e181c22be42a48aff15e23df456f8201067e261c89581fe84032bc47be918715bd03860bf853901c2047405b8af11efa2b7c1008b0107b6143c6ce81cb0ab9080611a831527de2b3c0ac8ad522e209da0ffc74d06ae2b540b08d890eba0f6c09a8311159d07761ac808f15e1076e35187e92029056e11e823b05b904b619c93490691045e8a4812c81df0c2c2ed941307061d9c4654019809a3c2c29c899f0a8e486400480190e4a056c3cc8fa301de1b044c6811708762d0208bc6a30012006403a8117090a12342f4888d133a1cbc43780b706c2264a0adc539133e151c90c80091236006403a81f70e4a076c4ca8117090a1234446899d02b61b1c35185e90dde1d5410085cb08e6113420141db8a8e14e44cf92190012006403a83df0a2228942ff8f2a82b71d643a8833f0f364af44c9411780321c9408b815b0eb21d44841833f0f3645bc4c9888d2579056e92d87250a6607440ed815b05ee1cc400c80750012246c0fb86a30d824f844c681dd082a20744ce8d05027a0ff20eec009123607dc1ce899d103a0bdc17e94c7131d045e392853303ba496c8558d47170a436c5c284dd09c2045c16f40198e4a1e5c35e81c7003242ac92d84dd09c2351c9ad85a1231a3ecc9968b8303fd006639281c70012189435e87971236122c29b86d1170a094436c89a11612464c4cc898b01ba00620a7c57b0b0616043188500816300240a8814f016111b623c935088d311e481b445588e63c9c23b43c38786485a228c6ed00e9112e2848ef721161582223c2c71b75070e0e184aa85530aa4000444583f207dc4bb4423804a108a205c58329d21a1a119c01104650ec61a6834b01750e86205816307424e0c291876110fe219422243a18eba1d9488e93a886eb42741ba83a10d720ec41994135868e04d2192c6bd06490f1626683c488631674843404789a6011a211c2670c990996132851e880b13f427d4179803605e2200c5990bd90d7e33d8702869336dc4ad408986b2252404b892c80eb01344d18089069228fc1ad8401150601d462387c306be45ca03ac07500122ab449d804d1496268a200c009127602241a48a3f00ea2ab402689a314be292a1a4c04d13460d242a38a98869301d4556804d1346002449d8401100d02265398075155a01344d18089147e0d2454c4089953201d40448a83184224ec02689a302c22e946c483470345022602689a302c20d140448075174a013421189a280eb01344d18011127604f45418795086201d4202813d15061e5431e8011127601344d1872706b603bc0d18549069a2aac54c843d82c6362203ac13d150601344d18aa30a8a01d40d1834d0fb101d6202813d087a2a9c17b8075224a3dec6548f8b06b630ca21ec04d13462a8c09e8a8303460d34850443194e60d140b084239b122a62202ca99147e01344d18547285e04f4541440186a2068a1fec473000106e606081b8874b23641d287e887f311dc00043f186a2201a1f3c00106360f667f781590b5200ec9f183d909d62dac26b8bcb09a20464053902b20de068c010834d1c66329460743d980020c6c7fb43d19e3234021e0c45b078106fe22d8020815b116c0df80ac878306fc01043bb8e7235aa1d9c04d06cd0e962658dd8873f19cc21e4395972a2edc17c8b64871f1b2c871437788ea00021b5ce5b1a223934728860911350bc61ef939b1a7d037e93680de85834c1c0e341b38f3a2d020d3c6550ca2194c278927c82af0134010413582c245d2086c4c305e1028e3be80a308c50006814810d1df604d40008ea0826b043409a8ea502ae38fc34b81590b321c140ce8b730bfd055e73a92db14ea359c0868dc71a363bec080886d1e160984751853102ae0aec3bd8e65266a389a09ad0291cea16540868dc71d3a12f43518d1b25b6000462a8c991d4220f471f8f99026a38143f190eb10da00cc1308d67034e100499a827d1c4e3a8c298877a834f098474e810d1b8e1a7469b818b010e3a6c7328fcb28b609f418c8e2714f23a8a09ac10d1b8e326471f90eb002649940ac410d821a16a40ae410da1ba4ebc00090ed1d4103d69a992da816b002405a4047821a04d2000cd1b1cea0ddc0008dc7008e38fc0d38e5301ea234c28d8e05107e2274421887907e2163c0d986e91d3a3a0c2899138834f042c01b8e750b9600a42438e05000a16cc1ae82cf1dba0dac75240478002371c68d804701eb437475240479cea234c42188ad0d1a163474e4001823203d473a8d1b11a6211c3df87d707e2172c01480471ca6069c030800d00020dc41608ea502e23992023ce7511a6) (ReplayFast.packedGroup 6 0x1f4c1ef818926861e64041886d21d616741b08017211e10ec2a5863a833f0e7c39b80830312166418d8732831319dc3398799033e062432d904f0636054a17ecf7700210a5e17e829726160bf60268a1f068e2f640af8b7d060a0da214bc04d143e002414b8011016e0bf21a9c54706710d2628492b6868f151c008433983ee465a188c14326d90a5e0088539013a2df41a88009130a023c0f78297039605840738bb302924fbc444937718350a5e00489851b121e3414b8c1a85fb00244c2809125810bbe3ae87650cd50b7e89a914106cd0b762d9849a855b074c1e9426b86a629e211bc4650001089e1ef81fa828f14e484190148023051c5fd8bc30f2a00244bd81f50022013401080db180e000423982370b962dbc113834d22aa28e4003423795220014113c217009a00840a38bfb178600445488b6f0cb20c141bf8b99112a20cc0328819112e300a06dc5f700020f8c33880da80232a445f4801100b600244bd401197d2051c0fd801112f62fec5e18227237a06240034227828e2fec5e1801112f62a4428381891806001c032886719a21f249928b98828f2a446048147044e2fa4008897b0f1a07dc2888565111e20e416f42278002051c16e82ad0ce617cc1fd8677027a2f0c1358369109614e411b8ee1044d0b7e09e937517850ab65488005042e051c008897b0002119460080c518121e3416e813d178609ac9ba80d3105e3fc4757804d000e4c741cb414780023024603878b156e00244bd847708e6051c5e1826b0b6a0da498c82370a7220cc41a9015118a22cc15641478002002423982dd040642d41c8830f261618d40a3915485bb1e643cd876d178609ac604878f001225ec0fa8383106e222c6038ab72516300480091a5046e40545f4425d8c7a450a018c4b3006239ea06cc0d91d2506666bb886b1d8d05d6062864904b1036606c825c82bf057c02689a082bf057c5508009127207bc0ba8075033229c42a287f3110a1f74a018a5c833305d403a815f154229743548199154a1414004893903de2e942a28ef108962a0417e93fd14d105d652e817502be2a840cc8aa50a0615149f782dc82eb057c5508199154a140c2a28a7114ba04740ba8bfb15010666004893903de057c550854514ba066416f8075174a1fcc3548ef1110e221454088c50fba1e6c101916b14e20d5c9fe838d14d20bdc65d42df801224e40f7815f154215140cc8a5d1fd6057c550854505bb2a041a690788333050c0af8aa1001224e4286850f151601d49b68feb0f4e1e5c3698065153a2a0415e83bd018a1e543218c4282bf0b74540815f013a01344d0834f0fbe0ce441b415f85ba2a043ca80091272057c19f836506b60bbc4d0415f85ba2a043ca819902be002449c88810e4a1c9c0268aa925a62a5c21e89a085bb066416f836105b90b7e8d8815e85bb002449c8a97013a024c00c8363016e35b20ccc15f0d7a002449c85390a9e152454b89a11552058c0cc82dd067e0d5c6c487e114ba29c43ae882706220b7a16ec54f02be1af44d085491552058c8d8819993422a5c29c800912722a043ca942f1b1228f419f92d30e4e2e14a3e415f809a26845d28a5d05ba0d241a38009127207dc54b80190122158c44287dd1b12261c0cc815f02c22aa408c8e3314e24e840e08f3c868f0d1c1a88a71147a2e1420b434985ba002402689a1174a24e42a48a971552058c6c4833f230d0b76540804d13420d3416e837d106e01344d08339801224e454b80190fc10bbe53881611b122a5a16fc13514d10b7617b830705f201d49e38a6884ef07c429f923684db1134000426b95220c2c60441ff8a720cfc8b941d9809a27e20bad09b1fda3852088c04d03b1020e436863d010652148148174810721b408885550f3218f4875859d229a29d400a8017211a10ec84785b905021c9c8ce84a5010607fa100cab90346469455d41ffa30a0c5a0dfc5bb07ad05d653a80699e161e6433185990e0a21b401e90ed04c201a43a687371aca10ec31683df115205d424e91e9094d05d64228afd075239ec6e0826d1ac101a68768afd10da098401e8799009a166414081750ce6124c0df87750b720e7c2c3907507be180c65f8c85004201a46e041bf809a10a4200819d9aca06fa0bad0eb002a004c43687990b321c14a34930304d62d140ce842902ea4a7c34b8f3d0c7507ee3c2800083bb006452a41bb8c964b9a070c9290a7e260a059c487002618da04ec09d0163013405d409d8012251c0f7809d15f2080457d85450a06157c4438885118a1f740588203158e45ac56a93fd06ae0e249f78ba105ee0b7458040b184022bec281817f03fe02ca04ec0e10012251c1008afb03762c041ed850901620c3c51e8acf013a077440d409d84022bec2848947013a23240eec88b2001027617b8897042e1d4c04e41bb97f603860708009128e080457d8adf0fbe20cc41b8819111602c417b8bed160208d45678a3d112e085c4368004816302c40ac40e18162038456f8ac707620d040fd8ad50a9e47f2070cac701620564004833f23622c041008afb0a1202c407080bb0a9e06ea070c2f7128e05fc05b80e0816300244a3820115f6013405d8ac705be080c0ee833f068e46c456a8b0107124ff42848943016203820eec2df05de2b1c02680bb0012251c1008afb04ee0bdc05883151602)))) (q (q (q (ReplayFast.packedGroup 6 0x162c4168ff11dca078c0708473235a2014204806f04c20b7a0f1c2f7223e20cc40a80c323a6063416640658d7a1ad435d908d052e0d2c29c8bfb1e32001c60e804d08c63ce45e687cf2246305420483bd00ca078a1a5c6bd17f61ad435d8f19211a0a5c0038c1d0c860134371834b069e18fc8b984b70f9e3ddc12c8791250e44b48848807179a448c60a858b2306182492388a50c5d0d3e1a586bd17f61ad435d908d052e3074026846913f2286425981f50f260e049c28837105a448c217801086971af435a86bb211a0a5c78c800704a62fec026833f069e11a447488eb13f207d41a08793069618642b1434f867e1af45fd86b50d763c648468297000e094c026834d06a224444f089130a26118a129c2c10d7a2fec35a86bb009a1e5c4ec8b590a160cfc1a7834515822d340b98f0b0eae14e428b4173a4220af40b982532659145e4838905094e3c648468007052e144e30c912c8a171af45fd8b59009a2764a068010868f1ad435d8205a11a0d1c10242c18d7a2fec1608b59009a27643938b4d068a1c945bd84a70a7e31aa160c7270d7a2fec02682c10682278227ecbd7123227e2160c6bd17f6013431f82c1104220bc413888b0e4a13f414b827108c63ce487142c197f61c9439387150d7a0134160850b1dcd0b064f08ba917ae0b047dc8ee31719142e1bc804d0c7e1c9439387150d7a0bdc18984fd052e1e449618837105e222c410850b13b24ea45bd450b86f218fc285834186820d344f7450b8f22158c282c7910a0a0b04a21450593de4ea45d842c1826a45dc50e41d58d7a3c2c8b985390581037e0ea80de88fb0ec423e420584ba08121d0c2bf074114060c7828088270fec2094389805e0e22122c25d048913f612e867c89f709749d2438584ba0e12279c25d1f4513c678292aa89df097433f403d831e00f2276c0350d35130608587fe8473130411c42d7857e1dca06bc70101ad0b56204851c830f0dbc16a82d7030d05160a2943689d3058c29f8fa48877200c918408981120084579808f087513866ce84dd83960ce226bc25d0106528a269d02908050906140812f2339032e3ce825d01960c4c12043e384ba020c1f144cf8f0a46aa265c01914ed13161b780c30fc904be00a90ea803f00dc87f801f025d130e00e802a8923373c2488dca83fb07f475b44bf8636000206cc0d9002100260048cb883e300240f8444580121112070c00901c11156004845481bf002406f4089801202220d9c00903650cbe004832e825b002409644bd8012145a0efc00903bd12de00487ae896b002465b44b380122812258c00912d5087e004821e895f0024a0444ad801249b2253c00912b9129600489588933002448d4495801224ca247c009127d12360048940891700244b444878012247a23fc009127911de004894a88eb00244a6447380122602234c00912511196004893688c700244b8444b801225d221dc00912fd10e60048960884b00244a8441d8012255220dc00912b5105e0048920882300244b243bf8012248a1d7c00912a50e8e0048976870f00244af436b801225ca1a4c00912f909163298fc6846716742fc42058f3a30aa08fc02f023e3dd442183af118e3afa088c0370221067e3509238805b344c21a8159033e00b47258e671daa15bc1028261252623bc73742058b960e8c697802d086a32120cfcd13047a392a027c79d04ba499c81d90c9009d041e53a810682e321d41b5410784ba1e6411990c904f61044a518f930b4e034205ec305060e01d202fd0db1d85007600e813d070d0076026813d00be27cc00e81491112041c25f80bc820f000436a831302e1007600e82a8817b2efc6cf93a9020e2ee47f08bba803b017c4f9800912da00043298bb5012250dc05e81cb01862c5400e84bf1b120efc8a589ea803b00741898d5c82e31e740cf405f8002105c20d884b06d214e41bc825d048a0134102865518162d3c46f81711fa2017a102c7990e260af44f58725040909160fc879508360e0c41b888b10961b7c57382451efa0d2220dc379070f000417b8a5303123cc20cfc711033e0e1a20bc25d03120f8a1a4c04d069108163d98204880309748e640b7801209ec05b43fd8b16009421243f9886a1dea1edc25d29b50f4e873866e8753097434043a1898a33621a4ca0b0692281a1b8c25d2945064e36381f70122151c07280e7047a02f40e581cd0dde118c0c984f30812040c258837108710b4e061889920f6203c16988ce873f1d4434f8758845727fc5af8bad172231245f1414f912a3e140a79047045628d21cec57904250e5e016847e8723106c20e85791b0d0e36853920287130aec3ea437f9bca1542152c6e900e9000e66f8002820b0414152426b80d609aa1bbc04d13bd0ae60358d3518b10ace891917f21c50aae387800516d601d212cc0c321dd045671b82c5057236ea056c1150159073e15993ab0555067601a8158830f073c40682888213192c061825881fb00241bb407d80120ff2034c78d0de2422c2b140358b3200d4814857500d100d6876870500fa00d42cc8575031e40a40c380fd033901f6876914920521c142c4813d2742080c07e92ef188a0424a748de500f907c60fa81f112550df63b288ba86cf19247f2913c86c735940084357801248a21a3d2fd0755020e04180f587be03d2041c3df0312) (ReplayFast.packedGroup 6 0xc445e28503002201bc29c812880df192c061879103ee158c8778339250e4f948c1806e810f1e141ef8021029a030c1b78bc90f2207dc486890f179603fc9dc814308aa36545c58bc705c620249d4816321de0ce444187b1004a011404381372409052e305806b004a018490287b50f723e643f6826502ca29e2084c6e301fe3c2c0ac81330256052c0848bc107924054920876d284d052e79a83e702a6052c7a39017029d055637181131cad04fe78580f118ce3f4c6be4109887e01f2041c04d13a612945aa80910212020c5af80c50f220d4a094d40f038d042606d812901e20cfc0418b5f0f2212945aa80f58a8e024426e8d8881b7036c5a98083044d036e06d8b5705ee068c252804d13a603d45ad8f0b07924054920877d0dae19840ac9239109a12bc5aa872f076a02442a386eb285636b207ac1a3009a274c07a84a5009a274c0f783df01062d7c32f82930a12221c442888910e61f7442d814914a22d540488193077a042206dcb5701b6068c02689d301ea05545ac813b16b6142409f413b8792050c09d416d879208420aac50f027f12d40418b5f094a29442ed813481eb020c5af84a501ea2c0a09acf411ec61d9c3de40db96a6068c0418b5f094a01344e981ef02d9020e3cc80db16a6020c09f40db826a1e3406d81a2826b01344e984a5046e2d545ab80910a8e031419c4129809a274a084c5090d8e13d40e6814481f30fd41de84ce81eb3ddc5aa40e58066170a067c4290d7102360d780f5011a0f7c026899300b6063c078802d21f6008481480e5019e27ec283846b07c61e12072c3df01061e1467a408d81ea0234814802d035e063c3928c670a7203c487d8325009a18fc17b833f0212016c072912d0abe143428382972352020c06740e5805a1c94633853901e20cfc44288890fba052407280e9035a03e40e587fc821329ec976850d02a9023607a804d0c7e06bc18982f701e200b40468a6314a229fc29f810914fa033c9a885cb010611e40af91990eca21f2084c53f067e141c2af81a5110e28bc40c835b24d629b2046c0f5009a18fc0d7831301e200b402d808d171e042429c873d0252033c5ee85070abe22240a480e5178d04a62e58083076e2f8c321928682132d740c782f7005a1e5c841875118161c2438a87270cb6172c5d58be3026a04240ba882516362f3c3fb81ba811b016c3cb80f507be013431f81af0626063c17b80f1067e00b429f81bd21061d44605839f0e121c54393865b0b96390c0468b5f032a21f4236874e811b082c0b1853f21ea02340dc8b8712162e4414f910704b244b4877812901820ae20dcc20b011a14fc14d829d175a441c54f879121de06e445d41bd81e20cfc0d7804d0c7e03d40b1805b0a7e43d4048873d038a06f404183b70c864a1c5e441bd835e03d40b180f1067e013431f805b0a7e43d4048808f038a40a40c7802d1a7a06f48838a9f250e1e447bc837c838b03d42ee81bd87c62f2207ac0f5044d06ee0e2823e81eb03d4078833f0106075207ac1af01e20cfc0c7802d01ea020c5ff81bd210503d6026863f05ee03c419f837b105e208441b888b0626063c016879701ea0a5c1b485390ea21c5439387250a0a276413b8b7a81eb03d41ef8471205203c40168b8907ae4b2c39e8453076d06be016870f0106089a0d6c3250021065631f87150e4a06b429f8163055a41e448184a512022d1c02d855f1f4a04a4441888511120244043808d104221ec3ee8149035e148c0ca80e9205a0404307840f01822dda0d6c38725722d720d2c08f09d105ce69382c719f503c60168f0b28fa1c9c39093070e4614d47e98f0b10da167453a846f0482379c5b3402d8d76084c01b803b01e200c401640f18d6a1aec10280f10e6a1d243a6879702e638e4814826e82e71aec0b987490e9a186c0d681a50d5e14020d2c035034906b60688f3482e701f439a85c10d761e5c15e932d0da61ad435e804d0aa210540b9902b26c105ce82f815881e31cd40008471269e170477340e1800a0b72037c58b10ad01963c884e0805b1aec35e804d0f2e2fec160825300ca03843a6802d00de27e44f0835102e606b2016c0e10e9a0b043cb8065057a1af45fd8f0b0756170490886b5009a056436886d303763b4472b8e6b0a721b8c08c84c120be3f148148ec51d9e03c476584811d9a33bc9df8ad9052e19943ec84b713f200b427041bba052056482f8fc501e20e548158fad290103c61ef80f11a590386160879700ca0af435e8bfb1e161b4c1d585c12422094c35a804d0eae0cfc07081590232417c30681bb1e720be4a2141bb8c7e078c27e81bb0fba22142af41e385f22e7465289e6837718fc23189f9171a2f545eb84fd06da04e428381630fb61f745db87b1110a03148718bcd15b20a5a070c6bd17f60b040328f0b0f2e1d5c19f86bb057a1b4c2e0921104a61ad435180e10232417c30681bb17ae2e341658ba906b6469a0ddc2c100ca17043cb82bd0d7a1b4c785875701c21ad482f860d067e1f6402686bd14250386160806503c901be1a081730761019635d86b5183a3c2c1608797069614e43ab833f0d7a2fec78c908d052e001c321877d04a60134351863f0f2201940378381037628e42348837105e162c06191d30f9a3fc40748287086e108a037c33f0a7214fc2a3911f224231f441b882f0b96)) (q (ReplayFast.packedGroup 6 0x4ecc42387c7009e01ac7168c9900be09841398003031639b2027cdd1205239fc69280270136098464c805e808b40a4a69816f0b9639fc6928e0f000a1eda006ce7f1d6a0fbc00681e90a6232fc6b2804521ba3b0c62a883d1086088443c804f1d5a1d141e284cd033e38b473682811ab20cdc0758e46809f013c75f803d0826396c74586eb1e19013e00d91e51d1611340b54045897212847618c6d1d59003673f800d0a623c84014c033009a01da006c01b03f6006c6e88e7f09760fbc0148159007a3afc20194d3195a1f8c0068e0f210202cc44a8cd11c8e0b3c1d082bb1e3a115402f84ed1cd900a66e88e7f09760fbc014804f075a01144238e8b0f7e0fec75f805900c2001411e88951cb60b3c1708f1d1c8e1abc0808d710122172202cce7f09760fbc648800d007e01042e4817f012207bc6b887e7006601dc05b81830655013ea698ebf1cfe16540ce8ec2808b006c73f84bb077a01142cd8403087e03f2022c01b008a39fc1f2802909760eb442387bf195a0ef401e8e5b1ffe383c2de846f08620ffc0b58a751cfe35c465f8091089e1a7406b82c51d8501260368e9727223a2a00fc5c71f6a117200ec0f107a5006e814825d020e007400d8cbe803b04f402d801d2052007c02780490021013e1c28799066609bc01a8401019d01260268021003a0bdc9b7401f803a0aa43cc8653021e0dc426b81890985007609e82a300920f7c00e83e70036013c00f85f70225013e12e86631a2239447268e5b0c1204fa00fc01d07ce012400f84028093000400d801d010e0aa4024849707ce007c038814c803f00747a3808709f6334200ec01b003a041c12e8138803b006c00e8059047a013c02c85cb07b6007402c823d00ea1bb400d80590b96007411e8fef003d0166000801b04ba016418d813680b3041c12e8cbe809f172c0a9810704ba36340278450803f041c12e84df0e1e0a9200ec1070036097481480f28037006c00f8f468037007c00d8237003a01649a9815305e24b4202cc01b003e091402c807b02ca028400f801b046e0074122805902a601ec0b2804f17e214242d840a1803e053a00ec01b046e4d4c00d865309de1e843ce801b003e08dc083825d01420074224819281434b3403dc01b089a0ea202cc01b046e4d4a015c33f01e1007e00d801f0ca60dc200fc02b003e0c6c00d844d046e0f5c261402b8036194c32d401f8f32043c00dc01f00b2006c0d3802b1dfa0ba43cc852c8057006c0d3837080373fe4090801b00f612b41ce841e8037007c00d841f0af2084c009857f20520aa40508333006a19e47d683750055028600f801b083e15e41c8872d0b06028427986790d85028615483df003e006c20f85790426008c009815d07221cb42bf8603027a40a417b80a10cc614e42928d0517363eb433d835f007a17dc20586871bba0b9478882790519006e00f83912052005400d807f23ae43ac109833b0aee0aa46d0813d020e09747d68d050a4a4bd41b1401f9ff240a40a981a71e8e0aa420081531da642a40ac90d5003e08c20b2c153259a100c0278a5281430984050886d0751028615180a104c2041c12e8f5710da083c1068579002a107c11b844d033606cc26140a1814205920c9d30529990596130886d06e1055602683d4829f041c12e930481d3151c12840c1818203a20a6d2cd003904fe01483728273396c6ae842f1ca1025e016813e8127024c04b9173077d01de03b85c2826f1b7475f4109864e083a07fc6570c45036e0d180db06aa0c0404889ce81f300b438740cb893e0d8a043c3e702a5016e04380cb1796016c07c810902a903e6065805b010e044c5e5806f029a07dc07c8bc5103a1a8c814833281f301bc065802b010e0dd402d40878196044c0418bcb029a07dc00893b90d52021c40e8887178a21c40268e57004234142a2811d19cd032e53b806f0196016a043c14d00b640040a78bca80df01f4026802100de2c5c07f87f1081203e45e5865f029a016c5e4879103ee021c2b288891166134c2e585f50bde0bbc45d8bc7082a15b207fc05b01f22f2c1888bc500de2c5c32f814d17921e440fb80870aca221c43983bd079a456c5c5823506261b5400f815881f31b8c0438bc9029a07dc53b85db022604d2043c05b00de2c5c5e48791029a07dc07c8bcb01fe4ee40a1804d004201f41e4808724821fc46ca856308f210245e38461110503e603e805b00de2c5c5e48791029a07dc1888bc5010605945c58139026e158c443881901f104de09b805a82cb196402d40f994ee1b3417d821880b72ed40a6808d029a2ed45e585110f1a29dc02d840d01f22f0432984d681f305345da8511200222240a481f701d2030c58b878d081a2f0407c8bc8829f05340fb8f0b1ec6157c5e48539068e13cc0948725182501be5e4864b029a030c3c881f7121a243c0378f6308763ccc6cb9285028a000444191830b161e147f8882107be053a037cbc90c960534061879103ee2434487806f000205ac3c283df009a021c2b18339250e4f944418c872306162c7f88821029f407c46785b30086052a037c06f179205340fb8259220a2f040008785026f0134043cf0b00420b8c2a281ad002205b407f406f877a013403e843f029a030c5e4879103ee01bc7b1843b250a05148c18025078501be000878517923c2c0a680870dc6) (ReplayFast.packedGroup 6 0x6c02e804d099a1324037927903821154000406f805e01ec6d98e69011201c4248406580e63c2c3ac80090a7203c40269187010a003417b8065011601bc436865d196901be00d806f0126087a045c01b04d20ec410f806e810b35cc6af82c721be353a032c01b011235cc6af82c708fa0ec45008065074501ce7858759001203c402684f920062dac0448d731abe0b0c6ae405da1be15247ab84e4807b099c1fc40118022056200bd0e9058a37046a787f91b71004603d803d25ba01748758017031e167443680d10a960214059807309c60042042c01b0b6e0edc2ff4011a1d6005c0c7859d10da034400a8a7507fe021465f8010810b006c251818f0d12032c20f844f0bcd01ce00d8a75031e16ec11984e3076e01cc008405d803643ac00b807b0b3a005400981c100ba16ec189823280bb006c35087f50e7e2a140fd832f183a045a01ec02f00460b1c436826121d6005c03d80b3007a29d40c78067048609cc72f8dfd1212081c00d802f0f0221044538843115a20f47b48221058e344c639859119ba18b42b785730c0e181435586e30f16311411982af0b760b3c6c5904110aa3eac40286c704a9008e017803d0b2221b413090eb00460054009807b016629d40338dc119f6353c6d882db086a010c41e88471086210411087bf115a229c0428db904e636fc9aa80950ae6180c304805d1b8a353c2e58067005e038c6e386e10d5a362c35588550f160d9a042c2db1082229c21a859122c501ee033802f00620a3408a94af266a1654436803d1b66098416d84351082229c03d91631b7101ee15f8d0f07f2387a033d2cb003616741ef81bf0bf500be814807b07c2003e8148e8100f63b042c78085005e13e40188e6f031e02cc0068e11001e00a401980b51a4e3a6402184272425003e0068ec11ba63a042c78d7307ba0b6c134818b1082110c132800f00ce01b47178e990c421ab408f402f805e01f6785800c805f01f48148dd321f638bc30586251d0200bc9d183dd190901f66e980871c920adc03e8e5c810f09cc084407d810a40a4740807b1d82163c0c7800d1a4e01f4708804324264a3c1ee407d9a4e09cc04290291d0201ec760858f1ba64094a418a8f016608346b982e9051600545bf82bd011601f2042d0291d0201ec760858f1ba600bc00280850062392487d9277056e04046b9800d1cba10d4693808704e641841069483051600541748b7f057a022c96e811e811700c46e9818d0e8e1162043c00d1ae60b6c41e843507264e8c717825f072d021603d80051d8202cc72e823d1a4d01ee8148e811ba61674693857510da35cc13081fd00f60f7416d83f9108e38bc96e87d70f8e09cc26c8e6e80f7003401e827d09f101c615f882a80bf4b7403892cd00bd01c65b580510b8e2254173924921760b3c5b591c909220ef496e807b061e01c203ec9d11d6d01c600d8465052e29ec0388127153501ee00d86e303523b0473e83a11c8901c681a87791a5501ae70481251c21016602c806b08ce2ffa035d2cd25ba001402fc403150d016600d92dd17f6063c00682f7000e0a5c1de8cd1000a119453d80c30f2641ac06981270486099c0428a9b259628dc140826d150e0cfc65f83c901ed013e00d81fa805309ec01991d704ea01342a0817706ae00a400d854106ae07a42ba8a750aee15ec11882b1000a00c40af898d015229547bb8a40805300a413a80330796473c9574049803601f2023c01b02d500c625581c3088e3922014c27b008e03c402685a700661b0c1048695006215440144031809a05e42e14029805207a401840298052013402481b704fe011c2d382750066036400d85510e821cd40b583570a823b6407f921d0d2a30740454049836e09fc8818010806313ac0184047809a09d4019827b04fe021402387591f261fa40db835700ee150400883cb065605dc003801b0a720a5c1bf8c190961011e27581e925b901161348cec801b349400190dd001a0124198400d800607a46b8802500923afc02290291cfe0034a69855b108622b402c8e5b047a126c2b880471d86013c72384410221013e023804f1d85011e0248ebf205239fc00680591cb65104707855b107e227411e91e31d16014400181e91ae20094022849b0b5a16bc2b78567107a03ec7cc80371922011c2d38ead1d46017c1948e6d00d6391c0858215257501ae15a81a3020a0e2c18e80830f26180202fc003252609842d381e91ae200dc716806b048e3bbc141831924060e3495d844d02190166001805921ba3b0a02cd029001a012475f8e7f0ab620fc44e804510c6383c0598e47009f3ad434680491d7e40a40068e7f0ab6210c45694d309721aaa024d0ed000501162cb8e7f07be000c15381811d7d000e0ac8003007a3afa001d0291a4a0034814816f0b9639fc0ac8d250006115c0228e470166383c00291c6808b40a40b78e7f1ba2000c64c8ec2800740a4a69816f1cfe37449d9883d0442000c1c981591a4a009c022875300aa1abc0598d711d46391c10581010f464dc40368e2d1d2e47e402440458d4640a4a69816f1cfe37449d988470f8e1efc69280270d5e017c6b8826100c208e40058ebb013e1d347364003a05205bc73f81591a4a374400680450166391c0018d710d5e43ec76183891cd9000e0ac8d252052003402280b31c8e534c0b78e7f1ba2))) (q (q (ReplayFast.packedGroup 6 0x6c0ab40c18262025c4ea40a58c96220c444888f1fe205244598839119e219ca0d866907fa0e0a02fd01911063fc4445864b2212498c3c88c1904b2460c80f88cf04d60c7c190833500be1b94186881f18c1006e00d81a317f6020c00d81a303e6009c2a29019111e20e4078833f0fbd015602a80c080171e44325941b1b2e174c37283350c0e18bc4518f991ed20324124800b018e029414440c9850e0a14064822281c7092c04340e18b9a191c8cc401b8a1e038404184db01c2020c28786e30a8a05fc00a930102260ab403c801b0002077c8c740e181c20bdc2be40e18a1e07cc01380e1083604d42ed8a5481c3143c0f980270a8a406444388c502fe0054985812d1452176c0bf81b11ade172ca5b87670c51029e30387171f35009e0138083002a4c2c04e408181220d4a013c0e10346009c447883926ea027a013c795010207dc2b180a70a8e009a070c02b22e614e404b804e81b3192c433941b0476233a06bcbfb010503468148cbe819700a40d8408780520a02035c11d02f901861d1807100b6020c0268a011eee151c58e806102f6079c1f88ae080c301c43c883a3175e05a4a0b405f8c96030c1b7818705a501168738b8080871054023401584c24094130886d04c2035c151818f1eae00349658043059e0c4c7dd90db21be0834107804d25ba40cc00a804b019609a402280b305d20fa4215833d04b6179c27280a1097a176c02f40458546063c006826101ae010c86d90df041e012c065826906260014043865d00e9010e13090db04c20a8ca4180051eae4b2c0c7800d01ae34f406c8afd25ba021c76f8045075a01ac42381c10f7e138c03080a10086189c0688dfc810f0014151818f001a09847ab80d701c201ac0438c412746401406580cf886a0e9a035d2dd15fa34f400292cb001a0fa407180cf1c2201ac6a48342819f0eb441f889d1186189c06791c705ae349a071cd0f299e471c6fc40e1a9ae3a0468a8e7d1b82021c8598e3c81b3098486f40d781b20f7c6b580d724ee00341338e2904c2021c72080e121b63ada070c2611eae39e464c90df1b9503666b582611eae4b2c0aa40d79ad6315c733800d04c613dc7144045808a344a068c00d04d253841d38d72819f374c6e783a71b81032e130886d002501063c893a9111222cc0a4888310423fc444781630a7e07dc3258f7701861314144901f04ae09648c191d5250e01042d9858b029502e60149024816b40a46b2401d803a000200dc01b03d502be00d822a815b006c0f840ab803602b2053c01b06ed028600d8296813f006c0af409d8036027204dc01b0439026600d85e4812b006c35940938036378a047c01b13e1022e00d8bd08113006c59c40858036112a040c01b087101de00d89fe80e7006c5c8407180362f9a037c01b1759019e00d8be280cb006c59e406380360eba02ec01b139500fe00d8b0e8077006c5ef403380361e12017c01b1655009e00d8b74803b006c0b5804d006600bc01c844d004e16e400e803a806700cc03b403b8e9a1d241408f570075007601787410e9a493c2a4801c8077006c2018784804f169c0268741005e124c3a687490b0e41d420c803b2526009c0ac403b81ca0a02017c01b089e05aa013c01b006a1e140b584d50769004e6b58d6f19da00bc009805d0f7e211c4698026805f12ec013d0291ac1004e01d8d6919da35bc01790290d2a169c6b58ced07e630b46b0858f004e35748eb80b3002642ec1e88d5b0202420415d80af1abd009e01383ed107e227442387bf0b1e0fcc11e85e10132018c4e8879103e600fc02087e7030a0ce2017cd6b1ade0fcc0138d73077642cc6ad80b31aba00bc162823d0686358201dd0291ac235bc6b5811915fa0fb441e8843115a00ec6b988470f7e1f5c1108159020611e46b58d6f19da47940918d6300ba02cc6688ddf2272436c6ad84ed0576357a02ecd6f000a35440218098807735ac345858c805f029c27582ed07b200ec01784d102b100ee2d48ca2805f00340179353007635ac6b48d6f078e00041fb8d628077003421b933b1d523ac475c800124160f1c743402f9ae610dc75e4023801a0cfc01784f90062164416380b31a9e008c6d8800504d201747ab828102e6019405580010076019c037862f07d622a490587c51c3900ee2d4803b09f2008c6e7802f086e4d4c6e683f7147603b46c583c71b9101be6a78043015616448db80678c0618246e2808109d6008490783c080bb00bc163833f09f2008c6e78031016636c42d9800d1a9e001457e849100b90196006802f0062116c0b98591058e02cc6a78db10156008c6e785b300021244002805d007616a497883b9017237241fb821b1b1501760338dc1086a126a011d0290045005e86f8f0b009a06c4032849d1eae0034017805d022a021c00b8319203501767ab804d036201bc00d807102d63d5c033804d03622bf400881fb1e161b8c3cb8aeb08060ed402e8895197e39a414680e11a9101be03784e280e3006c7ab8011080e07ea02ec01b03f601340d8806500ba138c336806f24f2070425182f505fe336a037c18f001a0174026806f00e213446b280731ae635b46b584830dce01ee4368d6e80e702240398ebd1d621b9c4368eb880e3006c0fd805d009a01c46d98459086e01ce0d080210a7e023c1a44071a4f21fd41e4804880df) (ReplayFast.packedGroup 6 0x524073809100a2087a02bc08d01e2019c56e8bbb24620d6c1888659110e006c5d58bdd28162e3a02ac00901e2013431f833f1e16020c00a81cb00aa019c4fe87910149015604680f1067e00b4392805b18ce14e42af8887110a20643ee91d1017601464f982a106b60c4432c89e913f6278c17d926a801301443c88009009e020c00a807100c2245448b83a3088a2f6c5f2853b21c6220c8c1885f10f62c7404985d50b9e026c0a080a917c2425423d8503175e07241de805517a603743f893d1081231a4500405588f614ec871888902920154459888310f6217c3c8902d12c60acc4b3932900ae01b4053832d0a42059c80640a987463c9c626822d17a5026e0418051009e01c40048bdb088a1e441d1806117ca14ec8719183163a024c2e785d5111222cc441887b10be221c4398917122a00545c9836d01522f840a1809b17a6192460a8967077a13fc99480a70355026e0308be5002a2b84004804f01ba405428c809b0eda028c2ab871d249e07448e08bae81270e8c0308be50a76438c44488b3110621ec4438873153e0bbc5e980dd01262e4c04d8be10153140c427409ba02a1464051847905a9024e0308be502823c9c5f09095065a2ebc9e88a0080e3014400480830bb601c4231850f01264fec44388c5017e143c2ed87910ece030437b40938a8a01341df407180b6002403885430a8e0762038c1f700a2020c80c88850fba01c404880c103ee014404185db001204d428781d880e3020c02885db153e07dc3c88009009e3c2c19c81cb0126329c09a80710a1e1a8c5e68bd5009a40544fc87e9067e065a049c0c101050026814805b1e1600242a480928013016c785800901270134047c0cb01690026024804f00b63c2c004800101a2023c2268093080500260148008811f016c785800101a2013c024844d080604bc21040718bb64a1c3b3806880a301c4041801b0612005404e80d7009a01dc3c68085005201440ac811900b602442a392251afe058c2a4806680a3005404e804d00ee01c43c6808500a20cfc1ad80a900dd014618b808301ae005404e800101360504027804d00e23c2c8148403010e005404e80050b8e0144170823105d6093c04780c90cba399a04dc0710106006c184808503ee172c04d8ca7189a00ea06dc02917dd03660fb80e881af035c026807681af0284038878d0106006c2a280850a1e400444388c510e207dc184811d0d52207426386f3007611e43629036818f143c959875e81830c2400d40838106031c060817f03a5031e060833f1e16035c06c80868183013406b80c71e16021c06080d981ae098447888f3092a027c1258a4309960e3a06bc015145d031e1ad804d018329b404f80c10929030e19f80e303a503063c8899301530584052cd8900b5020e026899280fb037c37e402b8c2e006a013c3070b69006e00d8027094e01f4785804d082e00ac0788325044a0cfc1c39419010500ae01380c7010600ac01380c70106013420b8cc7083500ae98080a8804f013406b81a3014a009c0638083005603040fb80d913ba038432580d319ae030c0108b6d16c6064495e816d16e1030e01380c7010600ac06b81a301b2038406980c30c9602940fb87911eee10dc96f8d972226085c0f682f705e6036a070c9bf0a8e2c12069c7910c96030c12b80d3028a1f3437688b72869036601380c701061e441b482f701c203646d484e081c300ac0638083004e0da463581f7002a017c4df40d981ae068c01580c70106009c00a809100162c1206bc0c1018e020c78580f102620c9419f89dd18d5029621f8048801707dc32594130f22438c60c80e118d60da44418889111602941a283011fe222cc00540c18036030402689d88183006c013802b05fa001a015c02b0182013429c807d13ba1c9427840c1805614e478580d701b2030429f8325011a04a45b440c181ae00ac29c808d01810366015801b01b204c44ec40d980363c2c2a3853f035a2dea06bc083005607dc00d81a301ae12a40fb802b0106009c0d180d70a721e4478589dd01b20cfc95e80eb0a8e006407281ec81d7068c01387911e1629545b880e581de0b648b740d983ee00ac04180270346035c29c807d0f223c2c3ac88d90d4603bc4c6853f14b6311c8b781d314b24af206bc0270a7201f43c88f0b06ca1d6435180ef03b900ae03e801b01ae295c985801b01063c44635802b2601035e01390e3111e20e403e802901ae4df40418c6b26320cfc078930117de074c81581e681af009c871888f10720bdc98c80c70105032635c811b0645031e985807d81ae013400d8015158201f456281a3091e009c06480c701061e4478580bb1452176c09681b10a921e6c39284e11ade1d4408c819c80fb068c00a848f004e03248718889116623e447d804d017601f4557917b008101f60d1804d002a02ec03e848f004e032487188891166220c43d8a290bb61a3c1778abf1fae102422f87f101361b7455e40d7818e035a064c015009a459405d40c786f2006c00a8ac11e1601e41b4853901920ecc0638727038d032607880c7802a009c247837900f2438441a88b3145220dc3e6882f1fe20364557884b00362b040d1820115864ffc09d8abe80370054063801b0161031e026801b2616020c0638027082e31ac19f81f92032223c41c931901e24c044c640c78a86)) (q (ReplayFast.packedGroup 6 0x4374004801d260e32ac002809f005205742bb85790af63d54003800f036a09cc005849d003d002e002800d00163acc68f80cd1cf23824720829b06b9003e19f8e38801700644198835102a22cc16682c928361a3400582d11be5002e6a880cf1bfd001e0148005000e00ec13981b4800705640008313003640a48a48403112a0084016902908062254002802915fa0f7c5c280030dc60164007802309c600940e0828d0016352465e82dc804300fc13980f080030004010801a804b00a473582731cfa35bc691803d1c55007e37e842d00b5002e57e8e691b66352414686e70b6610d450d4001800234440148b8507be09840ac90dd205202642018e571cba2dac6ae80490556393401284b910ee139c81081708003002c00f80050002014c023401fa052100c18b8141170a015c1748033004e437401b8151003e010c015803500aa021c52684050ede1ddc1e28750804f006c18b90290806015c01982e9016600a45c2903300a209cc017802b004e00c42d386b900721b0c0558695076a0112028c05700a2011a020c39b21aa01040028000800f030c00340018506000202dc28300f901661418058803f007c00340578506334202acae5000d014e8aa800680a33ba400340439f6a001a020c295000d00fe147800680770a44003403581aa001a019c229000d00be12780068057093400340278516001a010c0bd001100768148313292900661bd92810159004601a84bf21da0042005d0290131000603a80330012027c0178015000e013431f800b0002006402380211096009c95e9219003a017a010c075154e3c9c2878b431335007602b8008803301d4004849908ca00ac00d400b970a005400380290002013431f809f0c9601d400483df0032002c0f04019801a40a405a8cbd01a200741ee86eb0dce4a22005c0750012027c01088f511ee010400580d3152a14e40c88019152500be00a802f000d00ce003930b002a00be2d5809f009a02ec7bb8a3280333c2c2428019006645bc1e786b921050066021913e800f001c00c402b8a1e4ad2003c02b000e00ec20e402b800e00ac2be801b05ee0c541878b11005e01344e6402f800e01943c8802f0056080c2a38081012244b40e584e1110e362408c8819057644cc8658b3a800f00bc00385db007e014402681b106b201ea028d30b005500fe0158015261611fa003c02f00c600ac026805d0122080c003878d03ee151c040856309c20734443811910324e8401f86c90606056c65390cb0111001e017800700c61e3406c804d00b9001e01785db000e005423f83990161001e0278f0b005601340178007090e07cc31485470ece192423a937d06c20bdc653806903b61092003c02f005601340fb8175073227149be836105ee329c09a89c90a1e146480a8007090a12241d2403b97f600aa017c02b17f6013c00c8477009a00840f78b2d00a6001c01785db0182329c593814300762c8c793805080a700bc2ed84770a1e030409a4051805e006459685db0056080c3c88477009a00840f78b0b06061b2465380c7164e001c84e8143219608bc095813300762c8c1e490150a3250ec02980a300fe10ca01dc477005e031454f8fe70a7e0ef46ca8b288057002400c802b060a006a015c02b005e0024663940500760172015c0090f26013c785802b03ea00640268055004200040238051165a176c1858ca701de0da459386a3028d01460788051067e3e540034055809e002401581f500aa03c419f8271106e222c80c80510a86001a02ac04d00123c2c00c930106d214e4047402b8012006423b804d0056121a00cc055001201344c5801922e6015e1a6801a803300645234055a616005451340519e1603c40ff81288023004400d4049a0524c1201dc0a1002a036c04e400980123c2c00a80f1009a00ec24683bf06b6006c245816100920dac38e80850f2203c419f806b279a21f4231811908f240a49f54049810a1e44078833f064a01ac231403b801203c4026833f00923c2c00a805100aa027403b8067009e0d6c192809700de016c050853902c202442818e8500760314188808a80ab02340788f0b00aa02ec4fe89f305420d6c19289e900b627e428189fb0cb20c440e789e3008e02dc14d819880ab1e44078833f01ea016a028c00901e2013419f8083002a014404e80bb0f22015a028c63f01e20cfc1ad801b00a2015403b804f00de14fc02d87e1104e45dc32c807280ab0234078833f0f2201544f98057887a016a02ac79101e20cfc04b940f0a72016c87188832306208442f8967087a27a44e089f722ee197ca4989e280a3006c078835b0a2a023431f833f1e7201445d480a1176e438c44188210cb245dc5c64051803603c41ad8515011a0cfc02a90e31106221441087dd1fb601444f9405581e20d6c0278659015d012600480f1009a18fc19f8f0b002a0124042848d077e3d8c1ad8883110a006c24588210fba500c231832506d63ee48bb829921461042024c009009a18fc00a804900ae016c04680f1067e14f42af8883111220840a480e70122015410f405780921454004808d01e2013431f833f002a072c02d82e30abe220c44288210fba474405d805593e60a841ad805193d245dc32c89e280930124004804d0c7e3c2c041801500aa023401680f100ae1c9402d8c670a72157c44388891032) (q (ReplayFast.packedGroup 2 0x7c0c680050002005a00fc0010175007600080948033000403c400f80023cd2006c00121b5002e00090de8013000443640078002083a002cd390003013c00290ed000100160ac801100034c2c0004003861e080c0eb91490b120102000c00101f2000c0268001205204643718b8507be0bdc00d831302a2) (ReplayFast.packedGroup 1 0x16000400a800f061e2fec00d91872052004400688ab0006007473440018036003400580b9000e0024814801500324b740258013009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29383 : (runProg 6 (evenMask 217) (s29383,get4 s29383 0) p29383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h76 h82 h84 h88 h90 h102 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5146,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1867 u68 68),(R Z5789 u102 102),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2699 u84 84),(R (R Z7311 u24 24) u88 88),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1126 u88 88),(R Z5265 u84 84),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2107,(R (R Z6380 u24 24) u88 88),Z2107,Z2107⟩,⟨(R Z2908 u88 88),(R (R Z7530 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4377 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,⟨Z2241,(R Z6747 u68 68),Z2241,Z2241⟩,⟨Z3108,(R Z7754 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z676,Z4876,Z676,Z676⟩,⟨(R Z1630 u24 24),(R Z5575 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),Z6979,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3589,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z940,Z5176,Z940,Z940⟩,⟨(R Z1922 u102 102),Z5914,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z273,Z3799,Z273,Z273⟩,⟨Z1254,(R Z5295 u84 84),Z1254,Z1254⟩,⟨Z2138,Z6428,Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R (R (R Z7549 u24 24) u40 40) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4754 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1456,Z5466,Z1456,Z1456⟩,⟨(R Z2318 u47 47),(R (R (R Z6802 u24 24) u68 68) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7801 u40 40),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z705,(R Z5070 u84 84),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5640,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R Z7018 u40 40),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5208 u84 84) u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨(R Z2802 u102 102),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,(R Z5333 u90 90),Z1300,Z1300⟩,⟨Z2154,Z6596,Z2154,Z2154⟩,⟨(R u126 Z3008 126),(R (R Z7565 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4788,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1501,(R Z5511 u90 90),Z1501,Z1501⟩,⟨Z2355,(R Z6854 u68 68),Z2355,Z2355⟩,⟨(R u126 Z3215 126),Z7852,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z723,Z5091,Z723,Z723⟩,⟨Z1772,(R Z5717 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2633 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3682,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,(R Z5235 u84 84),Z1076,Z1076⟩,⟨Z2028,Z6312,Z2028,Z2028⟩,⟨Z2855,(R (R Z7513 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,⟨Z1369,Z5371,Z1369,Z1369⟩,⟨(R Z2185 u108 108),(R Z6684 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3068,(R Z7692 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),(R Z4823 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1541 126),(R Z5540 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6949 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z750 79),(R Z5113 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨Z2668,Z7134,Z2668,Z2668⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5152,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5800 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z251,Z3761,Z251,Z251⟩,⟨(R Z1154 u24 24),(R Z5271 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2113,(R (R Z6388 u24 24) u88 88),Z2113,Z2113⟩,⟨Z2912,(R (R Z7536 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4416 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z5429 u90 90),Z1409,Z1409⟩,⟨(R u48 Z2248 48),(R Z6783 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3118 u108 108),Z7758,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z685,(R Z5057 u84 84),Z685,Z685⟩,⟨(R Z1653 u88 88),Z5598,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2541,Z6993,Z2541,Z2541⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R Z5194 u84 84) u90 90),Z961,Z961⟩,⟨Z1931,(R Z6000 u68 68),Z1931,Z1931⟩,⟨(R Z2775 u62 62),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨Z284,Z3816,Z284,Z284⟩,⟨Z1274,(R Z5304 u84 84),Z1274,Z1274⟩,⟨Z2142,(R Z6516 u108 108),Z2142,Z2142⟩,⟨Z2981,(R (R Z7553 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z486 76),Z4761,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1479,(R Z5476 u102 102),Z1479,Z1479⟩,⟨Z2330,(R Z6819 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z7823 u40 40) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,Z5075,Z710,Z710⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7030 u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1048,(R Z5215 u84 84),Z1048,Z1048⟩,⟨(R (R Z2001 u40 40) u47 47),Z6156,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z2814 63),(R (R Z7500 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1309 u18 18),(R Z5338 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2167,(R Z6612 u108 108),Z2167,Z2167⟩,⟨(R u63 Z3025 63),(R Z7625 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4797,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1508,(R Z5522 u90 90),Z1508,Z1508⟩,⟨(R u126 Z2380 126),(R (R Z6875 u68 68) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3220 126)⟩,⟨⟨(R u15 Z731 15),Z5096,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R Z5722 u102 102),Z1796,Z1796⟩,⟨Z2645,(R (R Z7089 u24 24) u88 88),Z2645,Z2645⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R Z5244 u84 84),Z1096,Z1096⟩,⟨Z2066,Z6336,Z2066,Z2066⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7518 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4161,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,Z5379,Z1376,Z1376⟩,⟨Z2191,Z6712,Z2191,Z2191⟩,⟨Z3086,(R Z7726 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),Z4838,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5546 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z754 79),Z5127,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,(R Z5754 u102 102),Z1827,Z1827⟩,⟨Z2673,Z7159,Z2673,Z2673⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5159 u102 102),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1896,(R Z5814 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2727 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z262,Z3765,Z262,Z262⟩,⟨(R Z1177 u88 88),(R (R Z5278 u84 84) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,(R (R Z6393 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u113 Z2940 113),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4525,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,Z5441,Z1427,Z1427⟩,⟨(R u48 Z2259 48),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3122 u108 108),(R Z7762 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z691,(R Z5061 u84 84),Z691,Z691⟩,⟨(R Z1657 u88 88),Z5605,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z6998,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5198 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1941,(R (R Z6048 u24 24) u88 88),Z1941,Z1941⟩,⟨(R Z2779 u62 62),Z7444,(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨Z294,Z3828,Z294,Z294⟩,⟨(R (R Z1286 u81 81) u90 90),Z5317,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2146,(R Z6552 u108 108),Z2146,Z2146⟩,⟨(R Z2990 u62 62),(R (R (R Z7557 u24 24) u88 88) u108 108),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4770 u84 84) u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1492,Z5488,Z1492,Z1492⟩,⟨Z2343,(R Z6836 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z7833 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R Z5079 u102 102),Z715,Z715⟩,⟨Z1752,Z5688,Z1752,Z1752⟩,⟨(R u49 Z2597 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,(R (R Z5224 u84 84) u90 90),Z1057,Z1057⟩,⟨Z2007,Z6256,Z2007,Z2007⟩,⟨(R u127 Z2837 127),(R (R Z7504 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3871,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨Z2171,(R Z6632 u40 40),Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z7641,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4807,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1517,(R Z5530 u90 90),Z1517,Z1517⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6918 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u126 Z3224 126)⟩,⟨⟨(R u79 Z742 79),(R Z5103 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z5729,Z1800,Z1800⟩,⟨Z2655,(R (R Z7093 u24 24) u88 88),Z2655,Z2655⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5255 u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2079 u102 102),(R (R Z6354 u24 24) u88 88),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2888,(R (R Z7522 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4209 u84 84),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1390,(R Z5387 u102 102),Z1390,Z1390⟩,⟨(R Z2211 u47 47),(R Z6721 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3093,Z7739,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z648 79),Z4852,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5553 u90 90) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z761 15),Z5135,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R Z5759 u102 102),Z1834,Z1834⟩,⟨Z2684,(R Z7165 u108 108),Z2684,Z2684⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5165,Z922,Z922⟩,⟨Z1913,Z5845,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z7368,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z268,Z3774,Z268,Z268⟩,⟨Z1235,(R (R Z5283 u84 84) u102 102),Z1235,Z1235⟩,⟨Z2134,(R (R Z6400 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u113 Z2952 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,(R Z4593 u102 102),Z459,Z459⟩,⟨Z1447,Z5457,Z1447,Z1447⟩,⟨Z2303,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R Z7788 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z696,(R Z5065 u84 84),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5618 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z7011 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R Z5202 u84 84),Z979,Z979⟩,⟨(R Z1946 u40 40),(R (R Z6116 u24 24) u88 88),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 Z2790 126),(R (R Z7489 u24 24) u88 88),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R Z298 u102 102),Z3832,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1292,(R Z5329 u90 90),Z1292,Z1292⟩,⟨Z2150,Z6572,Z2150,Z2150⟩,⟨(R u126 Z2997 126),(R (R Z7561 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4781 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z5496,Z1496,Z1496⟩,⟨Z2348,(R (R Z6843 u68 68) u108 108),Z2348,Z2348⟩,⟨(R u126 Z3211 126),Z7841,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z719,Z5083,Z719,Z719⟩,⟨(R Z1761 u102 102),Z5711,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3353⟩⟩,⟨⟨⟨Z154,Z3668,Z154,Z154⟩,⟨(R Z1071 u81 81),(R (R Z5229 u84 84) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R Z7509 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,(R Z5364 u102 102),Z1363,Z1363⟩,⟨Z2181,Z6660,Z2181,Z2181⟩,⟨(R u127 Z3057 127),(R Z7653 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4815 u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1534,(R Z5535 u90 90),Z1534,Z1534⟩,⟨(R u48 Z2466 48),(R (R Z6932 u24 24) u88 88),(R u48 Z2466 48),(R u48 Z2466 48)⟩,(R u126 Z3228 126)⟩,⟨⟨(R u79 Z746 79),(R Z5108 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,Z5735,Z1814,Z1814⟩,⟨Z2664,Z7127,Z2664,Z2664⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3729,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,(R Z5260 u84 84),Z1112,Z1112⟩,⟨Z2083,(R (R Z6362 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2899,(R (R (R Z7526 u24 24) u88 88) u108 108),Z2899,Z2899⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4257 u90 90),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1395,Z5400,Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R Z6729 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3097,Z7746,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z659 79),(R Z4859 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5564 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6969,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5141,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1847,Z5772,Z1847,Z1847⟩,⟨(R Z2695 u84 84),(R (R Z7307 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5148 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5796 u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2700,(R (R Z7312 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨Z1129,(R Z5266 u84 84),Z1129,Z1129⟩,⟨Z2108,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2108,Z2108⟩,⟨(R Z2909 u88 88),(R (R (R Z7532 u24 24) u40 40) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4379 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z5420 u90 90),Z1403,Z1403⟩,⟨(R u48 Z2243 48),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3110,Z7755,Z3110,Z3110⟩⟩,⟨⟨Z677,Z4884,Z677,Z677⟩,⟨(R Z1631 u24 24),(R Z5579 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6980,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z941,Z5185,Z941,Z941⟩,⟨Z1923,(R Z5960 u68 68),Z1923,Z1923⟩,⟨Z2750,(R (R Z7400 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z275,Z3810,Z275,Z275⟩,⟨Z1259,(R Z5296 u84 84),Z1259,Z1259⟩,⟨Z2139,Z6436,Z2139,Z2139⟩,⟨Z2965,(R (R (R Z7550 u24 24) u40 40) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z483 u12 12),Z4757,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1470,(R Z5473 u102 102),Z1470,Z1470⟩,⟨(R Z2319 u47 47),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7810 u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z706,(R Z5071 u84 84),Z706,Z706⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7020 u40 40),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5211 u84 84),Z1023,Z1023⟩,⟨Z1990,(R Z6144 u40 40),Z1990,Z1990⟩,⟨Z2806,(R (R Z7497 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R Z5334 u90 90),Z1301,Z1301⟩,⟨Z2155,Z6600,Z2155,Z2155⟩,⟨(R Z3015 u90 90),(R (R Z7566 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4789,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1502,(R Z5514 u90 90),Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R Z6861 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u126 Z3216 126)⟩,⟨⟨(R u15 Z726 15),(R Z5093 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,(R Z5718 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3376⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3683,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1084,(R Z5236 u84 84),Z1084,Z1084⟩,⟨Z2029,Z6320,Z2029,Z2029⟩,⟨Z2859,(R (R Z7514 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z354,Z4127,Z354,Z354⟩,⟨Z1370,(R Z5373 u102 102),Z1370,Z1370⟩,⟨(R Z2186 u108 108),(R Z6688 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,Z7694,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),(R Z4824 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u126 Z1542 126),(R (R Z5542 u90 90) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6950 u24 24) u88 88),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z751 79),Z5116,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,Z5744,Z1821,Z1821⟩,⟨Z2670,Z7135,Z2670,Z2670⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5155,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R Z5802 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z256,Z3762,Z256,Z256⟩,⟨Z1168,(R Z5274 u84 84),Z1168,Z1168⟩,⟨Z2115,(R (R Z6389 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u49 Z2920 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5434 u102 102),Z1412,Z1412⟩,⟨Z2250,(R Z6784 u68 68),Z2250,Z2250⟩,⟨Z3119,(R Z7759 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z688,(R Z5058 u84 84),Z688,Z688⟩,⟨(R Z1654 u88 88),(R Z5599 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2542 49),(R Z6994 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3602,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R Z5195 u84 84),Z962,Z962⟩,⟨Z1932,(R Z6016 u68 68),Z1932,Z1932⟩,⟨Z2776,(R (R Z7408 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z285,Z3817,Z285,Z285⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5305 u84 84),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2143,Z6536,Z2143,Z2143⟩,⟨(R Z2986 u62 62),(R (R Z7554 u24 24) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u76 Z489 76),Z4765,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1480,(R Z5478 u102 102),Z1480,Z1480⟩,⟨Z2339,(R Z6826 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z7824 u40 40) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z5076,Z712,Z712⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨Z2594,Z7032,Z2594,Z2594⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1051,(R Z5220 u84 84),Z1051,Z1051⟩,⟨(R (R Z2002 u40 40) u47 47),Z6164,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z2815 63),(R (R Z7501 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,Z5341,Z1311,Z1311⟩,⟨Z2168,Z6616,Z2168,Z2168⟩,⟨(R u63 Z3031 63),Z7633,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4804 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1511,(R (R Z5523 u90 90) u102 102),Z1511,Z1511⟩,⟨Z2381,(R (R Z6876 u68 68) u108 108),Z2381,Z2381⟩,(R u126 Z3221 126)⟩,⟨⟨(R u15 Z732 15),Z5099,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R Z5723 u102 102),Z1797,Z1797⟩,⟨Z2647,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2647,Z2647⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3697,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5245 u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2075,Z6344,Z2075,Z2075⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7519 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4163,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1377,Z5380,Z1377,Z1377⟩,⟨Z2197,(R Z6715 u68 68),Z2197,Z2197⟩,⟨Z3087,Z7728,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z645 79),Z4842,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5549 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z755 79),Z5128,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,(R Z5755 u102 102),Z1828,Z1828⟩,⟨Z2678,Z7160,Z2678,Z2678⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z5160 u102 102),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨(R u113 Z2731 113),Z7330,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z263,Z3767,Z263,Z263⟩,⟨(R Z1179 u88 88),(R (R Z5279 u84 84) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R (R Z6394 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u113 Z2943 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4527,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1430 76),Z5447,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2266 u12 12),(R (R (R Z6795 u24 24) u68 68) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3123 u108 108),Z7764,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z693,(R Z5062 u84 84),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6999,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3616,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5199 u84 84) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1942,Z6108,Z1942,Z1942⟩,⟨(R u126 Z2781 126),Z7445,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R Z295 u102 102),Z3829,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1287 u81 81),Z5320,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2147,Z6556,Z2147,Z2147⟩,⟨(R Z2991 u62 62),(R (R (R Z7558 u24 24) u88 88) u108 108),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4773 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1493,Z5489,Z1493,Z1493⟩,⟨Z2344,(R Z6840 u68 68),Z2344,Z2344⟩,⟨(R u126 Z3208 126),(R Z7835 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z716,Z5080,Z716,Z716⟩,⟨Z1753,Z5690,Z1753,Z1753⟩,⟨(R u49 Z2598 49),Z7058,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3328⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3661,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1058,(R (R Z5225 u84 84) u90 90),Z1058,Z1058⟩,⟨Z2009,(R Z6276 u108 108),Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1349,Z5356,Z1349,Z1349⟩,⟨Z2172,(R (R Z6636 u40 40) u108 108),Z2172,Z2172⟩,⟨(R u127 Z3050 127),Z7644,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4810,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1525 u62 62),(R Z5532 u90 90),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6919,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u126 Z3225 126)⟩,⟨⟨(R u79 Z743 79),(R Z5104 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5730,Z1809,Z1809⟩,⟨Z2658,(R (R Z7094 u24 24) u88 88),Z2658,Z2658⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1107 82),(R Z5256 u84 84),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6357 u24 24) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2891,(R (R Z7523 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z401 u68 68),(R Z4211 u84 84),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1392,(R Z5388 u102 102),Z1392,Z1392⟩,⟨(R Z2212 u47 47),(R Z6723 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3094,(R Z7741 u40 40),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z656 79),Z4854,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5554 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5138,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1838,Z5766,Z1838,Z1838⟩,⟨Z2685,Z7169,Z2685,Z2685⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,Z5170,Z925,Z925⟩,⟨(R Z1918 u102 102),Z5850,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z7387,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z270,Z3793,Z270,Z270⟩,⟨Z1236,(R Z5285 u84 84),Z1236,Z1236⟩,⟨Z2135,Z6406,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z465,(R Z4751 u84 84),Z465,Z465⟩,⟨Z1452,Z5459,Z1452,Z1452⟩,⟨Z2304,(R (R (R (R Z6799 u24 24) u40 40) u68 68) u88 88),Z2304,Z2304⟩,⟨(R u63 Z3139 63),(R Z7789 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z697,(R Z5066 u84 84),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z7012,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3620,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,(R Z5203 u84 84),Z980,Z980⟩,⟨(R Z1947 u40 40),Z6120,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2792,(R (R Z7490 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R Z299 u102 102),Z3842,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1294,(R Z5330 u90 90),Z1294,Z1294⟩,⟨Z2151,(R Z6576 u40 40),Z2151,Z2151⟩,⟨(R u126 Z3002 126),(R (R Z7562 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4782 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1497,Z5497,Z1497,Z1497⟩,⟨(R u48 Z2349 48),(R Z6846 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u126 Z3212 126),(R Z7844 u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z720,Z5085,Z720,Z720⟩,⟨(R Z1763 u102 102),Z5712,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3355⟩⟩,⟨⟨⟨Z160,Z3672,Z160,Z160⟩,⟨(R Z1072 u81 81),(R (R Z5230 u84 84) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2024,(R (R Z6294 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u127 Z2849 127),(R (R Z7510 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z5366,Z1364,Z1364⟩,⟨Z2182,Z6668,Z2182,Z2182⟩,⟨(R u127 Z3061 127),(R Z7655 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4817 u90 90) u102 102),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u126 Z1535 126),(R Z5536 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2467 48),(R (R Z6946 u24 24) u88 88),(R u48 Z2467 48),(R u48 Z2467 48)⟩,(R u126 Z3229 126)⟩,⟨⟨(R u79 Z747 79),(R Z5109 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨Z2665,Z7131,Z2665,Z2665⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1119 82),(R Z5261 u84 84),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2084,(R (R Z6364 u24 24) u88 88),Z2084,Z2084⟩,⟨Z2902,(R (R Z7527 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4259 u90 90),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1396,Z5405,Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R (R Z7749 u40 40) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),(R Z4869 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z5567 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),Z6972,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5142,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1850,Z5774,Z1850,Z1850⟩,⟨(R Z2696 u84 84),(R (R Z7308 u24 24) u88 88),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z5150,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5797 u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2701 49),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R Z1151 u24 24),(R (R Z5268 u84 84) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2110,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2110,Z2110⟩,⟨(R Z2910 u88 88),(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4393 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R (R Z5422 u90 90) u102 102),Z1405,Z1405⟩,⟨Z2245,(R Z6777 u68 68),Z2245,Z2245⟩,⟨Z3112,Z7756,Z3112,Z3112⟩⟩,⟨⟨Z678,Z4886,Z678,Z678⟩,⟨Z1644,(R Z5584 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2537 113),Z6990,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5190,Z943,Z943⟩,⟨Z1929,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1929,Z1929⟩,⟨Z2753,(R (R Z7401 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z276,Z3811,Z276,Z276⟩,⟨Z1260,(R Z5300 u84 84),Z1260,Z1260⟩,⟨Z2140,Z6444,Z2140,Z2140⟩,⟨Z2969,(R (R (R Z7551 u24 24) u40 40) u88 88),Z2969,Z2969⟩⟩,⟨⟨Z484,Z4758,Z484,Z484⟩,⟨Z1471,(R Z5474 u102 102),Z1471,Z1471⟩,⟨Z2326,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2326,Z2326⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7811 u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z707,Z5073,Z707,Z707⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨(R u113 Z2575 113),(R Z7027 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5212 u84 84),Z1025,Z1025⟩,⟨(R (R Z1998 u40 40) u47 47),Z6148,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u63 Z2808 63),(R (R Z7498 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,(R Z5335 u90 90),Z1304,Z1304⟩,⟨Z2156,(R Z6604 u40 40),Z2156,Z2156⟩,⟨Z3018,Z7567,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4792,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z5519 u90 90),Z1503,Z1503⟩,⟨(R u48 Z2361 48),(R (R Z6867 u40 40) u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u126 Z3217 126)⟩,⟨⟨(R u15 Z727 15),Z5094,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R Z5719 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2635 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3378⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3684,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1085,(R Z5237 u84 84),Z1085,Z1085⟩,⟨Z2062,Z6328,Z2062,Z2062⟩,⟨Z2870,(R (R (R Z7515 u24 24) u40 40) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4153 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,Z5374,Z1371,Z1371⟩,⟨(R Z2188 u108 108),Z6696,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3080,Z7696,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z630 15),Z4827,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u126 Z1546 126),(R Z5544 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6951 u24 24) u88 88),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z752 79),(R Z5118 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨Z2671,Z7136,Z2671,Z2671⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R Z5157 u102 102),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨Z1885,(R Z5805 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2717 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z258,Z3763,Z258,Z258⟩,⟨Z1171,(R Z5275 u84 84),Z1171,Z1171⟩,⟨Z2116,(R (R Z6390 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u49 Z2921 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4517 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1418 u12 12),Z5436,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 Z2253 48),(R Z6790 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3120 u108 108),(R Z7760 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z689,(R (R Z5059 u84 84) u90 90),Z689,Z689⟩,⟨Z1655,Z5601,Z1655,Z1655⟩,⟨(R u49 Z2543 49),(R Z6996 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5196 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1933,(R (R Z6045 u24 24) u88 88),Z1933,Z1933⟩,⟨(R Z2777 u62 62),(R (R Z7409 u24 24) u88 88),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5310 u84 84),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2144,Z6540,Z2144,Z2144⟩,⟨(R Z2988 u62 62),(R (R Z7555 u24 24) u88 88),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z492,Z4766,Z492,Z492⟩,⟨Z1481,(R Z5479 u102 102),Z1481,Z1481⟩,⟨Z2340,(R Z6829 u68 68),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R Z7825 u40 40) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,Z5077,Z713,Z713⟩,⟨Z1736,Z5660,Z1736,Z1736⟩,⟨(R u49 Z2595 49),Z7033,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1052,(R (R Z5222 u84 84) u90 90),Z1052,Z1052⟩,⟨Z2004,Z6168,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R (R Z7502 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1314 u18 18),Z5342,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2169,Z6624,Z2169,Z2169⟩,⟨(R u63 Z3037 63),Z7634,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4805,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,(R Z5525 u90 90),Z1512,Z1512⟩,⟨(R u126 Z2384 126),(R Z6881 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3222 126)⟩,⟨⟨(R u15 Z735 15),Z5100,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,Z5725,Z1798,Z1798⟩,⟨Z2652,(R (R Z7091 u24 24) u88 88),Z2652,Z2652⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3699,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5247 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6348,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7520 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z383,(R Z4189 u84 84),Z383,Z383⟩,⟨Z1382,(R Z5383 u102 102),Z1382,Z1382⟩,⟨Z2198,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2198,Z2198⟩,⟨Z3091,Z7732,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),Z4849,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5551 u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2513 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z757 79),(R Z5129 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1832,(R Z5756 u102 102),Z1832,Z1832⟩,⟨Z2679,Z7161,Z2679,Z2679⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5162 u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1911,Z5838,Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z7356,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z265,Z3769,Z265,Z265⟩,⟨(R Z1180 u88 88),(R (R Z5280 u84 84) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R (R Z6396 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u113 Z2946 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4545,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),Z5454,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨Z3124,Z7765,Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z5063 u84 84),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z7006,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u81 81),(R Z5200 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1943,Z6112,Z1943,Z1943⟩,⟨Z2783,Z7450,Z2783,Z2783⟩⟩,⟨⟨(R Z296 u102 102),Z3830,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1289,(R Z5327 u90 90),Z1289,Z1289⟩,⟨Z2148,Z6564,Z2148,Z2148⟩,⟨(R u126 Z2992 126),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4775 u84 84) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1494,Z5491,Z1494,Z1494⟩,⟨Z2345,(R (R Z6841 u40 40) u68 68),Z2345,Z2345⟩,⟨(R u126 Z3209 126),(R Z7836 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z717,Z5081,Z717,Z717⟩,⟨(R Z1759 u102 102),(R Z5708 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2610 49),Z7062,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3351⟩⟩,⟨⟨⟨Z147,Z3665,Z147,Z147⟩,⟨Z1063,(R (R (R Z5226 u84 84) u90 90) u102 102),Z1063,Z1063⟩,⟨Z2010,Z6280,Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R (R Z7506 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1350,Z5360,Z1350,Z1350⟩,⟨Z2179,(R Z6654 u108 108),Z2179,Z2179⟩,⟨(R u127 Z3051 127),Z7649,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4811,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1528,(R (R Z5533 u90 90) u102 102),Z1528,Z1528⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6920,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u126 Z3226 126)⟩,⟨⟨(R u79 Z744 79),(R Z5105 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,Z5732,Z1812,Z1812⟩,⟨Z2660,Z7118,Z2660,Z2660⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3725,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1108 82),(R Z5258 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2081 u112 112),(R (R Z6358 u24 24) u88 88),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2896,(R (R (R Z7524 u24 24) u40 40) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4217 u84 84) u102 102),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1393,Z5394,Z1393,Z1393⟩,⟨(R Z2214 u47 47),(R (R Z6724 u40 40) u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3095,(R Z7743 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z657 79),Z4856,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5556 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z766 15),(R Z5139 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1843 u40 40),Z5768,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2687,Z7171,Z2687,Z2687⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z5173,Z926,Z926⟩,⟨(R Z1919 u102 102),Z5855,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z7395,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z271,Z3794,Z271,Z271⟩,⟨Z1238,(R Z5289 u84 84),Z1238,Z1238⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,Z4752,Z478,Z478⟩,⟨Z1454,Z5462,Z1454,Z1454⟩,⟨(R Z2316 u47 47),(R (R (R Z6800 u24 24) u68 68) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7798 u40 40) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R Z5067 u84 84),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7014,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z990,(R Z5205 u84 84),Z990,Z990⟩,⟨(R Z1950 u40 40),Z6132,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2794 126),(R (R Z7491 u24 24) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1295,(R (R Z5331 u90 90) u102 102),Z1295,Z1295⟩,⟨Z2152,(R Z6584 u108 108),Z2152,Z2152⟩,⟨(R u126 Z3003 126),(R (R Z7563 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4784,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,Z5506,Z1499,Z1499⟩,⟨(R u48 Z2350 48),(R Z6847 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u126 Z3213 126),(R Z7845 u108 108),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z721,Z5086,Z721,Z721⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3357⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1074 u81 81),(R (R Z5232 u84 84) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2025,(R (R Z6296 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u127 Z2850 127),(R (R Z7511 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,Z5368,Z1366,Z1366⟩,⟨(R Z2183 u108 108),Z6672,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),Z7665,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4819 u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u126 Z1536 126),(R Z5537 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z6947 u24 24) u88 88),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z748 79),(R Z5110 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨Z2666,(R Z7132 u108 108),Z2666,Z2666⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1120 82),(R Z5262 u84 84),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2095,(R (R Z6372 u24 24) u88 88),Z2095,Z2095⟩,⟨Z2906,(R (R Z7528 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z408 1),Z4341,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1398,Z5406,Z1398,Z1398⟩,⟨(R Z2238 u108 108),(R Z6738 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,(R Z7750 u40 40),Z3101,Z3101⟩⟩,⟨⟨Z669,(R Z4871 u102 102),Z669,Z669⟩,⟨(R Z1628 u24 24),(R Z5569 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2528 113),Z6974,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z786 79),Z5143,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨(R Z2697 u84 84),(R (R Z7309 u24 24) u88 88),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5151,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5799 u102 102),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2705 49),(R (R Z7314 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z249,Z3760,Z249,Z249⟩,⟨(R Z1153 u24 24),(R Z5270 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2112,(R (R Z6386 u24 24) u88 88),Z2112,Z2112⟩,⟨(R Z2911 u88 88),(R (R Z7535 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4395 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5424 u90 90),Z1407,Z1407⟩,⟨(R u48 Z2247 48),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,Z7757,Z3115,Z3115⟩⟩,⟨⟨Z679,Z4887,Z679,Z679⟩,⟨Z1645,Z5587,Z1645,Z1645⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6992,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R Z5193 u84 84),Z960,Z960⟩,⟨Z1930,(R Z5992 u68 68),Z1930,Z1930⟩,⟨Z2769,(R (R (R Z7404 u24 24) u40 40) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z281,Z3813,Z281,Z281⟩,⟨Z1273,(R Z5301 u84 84),Z1273,Z1273⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨Z2980,(R (R (R Z7552 u24 24) u88 88) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R Z485 u12 12),(R Z4759 u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1478,(R Z5475 u102 102),Z1478,Z1478⟩,⟨Z2329,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2329,Z2329⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7813,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z708,(R Z5074 u90 90),Z708,Z708⟩,⟨Z1733,(R Z5654 u102 102),Z1733,Z1733⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7029 u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,(R (R Z5213 u84 84) u102 102),Z1046,Z1046⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6152 u108 108),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u63 Z2811 63),(R (R Z7499 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1307,(R Z5337 u90 90),Z1307,Z1307⟩,⟨Z2159,Z6608,Z2159,Z2159⟩,⟨(R u63 Z3024 63),(R Z7616 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4796,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,(R Z5521 u90 90),Z1506,Z1506⟩,⟨(R u48 Z2363 48),(R Z6873 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u126 Z3219 126)⟩,⟨⟨(R u15 Z728 15),Z5095,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R Z5720 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3380⟩⟩,⟨⟨⟨Z194,Z3686,Z194,Z194⟩,⟨Z1086,(R (R Z5238 u84 84) u102 102),Z1086,Z1086⟩,⟨Z2063,(R Z6332 u108 108),Z2063,Z2063⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7517 u24 24) u88 88) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4155 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨Z2189,Z6700,Z2189,Z2189⟩,⟨Z3085,(R Z7724 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z631 15),Z4836,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1547 u90 90),(R Z5545 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2509 49),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z753 79),Z5120,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,Z5750,Z1826,Z1826⟩,⟨Z2672,(R Z7158 u108 108),Z2672,Z2672⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R Z5158 u102 102),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨Z1894,(R Z5809 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3764,Z261,Z261⟩,⟨(R Z1176 u88 88),(R (R Z5277 u84 84) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R (R Z6392 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R (R (R Z7539 u24 24) u40 40) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4519 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1426 76),Z5440,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2254 48),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3121 u108 108),(R Z7761 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z690,(R Z5060 u84 84),Z690,Z690⟩,⟨(R Z1656 u88 88),Z5603,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2544 49),Z6997,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5197 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1934,(R (R Z6046 u24 24) u88 88),Z1934,Z1934⟩,⟨(R Z2778 u62 62),(R (R Z7410 u24 24) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5313 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2145,Z6548,Z2145,Z2145⟩,⟨Z2989,(R (R Z7556 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z496 76),(R Z4768 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1482,Z5481,Z1482,Z1482⟩,⟨Z2342,(R (R Z6834 u68 68) u108 108),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z7828 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,Z5078,Z714,Z714⟩,⟨Z1737,Z5661,Z1737,Z1737⟩,⟨(R u49 Z2596 49),Z7036,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1053,(R (R Z5223 u84 84) u90 90),Z1053,Z1053⟩,⟨Z2006,(R (R Z6238 u24 24) u88 88),Z2006,Z2006⟩,⟨(R u127 Z2834 127),(R (R Z7503 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z5349,Z1341,Z1341⟩,⟨Z2170,Z6628,Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z7637,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4806,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1514,(R Z5529 u90 90),Z1514,Z1514⟩,⟨(R u126 Z2393 126),(R (R Z6887 u24 24) u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3223 126)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5102 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1799,Z5727,Z1799,Z1799⟩,⟨Z2654,(R (R Z7092 u24 24) u88 88),Z2654,Z2654⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3703,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5249 u84 84) u102 102),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z6350 u24 24) u88 88),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2886,(R (R Z7521 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z394,(R Z4191 u84 84),Z394,Z394⟩,⟨Z1388,(R Z5385 u102 102),Z1388,Z1388⟩,⟨(R Z2210 u47 47),(R Z6719 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3092,(R Z7736 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z647 79),(R Z4850 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5552 u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z760 15),Z5131,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1833,(R Z5758 u102 102),Z1833,Z1833⟩,⟨Z2681,Z7162,Z2681,Z2681⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5163 u102 102),Z917,Z917⟩,⟨Z1912,Z5841,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z7361,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z267,Z3773,Z267,Z267⟩,⟨Z1181,(R (R Z5282 u84 84) u102 102),Z1181,Z1181⟩,⟨Z2133,(R (R Z6398 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4547,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5455 u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2300,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3136 63),Z7767,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z695,(R (R Z5064 u84 84) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5615,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R Z7009 u40 40),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3618,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,(R Z5201 u84 84),Z978,Z978⟩,⟨Z1944,(R (R Z6114 u24 24) u88 88),Z1944,Z1944⟩,⟨(R u126 Z2788 126),Z7458,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R Z297 u102 102),Z3831,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1291,(R Z5328 u90 90),Z1291,Z1291⟩,⟨Z2149,Z6568,Z2149,Z2149⟩,⟨Z2994,(R (R (R Z7560 u24 24) u88 88) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z524 15),(R Z4777 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,Z5492,Z1495,Z1495⟩,⟨Z2347,(R Z6842 u68 68),Z2347,Z2347⟩,⟨(R u126 Z3210 126),Z7839,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z718,Z5082,Z718,Z718⟩,⟨(R Z1760 u102 102),Z5710,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2621 113),Z7067,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩⟩,⟨⟨⟨Z153,Z3666,Z153,Z153⟩,⟨(R Z1070 u81 81),(R (R Z5228 u84 84) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2015,Z6288,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1351,Z5363,Z1351,Z1351⟩,⟨Z2180,(R Z6656 u108 108),Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z7650,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4813 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u126 Z1530 126),(R Z5534 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6929,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u126 Z3227 126)⟩,⟨⟨(R u79 Z745 79),(R (R Z5106 u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z5733,Z1813,Z1813⟩,⟨Z2661,(R Z7123 u108 108),Z2661,Z2661⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3726,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1109 82),(R (R Z5259 u84 84) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z6360 u24 24) u88 88),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2897,(R (R Z7525 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4219 u84 84) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,Z5398,Z1394,Z1394⟩,⟨Z2229,(R Z6728 u68 68),Z2229,Z2229⟩,⟨Z3096,Z7744,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z658 79),Z4857,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5557 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6964 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5140,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1845,Z5771,Z1845,Z1845⟩,⟨Z2690,(R (R Z7293 u24 24) u88 88),Z2690,Z2690⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5175,Z935,Z935⟩,⟨(R Z1920 u102 102),Z5860,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z272,Z3797,Z272,Z272⟩,⟨Z1241,(R Z5292 u84 84),Z1241,Z1241⟩,⟨Z2137,Z6420,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R (R Z7548 u24 24) u40 40) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4753,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1455,(R Z5464 u102 102),Z1455,Z1455⟩,⟨(R Z2317 u47 47),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3149 u62 62),(R Z7799 u40 40),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z704,(R Z5068 u84 84),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5636,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z7017 u40 40) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z995 u24 24),(R Z5206 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u126 Z2797 126),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1298,(R Z5332 u90 90),Z1298,Z1298⟩,⟨Z2153,Z6588,Z2153,Z2153⟩,⟨Z3005,(R (R Z7564 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4785 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,(R Z5510 u90 90),Z1500,Z1500⟩,⟨(R u48 Z2352 48),(R (R Z6851 u68 68) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u126 Z3214 126),(R Z7848 u108 108),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z722,(R Z5088 u90 90),Z722,Z722⟩,⟨Z1770,Z5715,Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3359⟩⟩,⟨⟨⟨Z164,Z3680,Z164,Z164⟩,⟨(R Z1075 u81 81),(R (R Z5233 u84 84) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2027,Z6300,Z2027,Z2027⟩,⟨(R u127 Z2852 127),(R (R Z7512 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3886,Z349,Z349⟩,⟨Z1367,Z5370,Z1367,Z1367⟩,⟨(R Z2184 u108 108),(R Z6676 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),Z7685,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4821 u90 90),Z618,Z618⟩,⟨Z1540,(R Z5539 u90 90),Z1540,Z1540⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R Z6948 u24 24) u88 88),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z749 79),(R Z5112 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5740,Z1818,Z1818⟩,⟨Z2667,Z7133,Z2667,Z2667⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3738,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1121 82),(R Z5263 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2096,(R (R (R Z6374 u24 24) u40 40) u88 88),Z2096,Z2096⟩,⟨(R Z2907 u88 88),(R (R Z7529 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z4343,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1399,Z5409,Z1399,Z1399⟩,⟨(R Z2240 u108 108),(R Z6742 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,(R Z7752 u40 40),Z3106,Z3106⟩⟩,⟨⟨Z671,(R Z4874 u102 102),Z671,Z671⟩,⟨Z1629,(R Z5570 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6978,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z787 79),Z5145,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5781,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2698 u84 84),(R (R Z7310 u24 24) u88 88),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29383 ok29383)
