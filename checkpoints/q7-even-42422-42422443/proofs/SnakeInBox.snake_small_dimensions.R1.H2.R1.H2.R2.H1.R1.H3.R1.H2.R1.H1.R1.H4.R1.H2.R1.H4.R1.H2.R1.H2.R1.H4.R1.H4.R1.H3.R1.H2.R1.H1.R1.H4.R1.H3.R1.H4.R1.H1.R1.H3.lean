import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s38910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 1098959680723877908) (lf 57349)) (node (lf 14832345229) (lf 1080943082922508304) (lf 14832345229) (lf 14832345229)) (node (lf 178127595151426) (lf 95663954772014) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 129757338239024) (lf 7315742795) (lf 7315742795))) (node (node (lf 13355901063) (lf 3359063) (lf 8707745998485074772004) (lf 13355901063)) (node (lf 100616656707719) (lf 9298140877041540218896) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 105561170116672) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 1099000918181838922) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301985295) (lf 113260637044803) (lf 828760199379959850) (lf 5301985295)) (node (lf 61026049810471) (lf 8053850136) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626072694811) (lf 860285394489851912) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615707) (lf 8707628889501600137224) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893637) (lf 100066497577014) (lf 1098993765584617520) (lf 1677893637)) (node (lf 135802102669463) (lf 1080949680529866780) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990819) (lf 860285396368900132) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 765688905688498188) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138823) (lf 3506485) (lf 7674755343157132083220) (lf 1138823)) (node (lf 1269911) (lf 7084306408210998558736) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 119858981978166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1099000916571226162) (lf 1941613) (lf 1941613))) (node (node (lf 11342520455) (lf 3539297) (lf 9003056033251550101540) (lf 11342520455)) (node (lf 26940786647049) (lf 85769960259608) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948559) (lf 14630518874) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143082815497) (lf 1134996725959720976) (lf 8707854088174666743850) (lf 18143082815497)) (node (lf 62126769446959) (lf 6862972507520915324956) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057693) (lf 1062954524547579912) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 882806691161735176) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13745439023113) (lf 13087801408) (lf 8560226096787239862322) (lf 13745439023113)) (node (lf 67623924883483) (lf 8855274917277769089064) (lf 67623924883483) (lf 67623924883483)) (node (lf 15638241445) (lf 1062954526426628132) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 9002812825677532119052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 6509830169) (lf 7084369458605781860368) (lf 6509830169) (lf 6509830169)) (node (lf 1908945) (lf 8855301948771138011194) (lf 1908945) (lf 1908945)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3285391) (lf 7674647266661679644710) (lf 9597722763)) (node (lf 1044928033423917192) (lf 95665565057048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309182611) (lf 131948912312406) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 6124985639985762959368) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 10939727896) (lf 114361557975088) (lf 114909770817677)) (node (lf 63225610002451) (lf 102265050841116) (lf 63225610002451) (lf 63225610002451)) (node (lf 70925010313297) (lf 1044940126306500620) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980549869) (lf 9002947931467330224136) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361555) (lf 1597536) (lf 936859785516154954) (lf 10537361555)) (node (lf 1581213) (lf 8855419032465845207080) (lf 1581213) (lf 1581213)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 9002947933666353479692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 828760198977306660) (lf 1006706695)) (node (lf 1466531) (lf 864770301345923088) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 9298239979323086733370) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 945864786217418822) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094371930122) (lf 3187075) (lf 8117504232420335550502) (lf 1206980094371930122)) (node (lf 15771984011) (lf 1080969471201902616) (lf 15771984011) (lf 15771984011)) (node (lf 16443482261) (lf 107764958093380) (lf 16443482261) (lf 16443482261)) (node (lf 7986896983) (lf 8560027915313891016712) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570453523) (lf 107212853477404) (lf 990900775847247920) (lf 5570453523)) (node (lf 169328146415636) (lf 10469965852) (lf 169328146415636) (lf 169328146415636)) (node (lf 876579) (lf 882810540257738772) (lf 876579) (lf 876579)) (node (lf 2105567) (lf 6272631652368769122316) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 1135026963804553306) (lf 8560280149878373056580) (lf 10477894764999764770828)) (node (lf 1441222253865320496) (lf 8855274920576303972398) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 108807751488355205487820840) (lf 122607492284464) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473693) (lf 7674593213570546450452) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 7674647256766074994708) (lf 548869)) (node (lf 270351) (lf 6715317483540607893520) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 95665565466670) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 105015709941810) (lf 7181262891) (lf 7181262891))) (node (node (lf 13745036271623) (lf 3539287) (lf 8707755005684329529380) (lf 13745036271623)) (node (lf 6715398561535624495238) (lf 1080943083460100112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297806) (lf 1135012667536113728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347177) (lf 1004423677142073424) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 756694357259911184) (lf 909828291207708714) (lf 13892722831)) (node (lf 131403384971431) (lf 138546787581976) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733373595) (lf 882810539452432392) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 891787497708060680) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 100066497855542) (lf 1062977062656868400) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 6862972514117985091624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 882810541331480612) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 8707628891700623392780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3506487) (lf 9002947938064399990804) (lf 1204363)) (node (lf 1237135) (lf 756683908678221840) (lf 1237135) (lf 1237135)) (node (lf 13356277897) (lf 138550679928886) (lf 13356277897) (lf 13356277897)) (node (lf 1639371844329750628) (lf 122608835559494) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11342585993) (lf 3309923) (lf 8560054953404329705510) (lf 11342585993)) (node (lf 101716168335525) (lf 864783491727163416) (lf 101716168335525) (lf 101716168335525)) (node (lf 131955422773392) (lf 16107044960) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255332403) (lf 5460866824533992112136) (lf 8255332403) (lf 8255332403))) (node (node (lf 44533509398541) (lf 107214866432024) (lf 101167015542832) (lf 44533509398541)) (node (lf 62125695639569) (lf 8043564128240474112028) (lf 62125695639569) (lf 62125695639569)) (node (lf 1567320846489067548) (lf 860277698176778252) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 990893082218823688) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1261025489527685140) (lf 105564055797824) (lf 8707908135768241799218) (lf 1261025489527685140)) (node (lf 11585104751532957843482) (lf 9298023796645367906344) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547813) (lf 1004396186532397094) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 990893082487259148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7674611236765148987428) (lf 4630814725)) (node (lf 10805813393) (lf 819734305072136208) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476048404616) (lf 119859250413626) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7584210991) (lf 1004417079266902084) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3482023) (lf 909828290939273254) (lf 11476787339)) (node (lf 32438747488267) (lf 1080963973643681816) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728709) (lf 119854821277786) (lf 1728709) (lf 1728709)) (node (lf 8389599349) (lf 7231790284410349322248) (lf 8389599349) (lf 8389599349))) (node (node (lf 936828446616682632) (lf 138546787147800) (lf 129754720993328) (lf 936828446616682632)) (node (lf 133603213631667) (lf 105563585773596) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450695200) (lf 1098983321835044876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 8707908112678497615880) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1597560) (lf 1098992670636671056) (lf 14698111123)) (node (lf 138551351525532) (lf 1080956277599633448) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040911047) (lf 882810541734133802) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 9003074034455920082956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 8560090981101837107236) (lf 2617368583)) (node (lf 15369314469) (lf 119856431841296) (lf 15369314469) (lf 15369314469)) (node (lf 44535523139655) (lf 12885688384) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 1044943978019749958) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537246859) (lf 3416479) (lf 8707908129171172032550) (lf 10537246859)) (node (lf 15906201765) (lf 704536) (lf 15906201765) (lf 15906201765)) (node (lf 47834326425623) (lf 122610311200831) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 747672308155727880) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 936859778536783920) (lf 14161191059)) (node (lf 1499191) (lf 9298086840443081441308) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 1004417076045676564) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 7453223273088327909388) (lf 2056415) (lf 2056415))) (node (node (lf 10478164980977407000588) (lf 138549404860512) (lf 9003056050843736145988) (lf 10478164980977407000588)) (node (lf 12953526433) (lf 864786791738638382) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860028456) (lf 107764957872176) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440927) (lf 7674611227969055965204) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 936849887495585812) (lf 155659)) (node (lf 188431) (lf 702640712478588944) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 1135002771931463726) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091))) (node (node (lf 22541666230281) (lf 3277149) (lf 7748569349845961801764) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 783712100156669976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 131955220676686) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107210014928) (lf 1044957723190165586) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892706439) (lf 10939924496) (lf 7453367404769078444074) (lf 13892706439)) (node (lf 1071961176664260774) (lf 7600815248872875294748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191345281055680184474) (lf 909832137216704520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 990866690986606600) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 13087752250) (lf 990893085037396018) (lf 1677910023)) (node (lf 106115288719529) (lf 8855220874082240544808) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693637) (lf 909832139095752740) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 891789696731316236) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3440955) (lf 747687701318516772) (lf 1597587)) (node (lf 8191210140627507527822) (lf 6715398548333900709904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 1135007169977696310) (lf 1630345) (lf 1630345)) (node (lf 139104396091627) (lf 122609640865874) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812045835) (lf 3228009) (lf 891803990382477350) (lf 1812045835)) (node (lf 128105521160359) (lf 1134999473395925016) (lf 128105521160359) (lf 128105521160359)) (node (lf 63227757748243) (lf 138554572243056) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662547) (lf 6567671468958578475016) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 1597464) (lf 936846584397054000) (lf 82209907356971112272592904)) (node (lf 11216124826914795094032) (lf 9297942725255005323292) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138553297944732) (lf 122604942131212) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245805) (lf 7674728314962298044424) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 13825761358) (lf 936856486981271620) (lf 1269787)) (node (lf 16845856939) (lf 11275075624) (lf 16845856939) (lf 16845856939)) (node (lf 7449944167) (lf 122607895887910) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 891802890870849572) (lf 10000375941)) (node (lf 1335331) (lf 837748701299949584) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 138550948364346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 1044942878508122180) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3309941) (lf 1098979475289178150) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 1080966172666970136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443400389) (lf 131949449314400) (lf 16443400389) (lf 16443400389)) (node (lf 16980549875) (lf 9002677715489687502856) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 864780749122306076) (lf 936856480001851440) (lf 1204243)) (node (lf 1089973376620322978) (lf 8855301932278463594524) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876645) (lf 1004393986301149204) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 666609713886167052) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 113260637192270) (lf 1099008063799459948) (lf 8043618171440365453450)) (node (lf 516151) (lf 819750795464851502) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1004418177033715754) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 7231862348601457147924) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 936849888569327652) (lf 4765048839)) (node (lf 25841275035655) (lf 138548129792016) (lf 25841275035655) (lf 25841275035655)) (node (lf 43435743043599) (lf 927847084408291392) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 1099000917913403462) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 702640716170477700) (lf 3383707) (lf 882798990016774186) (lf 702640716170477700)) (node (lf 1351821) (lf 983064) (lf 1351821) (lf 1351821)) (node (lf 1794139) (lf 1004379691844468744) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 8117315064743311228936) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 11275624488) (lf 1098989367538040880) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 85769960734748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925351) (lf 1062972117538930708) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 8560027917512914272268) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 702640708586242064) (lf 9003074066341757288518) (lf 10537361549)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 122609505796144) (lf 16175145189) (lf 16175145189)) (node (lf 3178789) (lf 101165002260500) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 7674728321559367811092) (lf 1138821)) (node (lf 1319063) (lf 702640714760290320) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 8855301946572114755638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740061028098951421958) (lf 3440993) (lf 9002947946860493013028) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 85767678558232) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271053890756686) (lf 786518) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731804368) (lf 1062972122370768988) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 8117477213021594533930) (lf 9346855575561)) (node (lf 35737416622121) (lf 8855193845887406506012) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810525) (lf 990896930509520904) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 7231925392399170682888) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 1135009371618508858) (lf 8707746006181656166450) (lf 5838921751)) (node (lf 12416630952) (lf 819747497601056808) (lf 12416630952) (lf 12416630952)) (node (lf 6778560549) (lf 990896932388569124) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 1044912086343614476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 4362346525) (lf 783705506442493968) (lf 4362346525) (lf 4362346525)) (node (lf 14027366537) (lf 1080963974181027894) (lf 14027366537) (lf 14027366537)) (node (lf 16175177957) (lf 129757338861676) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033287691) (lf 3178861) (lf 1044926379994775590) (lf 5033287691)) (node (lf 128104447385737) (lf 11677319192) (lf 128104447385737) (lf 128104447385737)) (node (lf 12470512451469747699730) (lf 8855419053356566134862) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315731) (lf 8559919828922833928200) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059469) (lf 13086933016) (lf 1098976173398310960) (lf 114908697059469)) (node (lf 3959873587) (lf 819740900531290140) (lf 3959873587) (lf 3959873587)) (node (lf 778327) (lf 1004410478438940684) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 9002893888271801679880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 14631067738) (lf 1098986073566904388) (lf 3959644179)) (node (lf 1581243) (lf 927833888658145320) (lf 1581243) (lf 1581243)) (node (lf 7449927751) (lf 1004417077253636134) (lf 7449927751) (lf 7449927751)) (node (lf 3178765) (lf 8707745985290935238668) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 990882084149395492) (lf 13221666949)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1080966172667281466) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1098986074036666436) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3424633) (lf 9002893904764476096550) (lf 15944059559941)) (node (lf 11745452171) (lf 927847081589604376) (lf 11745452171) (lf 11745452171)) (node (lf 1810581) (lf 122606552866852) (lf 1810581) (lf 1810581)) (node (lf 8121147507) (lf 828752500516749320) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 89620667351068) (lf 1062957271447273520) (lf 5570207763)) (node (lf 3422855189) (lf 10469687324) (lf 3422855189) (lf 3422855189)) (node (lf 843843) (lf 122605479002132) (lf 843843) (lf 843843)) (node (lf 115457138689183988937637950) (lf 7674512144379207122956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069837) (lf 10939531350) (lf 8560226106682844512324) (lf 51129237069837)) (node (lf 1564855) (lf 9297978763947629002798) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 1062972119015325738) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244315) (lf 8707601874500905631764) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 1098979475154960420) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 79171280355344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 1135012667535835200) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084153393) (lf 1004423676739420234) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5301739535) (lf 3539327) (lf 990885382684278826) (lf 5301739535)) (node (lf 129753781928076) (lf 119853210615832) (lf 129753781928076) (lf 129753781928076)) (node (lf 67626206978123) (lf 1004393985495842824) (lf 67626206978123) (lf 67626206978123)) (node (lf 1693423836756623464) (lf 765686706665242632) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 15944596496403) (lf 11678277678) (lf 1062963868517138480) (lf 15944596496403)) (node (lf 101717107957911) (lf 9298140883638609985564) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 1004396186398179364) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 7231871351402665394188) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813389) (lf 837748699420622864) (lf 8707908158857985982556) (lf 10805813389)) (node (lf 1630403) (lf 131953073193006) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 127550328660016) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326245) (lf 936830091722620948) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 828760197903564820) (lf 90117)) (node (lf 8117288054694580748428) (lf 79172890460176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 178125514752004) (lf 1080959575597432878) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 134148203733040) (lf 7315742763) (lf 7315742763))) (node (node (lf 13356032135) (lf 3424599) (lf 9002893903664964468772) (lf 13356032135)) (node (lf 127005875314855) (lf 1080943082923098128) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 1135012667535917120) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107241) (lf 945870283775557712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 10939531331) (lf 7674647268860702900266) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 138546787385368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 1004400582565707784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 801715503818473480) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329093) (lf 100066497658934) (lf 1044956066809086000) (lf 1946329093)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 1004400584444756004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 828755799320117260) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204359) (lf 3359031) (lf 8117504222524730900500) (lf 1204359)) (node (lf 1269903) (lf 92368640737296) (lf 1269903) (lf 1269903)) (node (lf 14027382981) (lf 12214599734) (lf 14027382981) (lf 14027382981)) (node (lf 68727060930667) (lf 107764958822468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 92918464454789) (lf 3162467) (lf 9003074047650059616292) (lf 92918464454789)) (node (lf 57727649128485) (lf 1134992876326060056) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448465) (lf 131956025983066) (lf 14027448465) (lf 14027448465)) (node (lf 7986896979) (lf 1099005867393450088) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175837705) (lf 89620666875928) (lf 9003001993354556440618) (lf 26939175837705)) (node (lf 62125695688721) (lf 7084333436405832597532) (lf 62125695688721) (lf 62125695688721)) (node (lf 1567320846489067610) (lf 1062972116733624328) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558125) (lf 891813890416492552) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143619751945) (lf 927847087293972544) (lf 9002947954557074407474) (lf 18143619751945)) (node (lf 11584834533905444192282) (lf 105564391079976) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443613413) (lf 1062972118612672548) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 882806691430170636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 765702099828031524) (lf 4630618117)) (node (lf 4362346513) (lf 100065222246416) (lf 4362346513) (lf 4362346513)) (node (lf 1712265) (lf 864793391090106426) (lf 1712265) (lf 1712265)) (node (lf 7584211051) (lf 909834889686761540) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403029131) (lf 3375473) (lf 9002812839971183280166) (lf 10403029131)) (node (lf 1044936279962468488) (lf 1135002771930857496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 8053850198) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867123) (lf 666607514862911496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114909770817673) (lf 13087211544) (lf 115461069619248) (lf 114909770817673)) (node (lf 63225878437907) (lf 837755299040804892) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555735073) (lf 1044957718492545036) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980549853) (lf 8560280116893024223240) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361547) (lf 16107462768) (lf 990906279579582544) (lf 10537361547)) (node (lf 2072769) (lf 1080956277062631464) (lf 2072769) (lf 2072769)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 8560280119092047478796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 7231925407792333471780) (lf 1543577607)) (node (lf 1351717) (lf 9298023783451228373008) (lf 1351717) (lf 1351717)) (node (lf 1053962173196812426) (lf 113262583201856) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 1004418178912763974) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206980094170578948) (lf 3219847) (lf 8560226090190170095654) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 105561169854488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443285653) (lf 122608834625599) (lf 16443285653) (lf 16443285653)) (node (lf 7986896951) (lf 8707601867903835865096) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 1080953531236483100) (lf 1044943972181000240) (lf 10134659219)) (node (lf 169332575715364) (lf 138548935098396) (lf 169332575715364) (lf 169332575715364)) (node (lf 942115) (lf 1004410478975811604) (lf 942115) (lf 942115)) (node (lf 2105535) (lf 738667307924226060) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 131952334995552) (lf 8707854102468317904964) (lf 85837127537679366701088780)) (node (lf 1441222253865320480) (lf 837765196256067630) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282160193960349040680) (lf 12348547120) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 8707610881700160389140) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 8560090972305744085012) (lf 90119)) (node (lf 221207) (lf 6862891436130552741904) (lf 221207) (lf 221207)) (node (lf 1876165) (lf 1135002771931267118) (lf 1876165) (lf 1876165)) (node (lf 109412288176133265261412394) (lf 101167015911474) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 22541129293831) (lf 3359067) (lf 9002902910864219226148) (lf 22541129293831)) (node (lf 8486322024707362447522) (lf 9298239956233342550032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125265038) (lf 13825130574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856721) (lf 1044957723055947856) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 936849888971980842) (lf 11745222795)) (node (lf 131403384971407) (lf 6420223628153316507676) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 1004410478170505224) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 909801896485978120) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 107214598504502) (lf 1099005860212703280) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 7084333443002902364200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 1004410480049553444) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 801717702841729036) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3522871) (lf 8707908119275567382548) (lf 1335435)) (node (lf 1826967) (lf 8855193839290336739344) (lf 1826967) (lf 1826967)) (node (lf 1712327) (lf 100062001283126) (lf 1712327) (lf 1712327)) (node (lf 1639378441600868458) (lf 111063493705802) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 756683911430455428) (lf 3342691) (lf 801731996492890150) (lf 756683911430455428)) (node (lf 92919941079177) (lf 11274616856) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 983136) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 6051162634893771505672) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398537) (lf 105564055535640) (lf 882803388063301680) (lf 44533509398537)) (node (lf 62126769446929) (lf 783712103512260636) (lf 62126769446929) (lf 62126769446929)) (node (lf 16980353243) (lf 1004392886252634124) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227619436) (lf 1044936277747367944) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1261021641035644936) (lf 1080969474624847936) (lf 9003056040948131495986) (lf 1261021641035644936)) (node (lf 12550824107) (lf 113260972589096) (lf 12550824107) (lf 12550824107)) (node (lf 15369543845) (lf 122606686961702) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 1044936278015803404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 801730896981262372) (lf 9463472261)) (node (lf 12953329821) (lf 9297978747454954586128) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 12483035194) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 945863686705791044) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 3506545) (lf 936849888703545382) (lf 13624270987)) (node (lf 58827831894059) (lf 1135007169977434136) (lf 58827831894059) (lf 58827831894059)) (node (lf 2007251) (lf 1135026961187078234) (lf 2007251) (lf 2007251)) (node (lf 8121131109) (lf 8117233999950018412552) (lf 8121131109) (lf 8121131109))) (node (node (lf 936836693155233932) (lf 138551552344088) (lf 134152767569968) (lf 936836693155233932)) (node (lf 133602945163411) (lf 864776896133988380) (lf 133602945163411) (lf 133602945163411)) (node (lf 106390194929471084095471648) (lf 1099000914021089292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056887) (lf 9003056017858387312648) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 16912449571) (lf 1044956072177893468) (lf 12550627467)) (node (lf 1564735) (lf 9298239969427482083368) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1004410480452206634) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 6125057704176870785044) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 8707664933691781955620) (lf 4764852231)) (node (lf 1026913085091496068) (lf 9664462864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028331806795) (lf 131954281152576) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856913489) (lf 1044957722384859206) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940485) (lf 3441021) (lf 9003074048749571244070) (lf 9731940485)) (node (lf 1400973) (lf 14630469656) (lf 1400973) (lf 1400973)) (node (lf 12618104422856248672326) (lf 127558314950719) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 828753600028393480) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 990902974870536240) (lf 12013723795)) (node (lf 65424633258023) (lf 981870486714236956) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 1004418175557320724) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 7674584201973245181964) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875768844) (lf 131952335061104) (lf 9003074065242245660740) (lf 10478164982626875768844)) (node (lf 17248559289) (lf 864786792409727022) (lf 17248559289) (lf 17248559289)) (node (lf 16175145191) (lf 122608700391472) (lf 16175145191) (lf 16175145191)) (node (lf 3473695) (lf 8707628896098669903892) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 1044936278552674324) (lf 286739)) (node (lf 778263) (lf 8043483056850111528976) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 102266795671606) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059))) (node (node (lf 9739988966106397196292) (lf 3318163) (lf 8117504231320823922724) (lf 9739988966106397196292)) (node (lf 1384489) (lf 864776894657298456) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 13825409102) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837160) (lf 1062972121699680338) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 13087408144) (lf 7674728333653995716650) (lf 13892968591)) (node (lf 1071961176664260750) (lf 756690505076899868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 1004413776705437704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1044909887320358920) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 102265520914490) (lf 1098979476094484530) (lf 3691192343)) (node (lf 105565532897448) (lf 783718702192640040) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315693605) (lf 1004413778584485924) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 909804095509233676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 6567788577942053109796) (lf 7158066364012550996100)) (node (lf 1318945) (lf 7084333429808762830864) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 1080963973644025910) (lf 15637995657) (lf 15637995657)) (node (lf 16175177963) (lf 122610311954524) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 3309929) (lf 936839987327270950) (lf 2885787659)) (node (lf 128104447402121) (lf 819750793317302296) (lf 128104447402121) (lf 128104447402121)) (node (lf 63228026183699) (lf 16912449656) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662515) (lf 828739306377019400) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072140) (lf 113260637044760) (lf 990889780730806320) (lf 82209907429036952849072140)) (node (lf 11216124835161333678096) (lf 7084369465202851627036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1826911) (lf 105015709630476) (lf 1826911) (lf 1826911)) (node (lf 16980599029) (lf 8117450172732132589576) (lf 16980599029) (lf 16980599029))) (node (node (lf 1946378259) (lf 13826023502) (lf 990899682509815876) (lf 1946378259)) (node (lf 16845856923) (lf 131952670539816) (lf 16845856923) (lf 16845856923)) (node (lf 7986815079) (lf 1004410480183771174) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 7453367388276404027404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 909817289648767012) (lf 11074117765)) (node (lf 303139) (lf 837748701971038224) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 102261024538682) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 1044957722250641476) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7674728331454972461094) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 102262634922008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443400341) (lf 1135039055815114848) (lf 16443400341) (lf 16443400341)) (node (lf 16980549861) (lf 6125057697579801018376) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 10940022812) (lf 945863679390810160) (lf 1543675923)) (node (lf 1089971177395601554) (lf 864776898415689756) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 6567707499954620760076) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 1080977171206242382) (lf 8117459212916736180292) (lf 1286173)) (node (lf 516143) (lf 819750796135940142) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1004423674591936554) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 7305649324896429572116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 990893084097871908) (lf 9597689991)) (node (lf 56628003282983) (lf 8043708236831480463376) (lf 56628003282983) (lf 56628003282983)) (node (lf 100949364644900102929465358) (lf 9298086860234290741312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186193) (lf 936859785985917002) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1171471) (lf 3408255) (lf 891806189405732906) (lf 1171471)) (node (lf 1941669) (lf 16912449560) (lf 1941669) (lf 1941669)) (node (lf 51133398278219) (lf 1004384089891045384) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 8560036922513145774088) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 107213658701864) (lf 945870276460675120) (lf 14161436819)) (node (lf 11437512784544503578646) (lf 981870487116922908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 9002749775282748817420) (lf 1958111) (lf 1958111))) (node (node (lf 14832345243) (lf 756683904919994384) (lf 9002947967751213940810) (lf 14832345243)) (node (lf 614467) (lf 113261375242286) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 115454224359472) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 882786895388868628) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 8707745989688981749780) (lf 1204357)) (node (lf 1319055) (lf 9297861653864642740240) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 864791192066850870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1044957721042681906) (lf 16846250155) (lf 16846250155))) (node (node (lf 9740061028098951421956) (lf 3473761) (lf 8560280132286187012132) (lf 9740061028098951421956)) (node (lf 26940786663433) (lf 981870486713761816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513262256791076880) (lf 16107044950) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153054011597586640) (lf 1099000919389798492) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 26939175854093) (lf 89619862126608) (lf 8560199070791429079082) (lf 26939175854093)) (node (lf 26941189333009) (lf 756690507358601244) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057755) (lf 1004423672310235144) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 8117369107938839773192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 12885426211) (lf 9002893911361545863218) (lf 12282159251)) (node (lf 105565532897448) (lf 8855256902879259574312) (lf 105565532897448) (lf 105565532897448)) (node (lf 15906709733) (lf 1004423674189283364) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 1062926485121531916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 7674593222366639472676) (lf 2483101701)) (node (lf 6509830173) (lf 8855220860888101011472) (lf 6509830173) (lf 6509830173)) (node (lf 1908933) (lf 9298239977124063477814) (lf 1908933) (lf 1908933)) (node (lf 16980517101) (lf 134153237889140) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885902347) (lf 3244397) (lf 1062940778772693030) (lf 2885902347)) (node (lf 128105521160329) (lf 927837185984806936) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512453668770955282) (lf 981897976518230094) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315699) (lf 8707493781512778776584) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059465) (lf 119859854393368) (lf 107764488110128) (lf 114908697059465)) (node (lf 7717969971) (lf 8855256896282189807644) (lf 7717969971) (lf 7717969971)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 8117504215927661133832) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107127819) (lf 786467) (lf 936857586492899398) (lf 6107127819)) (node (lf 12953542813) (lf 8855364989270316662824) (lf 12953542813) (lf 12953542813)) (node (lf 7986798663) (lf 1004418176765280294) (lf 7986798663) (lf 7986798663)) (node (lf 3195149) (lf 8707754992490189996044) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 1044925280483147812) (lf 13221798021)) (node (lf 1351843) (lf 864770299064221712) (lf 1351843) (lf 1351843)) (node (lf 120410416439435) (lf 102262635233338) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1099000917779185732) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 7674737338654227218470) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 105558888153112) (lf 15772016811) (lf 15772016811)) (node (lf 2007237) (lf 105014367084580) (lf 2007237) (lf 2007237)) (node (lf 8121147495) (lf 7231862342004387381256) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 107212853395484) (lf 1098986069003108400) (lf 5570224147)) (node (lf 7852154917) (lf 119857237147676) (lf 7852154917) (lf 7852154917)) (node (lf 843811) (lf 1004400583371014164) (lf 843811) (lf 843811)) (node (lf 2105595) (lf 8707529812508821061644) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 131952334995542) (lf 8707800059272789360708) (lf 18143888187405)) (node (lf 1564847) (lf 7084387489496965791790) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 1099000916034355242) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 9002749779680795328532) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 7674728330355460833316) (lf 11208351879)) (node (lf 100617059377319) (lf 1080943082923016208) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 981890278326222912) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 1044946177043005514) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154239499) (lf 89620667195420) (lf 1044928579018031146) (lf 3154239499)) (node (lf 1433647) (lf 119854821228568) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 1004396184519131144) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693423836756607080) (lf 828755799051681800) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1677893651) (lf 13087653934) (lf 1098992666072973360) (lf 1677893651)) (node (lf 135802102669491) (lf 1080949679992864796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 90164181729316) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 7305658327697637818380) (lf 2105473) (lf 2105473))) (node (node (lf 14832378013) (lf 864770297587499024) (lf 9003056064037875679324) (lf 14832378013)) (node (lf 1663171) (lf 11677925422) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 127556167467056) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 990873288056373268) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 7231925398996240449556) (lf 155653)) (node (lf 270363) (lf 1134986279256260624) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 981880382721572910) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 134153237332016) (lf 7449960523) (lf 7449960523))) (node (node (lf 7305658333200028598407) (lf 3473751) (lf 7674737337554715590692) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 79172891050000) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 1080969471739166784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 1004418179583852624) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956871) (lf 89619861536784) (lf 9002812842170206535722) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 131949449314328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 105015709597704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 101164196954120) (lf 8255332443) (lf 8255332443))) (node (node (lf 10182728842672787832836) (lf 107214598307894) (lf 1062970465587003440) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 1134992876326813724) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 105015709827108) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 7231889365801174908940) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335431) (lf 3408183) (lf 8560226080294565445652) (lf 1335431)) (node (lf 1564827) (lf 7600815242275805528080) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 131953610063926) (lf 1630405) (lf 1630405)) (node (lf 68727060930661) (lf 122608701341764) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731907717) (lf 3195235) (lf 765703199339659302) (lf 9731907717)) (node (lf 57727112224777) (lf 783718697226534936) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595473) (lf 14630715482) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 1099008064269221996) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 107212852920344) (lf 8707908131370195288106) (lf 44531361882121)) (node (lf 35737416572945) (lf 95667980976156) (lf 35737416572945) (lf 35737416572945)) (node (lf 1567305453124927516) (lf 1099000913752653832) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 909828288926007304) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330320810210796666888) (lf 105564055715904) (lf 8560280139982768406578) (lf 10330320810210796666888)) (node (lf 11585104751532957909034) (lf 864783493874843688) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676933) (lf 1098983323445657636) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 891813890684928012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 828755800930730020) (lf 2483200005)) (node (lf 6509830161) (lf 819734303461523472) (lf 6509830161) (lf 6509830161)) (node (lf 15638077577) (lf 113262180548666) (lf 15638077577) (lf 15638077577)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 3441009) (lf 882806693175001126) (lf 11476770955)) (node (lf 1044936279962452104) (lf 12214255640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1089990970752647314) (lf 131949449314390) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131123) (lf 6567707497755597504520) (lf 8121131123) (lf 8121131123))) (node (node (lf 720655664502898824) (lf 138546786885656) (lf 120958627840048) (lf 720655664502898824)) (node (lf 92487031319406406267060242) (lf 8855274910680699322396) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12987084341976450695248) (lf 1062954524816015372) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16980484317) (lf 8707854069482969071624) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698127515) (lf 16107724912) (lf 1044949475108126800) (lf 14698127515)) (node (lf 16980123805) (lf 92367030583336) (lf 16980123805) (lf 16980123805)) (node (lf 15638257863) (lf 105015709876266) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 9003001976861882023948) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 7305712384087305895972) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 113259361976336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 12885606464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 990900782491205702) (lf 1974385) (lf 1974385))) (node (node (lf 1206980094371930116) (lf 3375485) (lf 9002947947960004640806) (lf 1206980094371930116)) (node (lf 1400997) (lf 1135012667535654936) (lf 1400997) (lf 1400997)) (node (lf 1098999269451923604) (lf 122609103093823) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 9002749773083725561864) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 89620667629596) (lf 1062958370958917680) (lf 10403094675)) (node (lf 169332575715348) (lf 927827290917290012) (lf 169332575715348) (lf 169332575715348)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 6567779557548658819084) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875818004) (lf 10939727968) (lf 9003002007648207601732) (lf 10478164982626875818004)) (node (lf 11806492703664705503264) (lf 9297996778346138517550) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196222757368004648) (lf 12819300400) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522845) (lf 9002758786880050085908) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 8707664924895688933396) (lf 155655)) (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 1613957) (lf 1080959576134516782) (lf 1613957) (lf 1613957)) (node (lf 16040960235) (lf 122607895986226) (lf 16040960235) (lf 16040960235))) (node (node (lf 22541666164743) (lf 3391835) (lf 7674755351953225105444) (lf 22541666164743)) (node (lf 8486285992611741450374) (lf 1134986279257047056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 119860592590926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347153) (lf 1099000918584492112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 1044936280029069354) (lf 13892706443)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410684874907) (lf 891817738707189768) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 936823494652854280) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1099008059235991600) (lf 1237015)) (node (lf 9076653869361651826838) (lf 95668786282536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 891817740586237988) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 101164465389580) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3359035) (lf 9003056024455457079316) (lf 1597579)) (node (lf 1564815) (lf 756683910288834576) (lf 1564815) (lf 1564815)) (node (lf 14027382921) (lf 1080963973643943990) (lf 14027382921) (lf 14027382921)) (node (lf 1639378441399517284) (lf 114362028589136) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1138699) (lf 3178857) (lf 101166210220070) (lf 1138699)) (node (lf 128104447402149) (lf 92365419511832) (lf 128104447402149) (lf 128104447402149)) (node (lf 63228026216531) (lf 16912449632) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 6124949611188743929864) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509529617) (lf 286744) (lf 891810587452260400) (lf 44533509529617)) (node (lf 11215908654132681310224) (lf 8855220867485170778140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832853149) (lf 1004393985764278284) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227619420) (lf 1062950676256882696) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1261025489527685128) (lf 105564055994432) (lf 9003074055346641010738) (lf 1261025489527685128)) (node (lf 12550824091) (lf 11274993704) (lf 12550824091) (lf 12550824091)) (node (lf 9003074085041038983332) (lf 1004400584578973734) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 1062950676525318156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 101166076002340) (lf 10000343173)) (node (lf 12953329809) (lf 7084387473004291375120) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 1004418178778546244) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476885643) (lf 3539313) (lf 1044936279760633894) (lf 11476885643)) (node (lf 58827026554891) (lf 12482723864) (lf 58827026554891) (lf 58827026554891)) (node (lf 1728661) (lf 1080983765390327898) (lf 1728661) (lf 1728661)) (node (lf 8389566565) (lf 8559955857719852957704) (lf 8389566565) (lf 8389566565))) (node (node (lf 936836693155233928) (lf 756694358065217564) (lf 891820483057057840) (lf 936836693155233928)) (node (lf 133603213598867) (lf 8043645193033766928412) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450596896) (lf 860277698713649172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056863) (lf 9003074032256896827400) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 16912769148) (lf 1098999267706437724) (lf 14698111115)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1004411579963850794) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 738671705970737172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 9002812838871671652388) (lf 2617434119)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 12885884992) (lf 61028331806791) (lf 61028331806791)) (node (lf 70926084186217) (lf 1062972120894373958) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537279629) (lf 3539325) (lf 801734195516145706) (lf 10537279629)) (node (lf 1941675) (lf 786456) (lf 1941675) (lf 1941675)) (node (lf 12618104422856248672278) (lf 129757338239039) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805928259766) (lf 7231871349203642138632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 1044946171204288560) (lf 14161207443)) (node (lf 65424633159703) (lf 85768350122012) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876163) (lf 1004423673115541524) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 7748371178268217606156) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 1135039058432458864) (lf 8707854103567829532742) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 8855301942174068244526) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 122608834625584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 9002776801278559600660) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 1062950677062189076) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 702640713149677584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 837769592020877366) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740061023700435124228) (lf 3375457) (lf 8560226089090658467876) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 10469212184) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434513) (lf 138552290541646) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587536) (lf 1099000918718709842) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 8707746001783609655338) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 8043537106642709839900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 945860934235734024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1062924286098276360) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 102265521111098) (lf 7674728338052042227762) (lf 5838675991)) (node (lf 105565532897448) (lf 9297942731852075089960) (lf 105565532897448) (lf 105565532897448)) (node (lf 7852564549) (lf 1004417077119418404) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 936825693676109836) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3522875) (lf 828753601907441700) (lf 1089541)) (node (lf 2214830105) (lf 95667175669776) (lf 2214830105) (lf 2214830105)) (node (lf 1712325) (lf 100063611977782) (lf 1712325) (lf 1712325)) (node (lf 16980484331) (lf 127556168122472) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033271307) (lf 3342697) (lf 945847186716229670) (lf 5033271307)) (node (lf 101716168319113) (lf 837765192095219736) (lf 101716168319113) (lf 101716168319113)) (node (lf 12470512453668972421186) (lf 113256140816462) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880275) (lf 7231754255613330292744) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 113262784528408) (lf 1044932977064558640) (lf 82209907429036952849072136)) (node (lf 11216124835161333628944) (lf 100066027552796) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 794719) (lf 122607895674892) (lf 794719) (lf 794719)) (node (lf 16980599021) (lf 8560172030501967134728) (lf 16980599021) (lf 16980599021))) (node (node (lf 3959660571) (lf 1335382) (lf 1044942878038360132) (lf 3959660571)) (node (lf 138001260109995) (lf 11275272232) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 7674728317161321299980) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 936838887815643172) (lf 13221601413)) (node (lf 319523) (lf 8855274904083629555728) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 8855419042361449857082) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 1062957277017636932) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3375481) (lf 8560172046994641551398) (lf 1155085)) (node (lf 10994736881380117200906) (lf 1135009369000722456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1810629) (lf 1135039055815180400) (lf 1810629) (lf 1810629)) (node (lf 138554908754148) (lf 738665108900970504) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1812111379) (lf 13087506460) (lf 990899676335603760) (lf 1812111379)) (node (lf 1089973376418857106) (lf 9298023790048298139676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 876647) (lf 81368088707092) (lf 876647) (lf 876647)) (node (lf 974959) (lf 828743704692031500) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 113260637388878) (lf 8707755023276515573828) (lf 15944730714125)) (node (lf 1581247) (lf 8855256906177794457646) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 1044940128319766570) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 7674584206371291693076) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 1044936279626416164) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 8855364976076177129488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929432590) (lf 105559559422016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186161) (lf 1004417079669555274) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1140973579) (lf 3441023) (lf 909820588183650346) (lf 1140973579)) (node (lf 15906152589) (lf 113256140750872) (lf 15906152589) (lf 15906152589)) (node (lf 67626206978131) (lf 860277697908342792) (lf 67626206978131) (lf 67626206978131)) (node (lf 1693423836756623476) (lf 8707610875103090622472) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7748434236364146507923) (lf 1080956280485314600) (lf 990906273405468720) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 8855419025868775440412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892547) (lf 1004393987374891044) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 747674507178983436) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 783705503086870544) (lf 9003002014245277368400) (lf 88521223348365)) (node (lf 680003) (lf 11677646894) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 122609640030256) (lf 15638241449) (lf 15638241449)) (node (lf 3227941) (lf 891794094777827348) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 9002893894868871446548) (lf 1335429)) (node (lf 1564833) (lf 6420223621556246741008) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 113261912113206) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454791) (lf 3490145) (lf 8707854084876131860516) (lf 92918464454791)) (node (lf 57727649128487) (lf 85768349646872) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513271052884099088) (lf 983126) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1990771) (lf 1062977068226936936) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898509) (lf 1080953530431176720) (lf 8707773023381373927466) (lf 44531361898509)) (node (lf 62125695688745) (lf 9297915703657241051164) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555816989) (lf 1044940126038065160) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 8560090965708674318344) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 12886237248) (lf 8117459203021131530290) (lf 12282159239)) (node (lf 12886417576) (lf 102265856147496) (lf 12886417576) (lf 12886417576)) (node (lf 16443580645) (lf 1044940127917113380) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 1098955282677366796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 8117315080136474017828) (lf 4630585349)) (node (lf 2214797329) (lf 783705508053106704) (lf 2214797329) (lf 2214797329)) (node (lf 1613961) (lf 1135007169977974838) (lf 1613961) (lf 1613961)) (node (lf 16980484325) (lf 134155385372788) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033385995) (lf 3309933) (lf 1098969576328527910) (lf 5033385995)) (node (lf 828755251310133384) (lf 95663954444312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309248211) (lf 113257751511118) (lf 16309248211) (lf 16309248211)) (node (lf 16309182643) (lf 9002641686692668473352) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 10939531288) (lf 108863999754288) (lf 88520417976457)) (node (lf 3959840787) (lf 9297978754052024352796) (lf 3959840787) (lf 3959840787)) (node (lf 1827035) (lf 1004418175020449804) (lf 1827035) (lf 1827035)) (node (lf 17249050861) (lf 8560226073697495678984) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107389979) (lf 1335392) (lf 990900782021443654) (lf 6107389979)) (node (lf 1532061) (lf 92365419888680) (lf 1532061) (lf 1532061)) (node (lf 7986798631) (lf 1004423674323501094) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 8117504218126684389388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 1062939679261065252) (lf 7231862348606289805445)) (node (lf 1368227) (lf 864770299735310352) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 1135009369001033786) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 1004413780866187334) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 8117459196424061763622) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 981890277923356696) (lf 12550758539) (lf 12550758539)) (node (lf 1613973) (lf 122606687084582) (lf 1613973) (lf 1613973)) (node (lf 8121147479) (lf 7674584199774221926408) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 981874339434151964) (lf 936857579513495600) (lf 3422773267)) (node (lf 7852154901) (lf 10469769244) (lf 7852154901) (lf 7852154901)) (node (lf 942187) (lf 105015709696020) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 9002677717688710758412) (lf 2105591) (lf 2105591))) (node (node (lf 51129505521677) (lf 13087211606) (lf 9002947964452679057476) (lf 51129505521677)) (node (lf 1581121) (lf 102266258800686) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 97860763140144) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 747678905225494548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 8117450188125295378468) (lf 13355835527)) (node (lf 96218610196615) (lf 1134986279256768528) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967695) (lf 981890279936835648) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991999184976) (lf 1044957722653294666) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 92369916026920) (lf 1062942977795948586) (lf 5301723147)) (node (lf 26941189349415) (lf 1135026961187029016) (lf 26941189349415) (lf 26941189349415)) (node (lf 67626072694859) (lf 105012487651336) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 7453250292487068925960) (lf 2056315) (lf 2056315))) (node (node (lf 1946329107) (lf 107214061633582) (lf 1044950569250865200) (lf 1946329107)) (node (lf 101717107859607) (lf 85769960816668) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925283) (lf 105014366699556) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 8560036924712169029644) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537312397) (lf 9663873040) (lf 9003074085033454960744) (lf 10537312397)) (node (lf 1728707) (lf 138550143057966) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 127550328922160) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1044916484390125588) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 7305712375291212873748) (lf 286725)) (node (lf 270359) (lf 6198808649475800924176) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 1080959575597514798) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 134155384815664) (lf 8255266891) (lf 8255266891))) (node (node (lf 1122313) (lf 3490135) (lf 8117459195324550135844) (lf 1122313)) (node (lf 127005875364007) (lf 1134986279256850448) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 9298239982621621616704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 990906280049344592) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 882806693443436586) (lf 11745239183)) (node (lf 96218744414351) (lf 1135039055815114776) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139083) (lf 122607895642120) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 882780298319101960) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312403) (lf 1080963977066709046) (lf 1098999263142838320) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 6715398561528040243240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 122607895871524) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 7453250294686092181516) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597575) (lf 3424567) (lf 8707800032884510294036) (lf 1597575)) (node (lf 1826971) (lf 8043537100045640073232) (lf 1826971) (lf 1826971)) (node (lf 15637995717) (lf 12214796342) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 108864470450246) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11342520453) (lf 3228003) (lf 7453250308979743342630) (lf 11342520453)) (node (lf 57727649128457) (lf 837761893560287256) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948497) (lf 138553095848026) (lf 16174948497) (lf 16174948497)) (node (lf 8255332435) (lf 1099008066416705644) (lf 8255332435) (lf 8255332435))) (node (node (lf 44532435656717) (lf 100066497314840) (lf 9003074050948594499626) (lf 44532435656717)) (node (lf 62126769446953) (lf 783712102841171996) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567320846287716380) (lf 1004384090159480844) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889492573) (lf 936849886690279432) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10330320810210796666888) (lf 981890282822516800) (lf 8707854092572713254962) (lf 10330320810210796666888)) (node (lf 11585104751532957909018) (lf 8855301938875533361192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676901) (lf 1099000915631702052) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 936849886958714892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 7453250307880231714852) (lf 4630683653)) (node (lf 6510092321) (lf 8855256889685120040976) (lf 6510092321) (lf 6510092321)) (node (lf 1908873) (lf 12482953274) (lf 1908873) (lf 1908873)) (node (lf 7584211023) (lf 936856487451033668) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3457393) (lf 891813892429758502) (lf 13624254603)) (node (lf 1400875) (lf 100062001020952) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 1080983764853325914) (lf 1810643) (lf 1810643)) (node (lf 8389566579) (lf 828743704423596040) (lf 8389566579) (lf 8389566579))) (node (node (lf 7674566190327676371080) (lf 138549404860440) (lf 127555697705008) (lf 7674566190327676371080)) (node (lf 102816619585683) (lf 9297996768450533867548) (lf 102816619585683) (lf 102816619585683)) (node (lf 12986944728738600452128) (lf 1062972117002059788) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872513900345131228) (lf 9003001974662858768392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 1335416) (lf 1062963873617641552) (lf 12550627475)) (node (lf 2072733) (lf 1134999473396383784) (lf 2072733) (lf 2072733)) (node (lf 15638257831) (lf 122607895920682) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 8707908114877520871436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 7674647265562168016932) (lf 4764803079)) (node (lf 11342749829) (lf 9664380944) (lf 11342749829) (lf 11342749829)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1004423676470984774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940491) (lf 3391869) (lf 8707854085975643488294) (lf 9731940491)) (node (lf 11476967565) (lf 13825064984) (lf 11476967565) (lf 11476967565)) (node (lf 65426781003847) (lf 122609640030271) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 6272640657369000624136) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 107212853674012) (lf 1098987168514752560) (lf 12013707411)) (node (lf 169332575600660) (lf 927827291588378652) (lf 169332575600660) (lf 169332575600660)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875817996) (lf 13087211616) (lf 8707908145663846449220) (lf 10478164982626875817996)) (node (lf 11806492703664705503264) (lf 105564793733166) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860044840) (lf 14966784048) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359007) (lf 765693303735009300) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3506479) (lf 9002812830075578630164) (lf 286727)) (node (lf 778267) (lf 85771570872336) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603))) (node (node (lf 13745036271621) (lf 3490139) (lf 8560199067492894195748) (lf 13745036271621)) (node (lf 8486322021408760414342) (lf 756690501989793816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712209) (lf 13825212494) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 1004423677276291154) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 1098979475557613610) (lf 11745222791)) (node (lf 855780147877691534) (lf 92369446043676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 945830694041813000) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 12483584058) (lf 936849889508851762) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 783718700582027304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 1004411579561197604) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 882782497342357516) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3391803) (lf 9003074038853966594068) (lf 1335443)) (node (lf 1826959) (lf 9297915697060171284496) (lf 1826959) (lf 1826959)) (node (lf 1908935) (lf 100063611895862) (lf 1908935) (lf 1908935)) (node (lf 1639378441600868452) (lf 115461540216914) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1006739467) (lf 3211625) (lf 882796790993518630) (lf 1006739467)) (node (lf 101716168335497) (lf 1080956277062172696) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618214931) (lf 16107110512) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 630578717843881992) (lf 16846332147) (lf 16846332147))) (node (node (lf 82208726765350394861289480) (lf 1335320) (lf 909824986230177840) (lf 82208726765350394861289480)) (node (lf 11216124835161333678120) (lf 783712105122873372) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16980353181) (lf 860280996711710732) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227553884) (lf 1098979473275912200) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1261025489527668744) (lf 1135012670153392192) (lf 891820490707484740) (lf 1261025489527668744)) (node (lf 16845856947) (lf 119858042454056) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 105015709843494) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1098979473544347660) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 882795691481890852) (lf 11074084997)) (node (lf 105563922071696) (lf 102264245534736) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033081278475) (lf 12483231802) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 1004423676336767044) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3277173) (lf 1062950678270148646) (lf 13624369291)) (node (lf 10994520702000933650442) (lf 102261024309272) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832787605) (lf 1135026961187274842) (lf 14832787605) (lf 14832787605)) (node (lf 13724936103172250681444) (lf 8707529810309797806088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155217544) (lf 837759151358033948) (lf 909834881834975280) (lf 936836693155217544)) (node (lf 837769598262853778) (lf 864776896805077020) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 843877) (lf 1004392886789505044) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 6051198665889813790732) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 16913031292) (lf 1062977067757174888) (lf 14698373275)) (node (lf 516155) (lf 100067235512366) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1004413778987139114) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 828752501322055700) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 882806693040783396) (lf 4764917767)) (node (lf 30239724216359) (lf 9664659472) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 138551351017536) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695761) (lf 1098987173548294214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246853) (lf 3359103) (lf 101166478655530) (lf 10537246853)) (node (lf 15906201741) (lf 16107044888) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248573974) (lf 860264503768612872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 7674593206973476683784) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 1062960569982206000) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1080949679992782876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1876131) (lf 1044957719029415956) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 8117306059743079727116) (lf 2023647) (lf 2023647))) (node (node (lf 10537361557) (lf 138551552344184) (lf 9003002008747719229510) (lf 10537361557)) (node (lf 565315) (lf 864786794020339758) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 111063492804656) (lf 15638257833) (lf 15638257833)) (node (lf 3522847) (lf 801722100888240148) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1098979474081218580) (lf 1106053)) (node (lf 1319067) (lf 8855139796094808195088) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 105565330604086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1004423675128807474) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740061028098481635332) (lf 3408225) (lf 8707800041680603316260) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 927827290380009496) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 14630469718) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837136) (lf 1044957723861254236) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187857) (lf 89619862044688) (lf 7453376411968333201450) (lf 1187857)) (node (lf 8781505959233624260750) (lf 756690505747988508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 1004418174752014344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1098953083654111240) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659603) (lf 107214866939962) (lf 8117450195821876772914) (lf 5838659603)) (node (lf 12886417590) (lf 100066832859176) (lf 12886417590) (lf 12886417590)) (node (lf 7852564517) (lf 1004418176631062564) (lf 7852564517) (lf 7852564517)) (node (lf 141304157569216) (lf 990868890009862156) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7231871364596804927524) (lf 872488965)) (node (lf 2214830097) (lf 783705505771405328) (lf 2214830097) (lf 2214830097)) (node (lf 15638077637) (lf 1135007169977778230) (lf 15638077637) (lf 15638077637)) (node (lf 139104396091621) (lf 129755191378028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 3391851) (lf 990883183661023270) (lf 2885804043)) (node (lf 128105521160357) (lf 864786790262095896) (lf 128105521160357) (lf 128105521160357)) (node (lf 12470404365078690807826) (lf 981897974907617358) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880243) (lf 8117197971152999383048) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 10939449368) (lf 1062947375842476080) (lf 79724190736521)) (node (lf 1466419) (lf 819740899860201500) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 882810539720867852) (lf 778331) (lf 778331)) (node (lf 16980599005) (lf 8707745983091911983112) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107144219) (lf 1597526) (lf 1062957276547874884) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 138549740404776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 8117450174931155845132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 945846087204601892) (lf 11074183301)) (node (lf 352291) (lf 837748703581650960) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 981886981401952314) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 1062972120760156228) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 3408249) (lf 8707745999584586399782) (lf 15944059559947)) (node (lf 12550791339) (lf 12885426200) (lf 12550791339) (lf 12550791339)) (node (lf 2007261) (lf 122605479125012) (lf 2007261) (lf 2007261)) (node (lf 2023543) (lf 6567779555349635563528) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 1044942872669356080) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 113260167282716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942183) (lf 105013292957716) (lf 942183) (lf 942183)) (node (lf 974943) (lf 7231790286609372577804) (lf 974943) (lf 974943))) (node (node (lf 51129237069845) (lf 1135020366734786638) (lf 8117504248913009967172) (lf 51129237069845)) (node (lf 1564859) (lf 819750797746552878) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1044957720505810986) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522841) (lf 8560027921910960783380) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 1062950678135930916) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 927820696129224720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 1080969471202082880) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722499121) (lf 1004418179181199434) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154255887) (lf 3506559) (lf 936842186350526506) (lf 3154255887)) (node (lf 1941645) (lf 1135020364117164056) (lf 1941645) (lf 1941645)) (node (lf 51133398278171) (lf 1004392885984198664) (lf 51133398278171) (lf 51133398278171)) (node (lf 1693419988264583272) (lf 9002758780282980319240) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 1134999476013858856) (lf 1044949469739221040) (lf 1220629)) (node (lf 101717107957927) (lf 981870488727535644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 860280998322323492) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 828753600296828940) (lf 1827007) (lf 1827007))) (node (node (lf 10805813397) (lf 819734300642705424) (lf 9003074071839315427408) (lf 10805813397)) (node (lf 1614019) (lf 11677728814) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 122610311200816) (lf 16175145129) (lf 16175145129)) (node (lf 3309861) (lf 909808493555744788) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 9002902902068126203924) (lf 1597573)) (node (lf 1826977) (lf 6862945479326081286160) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 12214517814) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 1062972119552196658) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907719) (lf 3514795) (lf 8707908128071660404772) (lf 9731907719)) (node (lf 57727112241161) (lf 1080949679992307736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756624) (lf 16912449622) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679251) (lf 1062977070374420584) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854089) (lf 89619862323216) (lf 9002947950159027896362) (lf 26939175854089)) (node (lf 35737416622097) (lf 6715398554930970476572) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725718605853) (lf 1044957718224109576) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 9002812823478508863496) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 100065692762246) (lf 12885450816) (lf 9002902918560800620594) (lf 100065692762246)) (node (lf 1531963) (lf 837761896110571560) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 1044957720103157796) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8117369110137863028748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 4362346521) (lf 9297942718657935556624) (lf 4362346521) (lf 4362346521)) (node (lf 15637979273) (lf 105565599039546) (lf 15637979273) (lf 15637979273)) (node (lf 1135039063399416036) (lf 891820491177246788) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3342701) (lf 828760199111524390) (lf 5033517067)) (node (lf 1044936279962468516) (lf 1080959575597105176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698569875) (lf 1080977168320561230) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056519836713138) (lf 6051198663690790535176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 13087014936) (lf 111063023042608) (lf 114908697043081)) (node (lf 7718002739) (lf 7084387479601361141788) (lf 7718002739) (lf 7718002739)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 8707800026287440527368) (lf 17249050845) (lf 17249050845))) (node (node (lf 85232590957988797898440714) (lf 786499) (lf 1044943977549987910) (lf 85232590957988797898440714)) (node (lf 2072763) (lf 981877084186689576) (lf 2072763) (lf 2072763)) (node (lf 6912794663) (lf 1044957720237375526) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 8707800028486463782924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3195211) (lf 1098968476816900132) (lf 1105927)) (node (lf 1400995) (lf 8855301925681393827856) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 1080966173204283450) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 1004417079401119814) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206973497100812292) (lf 3539321) (lf 8560199068592405823526) (lf 1206973497100812292)) (node (lf 15772115115) (lf 105559559241752) (lf 15772115115) (lf 15772115115)) (node (lf 2007189) (lf 122608700391487) (lf 2007189) (lf 2007189)) (node (lf 8121147447) (lf 8117306057544056471560) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 89620667432988) (lf 945864778902454320) (lf 5570256915)) (node (lf 7852040213) (lf 131951865233436) (lf 7852040213) (lf 7852040213)) (node (lf 876611) (lf 122607895740436) (lf 876611) (lf 876611)) (node (lf 2105583) (lf 6125057699778824273932) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 119859854639194) (lf 8707809066472044118084) (lf 51129237020685)) (node (lf 1441187619047604256) (lf 837765194645454894) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13282196226605860044900) (lf 105015306240048) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 7231871355800711905300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 8560172045895129923620) (lf 11208417415)) (node (lf 127005338443943) (lf 981863890047156240) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 1080969471202164800) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 1062972121162809418) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301723143) (lf 105564055560256) (lf 1098971775351783466) (lf 5301723143)) (node (lf 61026184060943) (lf 131948912312344) (lf 61026184060943) (lf 61026184060943)) (node (lf 50033349713947) (lf 122604673695752) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 8560054936911655288840) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946361877) (lf 927841589735833654) (lf 1062964968028782640) (lf 1946361877)) (node (lf 135802102669479) (lf 1134992876326617116) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990851) (lf 122606552743972) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 8707610877302113878028) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345237) (lf 79171279847440) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 927837187193028654) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 129749620351024) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 1062930883168043028) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p38910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3e12e828e85170974145429184ba0a421a7c261069d0d4e1308352898b0ff4262428984ba0a221c3c3d9070d0e2e1ec838aa417042c905435784c20d5a1a8c26106a10d56130835485c7097c171442187f21082230c3fb08c1118e1fd84628a2f14f428b45138a7a144a288c53d0a21145629e8514a6730fe499c53598b524b4202dc25b00b54a261309288a6af167436a5355886a05229a9c14d00f60a329a8c1a9269f22643e9c8db0fa50c4e144828f0b960c4a9a6d05f0e5241629a5c30f021e041c0555349808e101a973d2e7080d4d1e2ce85f9268b15cc36a53439052221e44f8886904f236c41353418cae1a4a99fc2890516005c2b3826a91a316ac468533d839a1a6a99dc779061a08c299cc0830ba2108299bc10f021600ca203c3ef080d4cd62ba802705194cce29a878f0a914cc61ed810724854cbe0da81e4a65b08ec45081e50fcb21143f2531f848e4c7a2a6c5350a994cae32986510b054ca644c88d991b62362993c5c70bf14c9603b804d01554c8e3ae87650e8d4c863c8928d262a160a98fc5350f1e152494a83e4a63b013c98dc07701554c6630180b30aca0b4c455880b906e202a98bc02301554c562e785cb0ef12fbe1918beea51b1e44946531391661ed644987b4a623459c8b8846922f548ce12e85c705152036919880c8b7b03dc182436b8b7a1a941b5856504f21eb4455530f8efa1b24396530d849203b40a5431587b60c5297ed2fd26054c2e2c585e4859f095c05982cea613048c50e8a21064228aa983c311260b197c32d858288070fbc201530384ae02cc16a53018b16101a97fc25b05520e2c14852fd90be1ee297dd2fb1e0a04947c652fb825204ac75952f980ae062a97bcca31962146c65452f5854e0a6c7be52f39dea3c5414e8f48a5e31dfc39652efa15e0a7c8ab52ed87ae1abc35983b6880b010c202484f84ae02fc16a44098b22180c1f782570166010c16a8805081116ae449884e80b716ac02d826aa5d716a436a52e98b461d0436a52e790a21f3641b87cca5cb15c42b9871aa5c715a42b5871aa427174490952e18c920f4c19180f706054b7e083814aa5bb1e0c1f152db8a6a1e2c24b854aa5b30fbc202c59108094b5e0928a6a917702cc45d52d587f214fc21052d3862e032c0898460903302fc169414f91c220620a4c14f04360522968c25b00ae09aa519c31d064e28ca967d2cf0b2e164c8f552cfa102163c84152cd85420a6c81b52cba09e0a5c85751f7a596476c2ca91f6a597163c2c891dca59305cc262437387a20dca963c7b110910f9e1e683e6a58b00f420252c387f201f40898420a5830ddc90952bf8066486c1a5838aa57b031c22f52bb892e124453252b990724ade478880ca56b3f3414b8fdca56714d42a581e32563225c957c8e90fb91c2e386870b0b054ab6126810702994aae82a90b3052e3c32954c6150cc50a3612e828ca54f031c230521384ba484a952c61908c2117401587110b050fb61ea83eca54716742fc52a187f209340a6807d0212108294fc24d029d4a760db8504a537192418e8680891314fc0898488a533031c23152978e2212f428952959082227644f889ca52709340a643e7848e0f9a948c709037a0e9a947c3d70e2e4a363288778a51714f41eb87190ef14a2635e817306a54a1e0839285849a0512941c4f3192d49962b292650c594a062df8071083549fe14b927d84ca49ee04a92798fe61ec647187b0a4ef195c34b52758f221d1a939d2590fe949c644088f10f9d49be1528264a4db1ca431648bb806e049406f47a38f4622ec314526b8f36211a934c2a304c9499e2b292659172238445152638c0218a2930c6030c51497e202925d8c5a496e425925991a622ea402d2591009217642e925991c2211a92bc1df01c549562ca80470811494e34486830ef1494611d82150a921f9c4788894a49f04d447388e90f894936071885d11c21ee2925c1950dba06b437c92498faa227c46e52478caa1a5a922c21b04320c543b6838ca487195c18a524187a2064c36f83750df248f641188f111a91a6e38785128c5f0fec91e462b8c5e154431546958d2a1d7c34d523f8c0218b291ec61d01a2118291dc5550bc548e60b28163046148c62f287fba4621fea244c661091148b61ed831280130024001922c900714fc24447ad8f5a200a91bc80110b3224c42c52358eb21a04477923391e2230a429c8e110b91e6e3cd8852a4632384456522b8c061804823485f91c2201242ac85510bd21ee301922a800f001c001860305a51e963d2887aa45f002400088af8b6a10623cfc79f115d21563cf8854a45b180422a522b917218b2914c7a91011489e3bf86808ffb238c3fe486585e63e6a187c3db061d1ea63d48864a44b1ff44718806a4471e1437a522191c21fea90fc5b70bc9487644d87c791921f1a90dc19d033600ca90cc53d0212041401984bf0a26144430c8460a42f03dc18f8134a42b1a5c2cd8698a427020c1475211905a23c447243e5879a0f92907c16706a5483604e80a30065482e3b1875f05b20c4a8e7c67b0cee473a904c377072d09961298264a40f09742b98349052146a690391370cf646a2903c6770cde44d2902c07b00fe08c2901c321065628f2900d201240600dc01d8f4ea407480475f80411d51480601c803f008a3aaa8ffc24707c5) (ReplayFast.packedGroup 6 0x50ee0488134a8730f940f394378fc62102a1ac0f9026550ce9f98406a8631e4431d9276a85f220444a854ca85b07040e1920ca857092407680a9028950a60e081c300651fa63e387e890d722344355427918619faa12c54d269e06baa11c62d28431f0445f541f8c9e11caa0ec6b70ef1506e3278302a8331e7c3f954178f521faaa0ac04301c5504e30d82e2a82317dc9a0540f8a421e042a5540d9136231c3e38895256e0ca407b864925374a6c2de829f0269502e0da870307515026123878f0a99501e3ca8698a80b0f94a01c72f2803230441d53ff8baa4d029fec27b071a08a492153fb90de22a29d1c8a7110613ba106c0f3041a4e8a9fcc54d269e06b29fbc1b527eb079c95788970a8d4fce3fc8850a7e348742a653efa56e1f0a9f6c0a301d605229f5c3e327d34df40d653e7a4360e329f2c10108e94f8e38c8516a7c317dc34c53df836607929eec2f702914f6e31c8582a7b303ac0738032a7af0bc415a929ea7ab125c1959388a70f191c9c353d3863e03dc9e8c3e5273204ca9e6c71327994f3e082814ca79b071c1a683b6a78f192419093c6a797041c9e4c2d724594f1e9d093c5919a19fa9e1c7df0fa606a2476c72f0fcb1f9447653c1815205229dfc48f277b17dc34a53bb821205329dcc10726194ede03b828ca76b10cc0a6536ba6d6152a9d9c5c705194ec60ca81aca75f071428a53ad8c8e11ca9d5c43102994ea69bf867ea74f232c34053a5839e1c6428a53a387520b1c91653a184724e6a9cad395273f21049cec89d0a994e6e3c683e4a7331f244205397820e48b29cac78f07c94e4e027826aa723077c7fe538fa562079a9c6c89d101d4e2e0839374a7131e3c1f292950a954e1e07c8472a70b06d40f348458f1e2112466c84311994e0e027935ca7034abc3e8537fa6f215329bec7d510814dee3238680a6f322744655377820e0b5c9bac65724594dce330922ca6e3193c182536f87720d529b6c7010a054dae39793699182225a9b3d2db26cb487409a5363853e416a9b0c5ab0fd51fb640587eca6bf015c9aec5a104d54cee8a490ef227610247c65321914a225298cc07300ea08c2983c7a70fd54c062cd85f8a5ff085445452dd8caa122a969c02101554b3632a8690a59703e409a52c5a09e165482f52bf8f024ace290935aa54b042c187529d894e1a52946c657062149fe1d48835114149b641683a6a4d305cc35e8354a4bf03540a4525184ba4c8290cc103243149161ed933aa42f095c98c51ffa5fe0a32519c3d9257d23e629a925091ef0fbc92f431384ba0c4a1b5c25506d523d61ed930691e708ec95948f187f64b4a477c03b24fd23a696692ca8a931e1c2a448e78b1e49b2471c03d26011c36386928c8b7b0f4c2de48e1865228ca46dc3cd25b9234e1f792c49033182440c48cf8f2a1a5a29bc5372539232610e9244915f0fc4457489f87f64a92449c58d24d10c0e1e9830285a3095c16842d584ae0b52169c25705a5223e12192168a9714d42a5441787e2105a20dc3f108350dd61e8837484f3095413c427784aa09da13ac25504e90c161e9830488ab0fcc22a437187a20dc21b7c3d106dd0e961e783a4868b09641a24845879a47fa1f1c3cd07c50f861e683e087bf0f341ef440187de100225cc3f5097110661f88418896b0fd425a44b787ea12da282c5370a0911ce29d84728fcf21143f34843908a210a41ac845106920ae422882a9023211440847d7908a1f5a3e5c8450f95085644f82148fc7227c3f1486f913e21ba41bc89f111d1f2644f87c88fab227c3ea4015906e00523fcc8370ff11f0641b87c08f6f20dc3db47a791261e9a3dfc8930f7d21f6449887c918f2324463486d919221b240fc8db103d220e46d88828c1723a430548c191d2239a446c8e9111920be474882e903b23a440e48a591e222923d5c8f10f55222e478888a910323c4440486991e221a2416c8f11059208e4788822916f23044674891918222420dfc8d3037d21d6469887490c3234c430481591a620523dec8d30f7921ce47188729027238c40947ef91c21fba3ccc8e10f3121de47088768eb323e43ac48ab91e61d62454c8f70eb1229e47a8758914b23bc3ac460b916e182a2b2c8a70ac9228e45285648fdf228c2b247ed915615923f5c8a90ac908563f682148fd31fac10a47e78fde08523ecc7e904291eae3f38214837f1f640df40158f5600523d3c7a700291e863d080148f3b1e7400a47998f3200523eec23b0a6a152c44b88e90fba06d40f288e70e061cb444a88f1105a0d741d343a3879e0e8a1d3c3cf074d0ea61e783a88a0714dc28144eb8a7213aa276c53909d913be29c84ee88ef14ec23b44758a7611d2229c3f308a5115e1f9845688a30fcc22844bb87ea12ea9adc5350a91151629a85448a8f14d42a3533d8a7a4cf2999c24726651a6e29e869aa63b0aac98e52c18ba24b0296dc24525b50f9e3c783e6909f182442752df849a4b7a95ec3fb25794b2635e92c8a5330fec94c525587de4952948c3cf25214a9e1fd92a6a5030fc494052978a7a4a5a921c3db24850c461ed8310862f0f6c18b426b84b609aa246c53f0919143e29e850e88cb0fec232445f87f6117a22ec3fb08b9483e130920e890f14fc24344858a7e1212245c53f09150e261ec8388871b0f641c6438f87b20e3a1dbc3d7076d)) (q (ReplayFast.packedGroup 6 0x1dd411683cb00763a1c6708e5504ca37bc3f887f70fe637243cd87b50f3e39cc45780950bc6123408b8665092a12a47234e8791a600ec9f94e838ff20992739c3d707b6399630e80d105c5398633885e29bdf16d403382590c0609943f887f70fe61e6c3f787b51a331e7c457841b0d561aa435280970bc6179432394e70f0a345644388a8988b180c3f742ff825229b20ccc2ff1b5e550c21e8d0d086a08b43ba848b09921354aa28d151a3254fc688819925053086195832317cd307615492d08dcf296451a832114d90bfe6d795430eea08b421a848b05fe5514a9f42ffaa9610d421d8daf2a860f6426484d52a8a1b9c0cc8e651cc213cc5758ca518420654a6a86dd268506666d79543045a1dd424583d907aa06646338aeb194232946468c210f1208fca6a8469273a20a20cccdaf2a8608b43ba848b05fe0662373ce731cf6021c3ba822d0ec6087434c814d1bde04ac33d8a6c85ff11a474141998a720f5c1e583d907b60f546318c8f188a30745f98c9315ce09043c381bd0e121b9c0cc94d51052208c41382151072229c17f83e49d073a1c2798e82aa972ba41ec8daf2a86307c0c983d518ca08fc1eb8c472a8a325c0de83db17ea1dd411683cb086a122c64e8c8b2a9653521abc57306ad553625c88578f4a215a93cd27904c9552e41495498a76040410a554781660584aa3826490fb21f43fb55478f4e1fdaaa2c76b044a132426a8512aa870f641ed95418ba2020c148553f87b20f6c22e845f0ae20084148553d8c224a62a9dc02101e154e605f860908ad54de41495358faa06a2a99c1730d7a0d5aa98c6110c7d54be3388628aa5b1acc1a8552b8166038aa94c59111ed549e3de87f49b5f36bca92c3d907aa0e5aa91c5b52a43019c20d551f8d56058425c551d8e3a074c1e4551b87ae0f641a8834f0ad6006c1355343a68613baa8cc04f2a2f16a4135551587b20f6ca89c0770511529e32494a6a5bb129496e5511879e1c0c452550f904620e29e8c78d04860cac9e8550d8092542e20093f3a7e60992a84c25f04ba0c42a0ec6bb2839541e36f833906e11cbe381872eaa0b40448e4835f20e151a6019933728d1540e36886d326095406916831505b609fc2c154ff8202507aa7ec75d0eda1a4aa7dc6dd032a13ba9b4c51b0e021e0411d9369281d524612280f929221532a7cc065007a025c9638402a9ef1b740ca8787048206a43e787d30faa220444c88dd09de153437c840f091e175422454f5839e1c6428954878f02521aa79c103020a00ca9ccd39907c953c60da8703074d53be375838ea9db1e0428d854a826308dc44a889b0f561f1c0ea8130a86b09142499434a9d71b9c0cc8374a9d314840f354e7832a1b7427654e5904e20c2a71c82f115553868c48f490542427aa6fc51b19495376a6e94df20ea0a848a354df854e0a9482654dd9e0a3cac1518ed88eab226444d88d9118e1be43aa867ca9b71534a6a882b1141536664a849119611f8646387e0a9af1104162538f847606dc28e938f26b549fe0da823b281e1c0c93f54d583261b7c1ba537b8bba4deaa69c3cf0e06191c4524aa38a362a8aa68c70126d5533e12081aca99b1b7437a54cb832653020b8c17102da08c2a64c1952981531e579852115295316943844325bd530e0c98195183d53063c393f984824fe2a1ec23f11b532fe0888655287931c6530849318e132f62488c9294ef29dc6688a89092632fa53bca77092e125465e4a77950a124453b54bf8cc2044c24548d191a21b3aa3ec19928f952f60fb9238a9770ea4417883aa8a7514c203542794de32ac24b8caea5372294a1347db8c9203dc3ed87e1256e1f1c463929aa43b487409954b983321b9c10a882906e5043e087828506291fa63f48132a7e309149f88134823f06d41e78237023e078408d81230fbf1f643e981a4823f1f7c3ed87d30f56047c0d25493a92607241a754b78b461b52a5ac06504f151fe330947ea92f525ca59c3c118d952c618794af84520e3aa49d28929260d42a56c42b0919525e636949714dd52ae0f2820b0349525e1dc9496a9531c0439754a7864619faa52c323165d525ea4b8caea9471f5441453c3a78607aaa50c17f293f0ce4a37c703036a0e9ca3781e4a93b0d6c78b549b995652662908b60a92f32ac24b8c4f0efe1f745b054958f021f72a49c6bb0a255246239948f90da226aa46c3392521522e19c83a6a90b0664a42548982ce0d3aa43d35b26d34da439654858a720f3c373833906e620ac3ac536b8f024daaa41d337062952061fe83fb0a210836320820ca8ff044c18a547d8dce0dcaa3dc02303154e069c081e0a8f31f9c4385477839208c2a3ac39107da51ce3ae875f28c151c63f281e6a8df1f8c41948ed836a1c0c47681e6a8db1f4c3ec546b80ca16dc98347dd8a421f72a34c2d92459519e1e7882d0f560e9c0c683370715519613682c70621518e3cf88a2a8bf09ec188830f0eda517aa0bc47508e616d4a0b8456a8c309ec18a945f84520e329b9c11326e55176203945b81be51663e08850a8af0b5403294558f4e20229efc17d27bd514e2f294518f3e2122a27c08704da1754161544d815205329f4d3e907c9512e0269449a63202aaa23d36926b55116111814ca8871f4ca20c83d07c950fe31d8696a713091c9c4543d883e122a446c88d112d) (q (ReplayFast.packedGroup 6 0x2f740cc82eb1aee35f417e83d907b60ce45e74d4584aa02dc03480148f5b1eb44284cef9c7635246778d291b120f5c1ec83db07aa0d3ca448351005235342bc86b305c636946bb8e6f0792080417b8d451b321ca46d04e6f9b4a36246a6871d1a8b0bdc6d086031a5f34bc45e862c9a5f16ac92a4cef87ae0f641a783510af20f6c01482e30d3a546c6a28d4919de0bc469b4cef85e20fbc0cc82551a6634bc15a82b70c0633bc6a088e30b6e4d826a2c2f305e2351272cd22104ed352671d8d490b2a163c6c48d3705ea39526a4ce3b1ce616449178da51a920bd47524e3b866e38ec2cc85971d4138ee72c8e6f258e54941af8e3aaa87006c01480f09c770f5c1ec8e3aa73b101c92d8628a58f355c0248199052a542a71dd52d1c7549ce0328340a45f0f5c1ec952c9cf700a41a74e73866e3a82737c3d707b2522272cc33707ae0f64a448ea106be3582725c60311cd38be27984568f4718043d14e2d8b6a019c2f18095092a1062715d2730c51389e2da866f0bc53826071851f247d36be04a93130bc5215633d85e2801311a40048855245d36166c2803d006e34da6c2cd09008633ba688c5b50bc529d653a88bc9a0b038ca10923e94eb1efc354484f8d32052c33d812914e90d5e42a8454867720243df952a85170c8c1958ab6833336bc0cc833b05150d0e05980b51b9239cc7214341807a101c963809486770f641ed92330562388c1ec83db24660ac46f282b31a0a0ab46c280490526171c148805f0b3209943fb87b5012a04ac2208e2c851706646d795430676392c72c828b1a220a4c1548e231a0a389caa283ef0b6a382412c8341068617ec3f786a10d5638ec2658e2e8687550c7138d0500ce0964711803d07de0d5c71d8343015a1e640b08e2f09a6055c6ae43439c4e1e6c20c846710be09641eb83db05c639bc2308dc50fde38ac05f884f06861e621abd5431c4e3414033879b04b2388c01e83ef0d4239ec6ae87ef1cde096468295431c4e019c711803d07de02b43cc8161099a38ba1a0c03d0f5e22b41ab82f5068139ee350825907de055c20388470f361fbc3cc80ad1cdf0f5c1ed82e31c4e371420c860908ce11847154e6990b21faa70cc6090fda213a402c805080d347601b8d909a2309741ec83db267d0d5e7138de51a66019c6c843419c6e389c2da8d10851739bc72c8e512a8e3754aa18e691c963474033803d07b20f6caa9954b05260a241458357004215c42d78e19068239ec2308467273a1062aa9ce591ca2392c68e9551807a1edcaa7c851080d552eaa18e691c963474033803d012a552c1788d40aa97392c68e81231bf5551eaa18e691c963474033803d045a08741ed83d51ce639ec1748e9d0c02101c428884b0f6e496417386291a8237ec0a288e11b21396672c8e510b2239be1798e9c9cb3161c2c582f31ca9392e15595148677066419d8e4b0b1a162c6c44e4b9ca216646ce433b83320cec6d74e35904e1f62442c5710c7d21b643688848bc31e7c2f04e1d82c21e62709c195299a346692481a8901b0c8ca53880d0b790cee68c833a9bdf019c04b4d91824602526c6c63f1a4315e436a4d19aa860f5c1ea95451b2238fc6c48e0f1a320fc412983591cb234846b08e230e8236341e48d0909a607f4176803b00ce392c69b95471b9136466c895251b0936460248d212a15363615795149a430a4ca8a829307b20f5469083931c69348615182a519f934367048d0d1a030f6466dc3d507290cee19d95451a32336c6ce835b1c31336eaa2954307b20f546808d8d1b4236043508d211b0a33d466d829307293406aa2954307b20f6c1ad80491c26340470e4d199b120d6c7074cdb807a336c2da825907de0f2c68c8d911ce635dc30187ef108e4b62690d515055e36121abc3d707b20f6c144828b00460d5a19dc33b1a42550c1ec83db1cde3a84aa28d811c3a0124680cd0105120a4c13282930b6a1fcc3cf85e30ce2377a680c04900ee34041528deeaa8b0f5c1ec83db2a7f0d441a7857324c7008c1484ea187ae0f6472c952d1c1d39be1eb83d91c2654b47374d2187ae0f64750952d1c310cee19d8e511b3a34849318d1ca7e7031417152639b3a01246fd82a11bdd348602495151a1b0a4ca8546a98166037a19dc6a924c60cec6849515055e388a19dc33b1a4254541578e3686770cec024950d052634349cec79b2687211c2034d119cc23792686d54307b20f6c144828b2a2a017c01085711a1a34442308467115d0cee02483ef273a0964300833b26861faa9ced54307b20f6c2d785b5052201dc68653438b56101a19dc3d707b20cfc19d8c12a4c71aa4aa18cf51b1a3684a8a85b5052635f433885e3116249649a192631b214d0e73992611aed1aa6aa183d707b20f6c3548293054a0a241458d891b1a368402f80210ae216bc01e82e31aee0d046c8846108ce22bc3cd884711a50d0630183ef04b20f5c1ec80bf080e211c3f7879906860d0460946a9aa861aa471f950d1b1937be9a182648d530f2c6f78d8919b6368468c86a91b21346601e85b500ce0fc412c8601080e211c42888490f361fbc3db8d188d5300f466d85b500ce0fc412c83cb1ce635dc3018e8711661fac2f185e50d561aa435287850cce22a44438407108e21443cd87b70836539c04b53438fee3a1e2d588d29bdf16d403383f12a86) (ReplayFast.packedGroup 6 0x14f42918cc70e4e19a43ac45b989ce155c2dc8411097613d43ac85410ce61262235c851108e2be49418195023a135c74b84cb1d2214fc73593391b7e095423584f3095a39f43728d1f111213ba235c53f1cd64ce46df8255109a2244423887710a6214457c9283032a5754729811d09be35bc02384d71d2e132c748815907de33ac29984bb0aba1a9c35184ef1112221c68f8e7d08a2115c07f846b017a22a43f38541046a149268fc53f267236fc12a8af925060654aea8e53023a137c6b7804709963a440ac83ef19d614ccae18dd70862351468f81a300ca1f9c05d8014895b4a0c08e84d71d2e132c74895d51ca60fbc29e84f3095a39f4ae1953d1bae3a7c30185910fdd4a0e29e853f2b6e047426b8e9709963a4429e9282abab136c08e55d3ab420252ae8d5c31cf956a623685410eb14b9e3c587810c4d3a8e03885bf083136966d283e2823b047472992e709aa3a5c2648e91086a3a2c29e853f257a39f4279853d0a7e3a8c64652e7823a394c21e811d1ca6347c26a8e971a8608bc10f822709ba35bc10181df086a3a2c0a38125141d3a8e23484251cd5386e0a38723824a299208ec11d0092367c02182f11a850476751859515f2101c42688b7023a386c34f92e702b256a4367835f02fe367caea95d10e46574aaeacea31d2e1ca4ae9c2f31d3d5746203884710ee12e442885190e021c7457c81950f8233ac299853d0a6208046a18cab017206ec07140b984824d6c44c88950fa6222c3d581ad0a0a02e408c80dcab532be47518e1b0d3e1654203884710ee4b9c0ac84b902ee12ac1ff86dd09ca1464364817f2b52573e120878726b656f699486f8ab5332b42978b5ca5cf4b9c6b78ea31c36047436484d91d2e13ccad48e7ca5cf3a8c70d869f023a1654203884d116e1b3cae784f30e5256f473e4e1b9d4614f470d411d9d4614f408e8e1b9d220ff49648e1b099a4b9a3ecc8830fb104767518595080e211c43b869f097605646b7811d09b23a5aae7ce9709b235ba5bbc19504821e049a8935a823b2be47518595080e213434f884710ee12d425d81591ade057c0a88011032a224442887c119d614cc5bb8087009a062c0d581d30f9e149c292872504824fe43d581fd1a86047406e4b778b2a101c42388770d3e12ec0ac8d6f02be004457c84b5032a213442887c119d614cc29e853f2b9e1b246648cbb048214840d48b770f9e07f43d58d4301f20372ae7c891116e16541ff852329ee1b3a96ac07925a957369268456ab9711a46464a73824a11a453955c98e8a14c2ae3c53d0a7e117c22e80290af21312ae2c39f0791570e29e853f01a2187423255c18d660d52aded5891d3d56ce27484e708e211bc97f52e786ba35ba57cc53d15f256cc38e853103a6136426a84c709ae35bc7298e911d46011c2ca815925ce0612ad9caed15f22bcc2978a95047614f457581b72b6656f474f85190e863a8c26c84d50a8e35bc7298895112e011c96c882d255e0d7442381e71c364a4442f8acd2a8e0eac6eb55bd8ee61d8424786912b7a2bb4adfc49115dd56f629f8ae681ff03f407f8798ab77236437c55b395e61d1457cd5b315f156e6460872aab6f4af473e55b58a7a5642ad9c3c71d2e14f454a8aed0a3a2baaad8c76904561d843b782f325f21d1c0b385a907863074ad7c38f072d56b614b94f895f33a5c57c8aed2b57146c5794af98a7a2baa54dca9b2b562be42908afcab57147428f8b02aadb059cab655a98a7a14fc95e845d08be56246a185fb0ae2008474f92d51cd60fc42c8925d0809506e080941aab4f14f464b851b193d56960ac869f260d568e2488c8aab431ef43d9559f8f16125c96d9379a6f21a02aced4592ab9538e38494e32919566e3c683e0ab3350043965279a4f2026aacbc2fd04ed56562d392d0ab17562c6a1559382ce4be2ac8c3fd2591563e2d39392ab17562c1798d2b054634c26c0c5e31b020252ac5d58b0b16101c42887f905e60994695558d9a764ce4696558b80920bcc69555898a7a14fcac3c61108b950163c187012809561630095838b224e72ac0d32926b555fe12e825b057d55f6250848a95474ca437a4a9b95362a8c54e557ba8a2178a730c2a71cc1481e1bb920706a555e60388276aaef171ca8d4e2f816a38ba76bc82f074d3b16762835b06ba3afa762cec506be3b5aabac55d097555ce0ac81df09e654ac25d88770f7155c61d58377069d55be25c800d0835219e933955490171824059845710ce202c3e087f905a6037c18d8264aadb0ef41aa556b8e1e143aab4c61108c1559e21a8694aacb187423155638b0e389ca0c8264aac30a9c82f555f824a0392aaec0b501bd556e0588798aab3071428b55578c0255563378628aaa702d43008454aa9716d4033841890af12ec42b88aeaa8f180c981551b86ee0a3aa1cc5b7296950ce2da85e4a58f1ff43ce4ea586ee0d4a6b0c04100763ad2694c277066220543ff4d0d9a5235846778d0c9d431e241f18e739a9a1bd2737c8a51c77235437c4d619a5233bc70783591ac136963d588389b4308e4a1c4d0d8b32012468694331b4136660b08d989b43166402483d907aa099414983951ab934361ac8599009234326ccc6ab0975360619182769aef1e2437a83e51a9b210c46f4d498f120f92694ccef1b0234a40cc83d707b60bac6bb8d7d05fa)))) (q (q (ReplayFast.packedGroup 6 0x65c7408ce515f2004c021811d0b16101c42688b7108e21dc3cd85610aba15541f78533010e1c7c38384f70862397420b864b0f5212bc27384e901fe1f5c28d86cf0de222a422182150a8639d23ebc53315da32ac37881ab0fae1d623d4c55d0aaa55ba209c4af08261e62229c0430a3a114a20bc4311cba021c67285330a7e105c20c84e900d6110c73a8c8f15ce150c3ef471f8086162c20388510f82211c43b853d0a7e12ec0088151191a013429e84431cea062c65081d308a7124c06e419795f2075c0098043023a162c203884710ee214c2ae8555016a180430484f308a612d425d800d032e3a9c6ed82e91b4e1c7c6928431088639c42348e8c8e3f21243cf88510f6e010c2c582a50f4a178c43c80970f0a384a0cbc55d03ae2be40098043023a162c203884710ee13cc25d84b502a2182430088490f3e21443e08555032e1c7c39287a519f60bb469147a58b160a942f247258a7a3284a7b8aea8e3f02d4026818b03a6038a292c49301f24fc20cbc55d03ae2be40098043023a162c203884710ee13cc25d815f096a065c0a88853016a114c300884d112222dc42887c10a661e94026871f0d9e1c940c581d301ba149424980f9048a153444a87ab19b20bcc676471f8e3e10c42218d8f08d236523d2c1d715f2004c2ae8043023a162c203884710ee13cc25a84bb032e214c05a845310921e7c4268891116e21443e085550f4a1b3c2ef85e50e4a14f46648afb0a4212449fc809101b91e9608e86f10dde157427984bb02a2154c38f8d8319b2361c67b8d4305260a7c1cc83771ae91c7e97c81d30d92149a009c4cd023a391472d8e4d0b121a7c279871f1a8a367c00986010c12337c72b8dcb05d2362a009c4f307e638bc43187a90f4a1fac00984ba9b3f14fc2db85b51adf36cc99c8e409a8b391429e853f0862110c72095cb1c91337e66f811d0dde1bc4020869f0b12342c1528d431d0621fa6a1c6050a66181c4548887113a13cc05a853d0a7e12d425d800d032e057c277840f0892123c43c854d2b6632da43cc1dd0242574c06e471f9cb61334726811d19be14cc43c8d8b04a61c7c30086091cae0bb46e5471f89e61a7c2c483f31c5e218c3d488b70f4a1fac36784b5097616c42d985b50e3e1c940cb93a290f302d42c484f30d3e0fcc66f853310f212d425d8013032e350c71788630f5222dc3f586cf0b6216cc2da871f0e4a4e8a43cc87910c2115c6a1c60105e6395a68fc4fb09f24bfa65dc53f1b864ce47384af995f213347474af983ae39e408e8e9b15f213747278589080e211c3cd880b19d214cc29e853f1976110c2188e891cce11a45738c8b191a323c20c8195048206a427f806b28d932ee0eb811d1d362be426e80d51c9e162420388490f3e202c117821f0a7e346c65d85e31a3e10ac744814725764b5a68fc11d03ae3a6c2c4880b1c9e101c424879f1a36399c224806719d714fc1a085e3199b045c33284a899770a9c6fb4cb98952112257cc04309ba393a405c53f0b6e16d4379cdbd2672399a339c4431a3519a642993428b73010c07184d18f82553a0ebc11d09be35b46b381d71ae216e42688d630b16010c20388510ff20bcc6ac88931a9d16e66b68d6b09e60bcc6a7858d00820bb46a9880b1ab1158e1518d588aa713cc6cc45418f3e177a0ebc0b5023a161c30085411ad613446b18043080e211c428884b10a61f0492c81d68a83180408e8e2f10a622e430085870a4754bc6ac449b8d6611b60b3835483af115c05a8e08823b0474291849b2baa394c2a08d9f0b32075c6a180430aa611b4203455389ae04722a0c11d09ae15042b18d6f2baa394c0eb8d4300860fbc08e8e9709963a442368405080e3a7c2a9958905d239f4ab98dd688db075c2b18e971ade57547298d43008621443e0846d01c6375c05a95d08ac7137c08e4541823a126c291c4df1add126e0eb8d43023a077c24d44ad856a4e4a24dc4d71d2d11b60eb8d432baa394c02181df2a551146a95945925b1075e08e84d71d2e132c748846b1cfa13cc0eb8e8b08d639f4228842b1cd511ae29e853f2579114608e84cb1d22575472984df1ade011c26b8e970806211c43b81590976158c1f788512506104420980150d4e154c2ae8af919d614cc05f80bd1bae11441778e9e88a3212c92c884d112210542928523046a1c9cad9441584824b9cad944118a7a14fc64641d7abaa394c08e84df1ade011c26b8e970806211c43b885309963a440ac846b03ae39f427984690976157422841d7abaa394c08e84df1ade011c26b8e97080611ac4248873108e21dc4288af9250606542658e9102b20fbc67585332b86375c12b85b903ae155c20a84110976005427b80b70fce090411e849a83af16e4aea8e530a7a54f474f85912b86375c30182570ee6123c3b08691023a132c748928309be35bc02384d71d2e100c23584e7109a22444238af9032a05641f786c119d614cc29f84ad0fde1a9c23685410a4a32dc11a81d701fe1f9a2a0c5330a7a14fc2a088a511aa1bcc6668491197511b629e853f08da19a22dcd5d51ca614f4a9e8e9f0b22570c6eb860304ae1dcc24787610d2204742658e912506137c6b7804709ae3a5c201846b09ce2124439884d1122211c43b815907de33ac299853f0b7212b43f786a70ce61504ad487590cd319a465c46738a66) (q (ReplayFast.packedGroup 6 0x474ae18d7909b2366c3d484dd1b151ea630180b30b0e0fbc02186691b4e13346cb84050812211c428884b073e21dc3e092590936038c3168d830a3e3662238c541001a1364238460ba8a24c2a238c4dd023a161cae1860b08e2374c6e583ef099a3744202884d109222dc3cf87a90d3e1da23d4d5c3023a376c3d4935905264c2a3ebcdcd267236a23b4c7290d9d1c7e1cf8408895f5144203447184ae137408e85872b86133438f87a90ed239341fa84af117211c46f54769823a1374266871f0f52161c3b4869d09be3a5435584091c420e7c23647a9823a16dc2da87a589be32ea3b4c3ef0c06095c392471f8c06095c2c3871f07de19a44058e8f0e4f1a7c392d36108091c7e30182570b0e39346cf871f1c9d182e26e811d0b0e570c26684df0c16372c7268d9f1c9e396c12b86030e3f0fd4394864b8d3e4992305c5872b86112c021840710a2212c3e092590c16374c6ed853d0a7e239c2fd8465015a00a407181d325f1182e021871f0c96180c05980430b0e14cc29e853f11ee182c20387270e421b6442388511096217c3e092592a8e0b4ca9586a92aaa18a41e7851f0a4203dc3338cb727f6507a325c64b1d351c7e02184cd0cd23a3c34f860a8cd30fbc725925b0809192e301858711ee182c38e869d25d5182e30182570b0e0fbc203884710961fbc92c85d70c51150608e8d710a82162c26e8e568a8304740068d712b8e3a4cae18dd90ac214f429f845d0bf6137472b80432686095c2a0460585fa34a22b0c53f0b6e16d40a345438052062a2a0c3f510be1fbc98186ab0d3e0e7c70f849b1d4d12d603288ee896721443e086a8895f180c42f87ef2a8e1aac34f839f1c22126c72d449f86ca207c4184477801a562400695c304c6035417c44719cae372c301952e88df059c0c544538082224a20bc4691d451046620832317b50826a2c80e283bb048ca2e40138a822122006c00d09b2004a0ecc5b700ca0a7c13b41d78b1a49ba0cbc58d04c9051e73693391b8103fe2db85b5017335d499c8d8e802700346b38013017235a42348d6901aa04743b9822f0ec2087c29f884f1ab102e607f8d63008604742c5840710921e7c42688b710a21f0405a81270a3214f429f84d7098e35cc6b5869f0172177c36786650e3a12a4298811703a6037205ccd630086162c20388510f82211c3cd80b507e6049c66b85330de2110c67980672a96106c23884e90e4a104c27f84fd137624b447c80b881ff10d46b484691ad203fc21e8cf281ff0354117821f0a7e021c70d40139aca004c2128d6280df1e6425987ee802704746b280430b1614fc99c8d51024e101c424879f002610c46798065068233ac0928d6880270a746ac400d823a075c0068d6d1ace004c6b98d6d1ac616240218407108e214c05a80d5043e089c101806f08ae18046b880ff0956139207fc53d1ad60ff49648d5b06b60bcc6a7406f824e16240218407109a22dc42887c1108e1e6c05a83f319ae14cc29e84f309f235ac1fe92c91ab6096435080ff0dde1bc43f78605089a22a4443814709d613b40378418828f14fc65a851d16c9049e29f85b70b6a354499c8d6481ff1a84367851f01c501ae5b0851d1955004e2648d6b09e610d46b480d5045e087c29e853f084a10f46b28cf3028e29ca006c4dd15f2075c08e87690ec2133400983ef0b16010c006806b1cee3a0434f8407108e03f43f7825304ae364c6e782e90e8e39fc39489ca81fb14fc2db85b51b6e4ce472e406b808604742c583ef099a14cc29f80b501fe339c74a806b11c603f4423885110921e6c91088530f6e1f043cf845708aa077427c815b024e398c99c8dbb0b6e0194a1c827729f217942f186df0c92064c3788d1e824f16d4033846f024e106a0adc2a71be903fe02186691c5d01ae08e858b099a345c21884071cc6211c429815b08a9003657c81d70026010c08e858b099a14cc29e853f0aaa00346738e771d2a02d430086050c0e3a4c203884701fe345c2188e63032e01ac03784431d0a11a46468c8f15ce13ec2a187ab0f9e06b20cbc4cd0862398c3cd8e77115e056e23484431d0903fe26680ff024637d2093c5e5012e1bbc3788d1529cd03fe07e80430b16101c42887c103ba21243cf8ce70a6603740ec82f31b2e0a943d283410dde1bc403192fe81fb010c2c5840710a21f04229400d8aba155457c81d70026010c08e858b0a6614fc203884710a221dc3e0819719ca3a0420b8d1301fa366425a84bb002200340ad815f0822192c07f8db72672049c0ee820908a7046406f4209a8f211ca0eec04303ba048406e4127891e112207fc8472442010c14f943904ee21e408094b881fb3394021858b080e21243cf884724421e6c2aa85330a7e1c1c27b80fd2a96397499c8db700ca0a7ca1c827729f217941a085e30dbe19240c986f10232048497f40fd89ee1c1c67280430b16101c4248873108e21442b083ef0a6603f41048c99095e114c07f80b3024d114e29f84af0826005472e8065267236da093c64b19ca14cc65586ef0de222a4455886f042a182c23981270cde127a104c8770aba056c25c819515d903f632584f70e0e010c2c58407109a22dc42887c1108e21dc3cd855d0a361b3c37786f1114a22a444a886f01fa11dc38f84e90f5103f610480fd08a6153238fc86f042a150c239441783ae) (ReplayFast.packedGroup 6 0x10d42ac8dbb09b6370c34f858909aa36f404683f100c214f429f8db90ab636dcae18da904ae1174ac485fb10ce37022adc53d0a7e11a42798c8c8ab314f41fe92c91b5a132c1ae8dc289ef14f40ac81571b7656446d644e1808e01243938d7482f701dc15783772a3615cc1a880ff86ee1ddc11780fe828f369c1ac8e20824f3a6c1ad8e16815f04946f8408d811a162465d858b09ed023604680af0172016c09382a914e5049e2128db4811b02bc05c808d05e6051a046c53f024e4ce40bd83ef011a2be447188490f3e01847308daa824f05ec1f7808d15f2238c424879f015e02e403082f3028e39846f640b98a7e02e2057c127197613840468af900c217540eb814706b60d7c47380ae83af00ec2c68e61116a1fe40eb41478a7e051a093c5d5024e1592270c53f1bda4ce46d54127824e0d640574127811a2be42708afb07ea1634030853f0d66136c0bd88e310921e7c9748127267237b47308e6c89ef136c0bd41278d664ba42c6808d15f201846d58dc11cc2506409344e189c2132c65d44e18a7a0ff4964835b015d05ee29f8d6e824f023457c80fd8076075a046c431011a110c72f408d886237b433d8761091e17543b986991b6a03f404685710a7a02dc6c782a3024e003412988f909a613844778afb1cce39742798bc1055e29ca093c43101fa36d405b8d8f00ee02342b98777045e0d640578a7306ee0abc1a880ff87560c4a07ec43101fa363c6da8cbb011a15cc2ea80ff01fa363c1af8cba81ff094c1ad80af14e60ddc90740fd9b6a02342b382ab2725023604680fd015d023653992d51b6a0abc9db808d01fe363c05b835d197503fe1ac808d9b6a0abc0308773045e1754006872704a623e46c785630b1a37b49168e5f1396570c42a8e6d1cba22c492c955680c317542d785b70b6a018457c92d5011a1c9c12980ff024e02bc1ad87a4824f16bc2db85b500c22be407eca7325aa32da046c5b70b6a018457c85af1b6a03f407f82ab272602dc2b58cbb06ba29cc04680ae81fb0d640578cb514e502de1559518811b1dcc1178db506ee0d4c1a88023075648b414840618b6a16dc2ea80b719760184006872704a623e407f805106b6224c05740618b6a16dc05b8cbb19c6367c01e8cd70b66153c2ab85330a7a0d74203884710a2213443b87cd0f6e22dc05795b515f601840ac84b9030a12ec0e981b70fb21764367871d0a3e14c440540618b6e16d405b8cbb06ba02bcada8afb19c6367c01e854f080e211c43b855702f612ec0d185b50b6e338c6cf80b719760d7c07f817b00c2335c0d085330b66155c01e854f080e211c43b835d015e56d457d84b909de22243f3888310921e7c2d885590ab606ec27f85010f3203f44539589011a1bc42b0866d0bd102be29f8bda80c300f42a78407108e16d42db85590ab601843cc80af05e223e205bc5b50b6e338c6cf803d19ae16cc2a785570ab2156c299853f09be049c26b84cb080e202c57d884702b221dc25c84bb09e613dc07e95c319ca068c0d084ef11121f9c0308799016e1f5a672c5b70b6a132c57d84d71016155c26f812702b2338c6cf803d0a9e101c4238877097613dc25c88510f6e1f3466b85b30a66061428e87d90bb22c023ecc09b012e08dc03180610fb213ba671c5b50b6e29cc67284250b6a16dc67184db1975338e2da85b706be338c07f4ce58baa13741294ce39b6a337e154805a99af14fc671933919b932de6da8cb5855e01dca8d4c459096189e92c862697b7385499c8dac95f714fc6dd93391cc52be629f8d0f267233e2539c53f1c524ce46d849cb91ce159465d872713961c9c65d8a731ae9272e29f93391396363a539c35b1b59272e1ad8e1491f314fcac648f7a4421eba473c25302ce239c43cc05110f1239e129800d2b16137469c40ff8a7e03fa449c16710f307f40c5484f85460a9467f456589be094a2b1c13f2649094e393811d1a9e158c12942ef86ee0d42129c00d1a4e15946b8811d0e4e0bbc6b18d4f009235cc427858d080e14f4a9e8d6707e61634129812710f10bbe21a8d73109e14f40068d270aca35c4a9e8d6707e604743938d4f0b1a094c0938d6905de228c3cf8d5910ab1634151885485df14f40068d270aca35c4a9e82ef1acd21e642387ef05df18241778d528acb0034693853d0a7e21e43938d4f04a6239c4498d73109e0474093858d07e61fac2d585651ad210d46b188638092101a2b2c8e7024e35cc42783f30aca4964337862710c61ca46b184d51ad923be29e853f018e1192473c6010c06359cae18d5291271c9c6a7811d0ac7158c26d8d6290f34af46b345638b1a012420388510ff2158c132472785e21c9a431c7eb0b561002427c53d0d3e1a846b595911ab51ea629e95c888e31364238472788e2003426c8d2688ef095c2c38c4488e30034238847705e20f1cad88d348c970b94916447785e6003408e87730ec21a4c23b82f11a7d11de23b864b0ce20bc46a3464b8a7a4bda2a0c1a90a474df41f1447785e234c2238c00d05e2349a006c00d2b120034ae1811d0a82161c23881271aa6095c3018477098e135c26a8d6b1ae6358c1fa872688ef11c400695c31aa6150408e8d6d0c06049c2c384771ae6132c26d8d6b1ac60fd4202884b24b2148a23bc60304ae19a43948d63099235ac1fa864a88e3150423b800d08e2))) (q (ReplayFast.packedGroup 6 0x351e28d94d09a8b124ca48480d8c9220326a1c23b29d134f63c693c69a5b090c9e948f187b623c22b1c2450ac534ae02082649a3f162c9a44d158086101a689c5871c4d33f62c8923e99f3161caab4ced87a65522675c24527a9339e12d933e8a9314d42a44ce58f0e4902431c59910c5338e3ca83ec91df06744774cdd853e50e266cc6552af9335e0248d60997f08eca07440587de101240cc257103111c60bb84709977042496e4cb7894232fa007c00f1b7d32d610b822302952f6e2da85b721b52f062c588d296232eac2498bb095f702cc30182d295f317042e1877894e71b7c1b949cb857a168416149398a96523c23a4937838a144a496c76d0ece1afc99548f984420864101407d80fa08c2477c28107190f7e18f83df257216f2473c249020a08c2471c5b704ed224e449835906be468a449d02906b64022444c88906b60d6480f4889a00e0d7c8cf486790ce46ac1af900a90cf0d6c1ac902c90ab0ae49c1484f83320a5c14a8cfc901750741aa47d98a7e042411847d7847e06a23d2c9371272160a3bbc239048608fc4f846cf86720d922f2d02321260d7c8fa45658cb2160a2b1c32301ee125c90e92da8ab703e424a864708e91426067850908c514063af87670e8d13f60da8787047614749ad8899112a225c46c882d255e1bec948835d03c913de29e947689c3191cacf44b7847607920f3c23b03cd106e3c394cc882b11a464842278f0e0904a1794e683af0d7c1ae8d8281ff14f428e8c96816f1a4c25440098baa159426d80ff0012395c2d180b71b161d041ac8e1102b71acc36a400981fe136c05b8d8b0012392403084431a16075c6f5400981fe02dc26d8d8b02b6023429e853f0baa089c0068d392ac6002495e8e44844f03fc05b84db1b1602340ad80452ac502de26d85d502b603fc0078e25016e342c3b9822f0ec2087c27b82a900a634e4179841b05ca37ac0a28693245a4c220adc0ff001e056c11380b71a160a9c6f542278526016a0adc0ff09b6362c15184db1bd503fe20a822705260e7400782270526105407f84d70baa137c12980470b16101c423815b02b212dc20d84fd10ee214c149800f011a0fc4030822f043e14f429f8d2b1b0635fc6cd82a704b21aac2b08cf70fde364c03b84430bf6052c23280190155106e07f87770ee608bc115876f09ee005c17283c3245a4bac2b991fe81ff1acc1bb835306a2008c07f4415844e003c20a8d87016e341c1538de6882b089c1518de6844f105425b808d0b16003c2ea82271a5634d439380b70552011c6788407108e2144424879b0f6e1e7c270422782b6023400782271b0e106c05b8d06883701842c585d5001a00fc20388490f3e17942f1878510a21edc423887710a61e6c0ac86c100ce552c716841b0682191ca6680f909ae2374719886f0ac211ca113c08d00c2162c2ea800d007e101c424879f0bca178c3c288510f6e211c43b879b02b6056425b86c1001e14cc2ad8cd9044e33dc033954b1bde106c1a086470342068c27394cd01f2235446f87e7114a140435384ba844f05dc10f82270a7e0abc22184d71b2a366c10181df1622124458b455b811a01842c585d5001a00fc20388490f3e17942f1878510a21f043db884710ee214c3cd815b02b205dc25b800f043e089c29f80b70552138426b8d1b0406077c2b08b11162e039432384912921138603085e50bc61e140bb86c1043e089c0338def1c5a106c0d194cd11ba135c44e82030a9a05fc58b415b896e02342c584cb0d82003c03085d51a7a003401f8407108e2144424879b0f6e1fe43cf815b0bca178c3c284e11b2e02dc68b80671bde106ca7384ffa99a220446a44e188a637d20adc4cb02b6365c1518df482b702dc0ad8d16896f023425b84e1008e162c20388490f3e132c007806109fe156c68b80b70886365c42a8e848ab7162c20388490f3e21443db88470f36018403382a71c5a33ac74244ff899637d2270c5d50ac912de2ea856509fe13842b184b70ab6368a25bc047011a162c203884710ee214c0ac84ff0d9e12dc26b8d9a896f14f4a9e8d9319b212da367c4e109fe158c42782a31bce003c0bd84fc8ac70bdc2c58047080e21443fc82651b45156e1518e0089ff1384007805309ee0bd471c44f78b5213fa270c00f09c213dc2acc5a900a613fe154826a89ef175427084df04a6011c046858b080e21243cf884710ee003c1f8806109ae13dc2f1829307320ddc27e8d9b1b06154c12c86ab1b261fbc2fd88ee89fb0a8c1ac8de089ef162c33786711be235fc221884f2a191386270800f1bce0a9c1518d07016e361a270c58b00c217542708727008e101c424879f0bc619c46f344e19b0e10562c5950c801f1754007800d0e4e094c6968d7500a2137c6e1835b112636b2007c5631b7a135c6e1800f1b820d7c1798d74801f15646dd808d0ab636cc2ea84e10b16101c423887709ee158c6de84d71b861a7c25d86cf1b6e13f427f84b9109649643cd8cdd07e2018430087ef001e22bc30085331376105449646cf811a0fc403095c32b1236a423b8dc08ac702342ad8db30baa13842c5840710a21f04423887710a615646dd84f719ba14f429f84b71b6e117c95e80ad24ae34b225bc5330a7a14fc27984b7194212ec646855d0d4e115c5758ca5017a09043c395b28ac313ccaba8e2e8ab7) (q (ReplayFast.packedGroup 6 0xd24a27d5ff071d39cea1e86c91ce54ca6120958b26521e1ca2756038efa08ecaf856018af6198a9a7d34f26b557fe11083b6abab1b443a354a382fe0ce40d494a314e5543e12081930f0a4b240bf867b2a1e06a2a54c1b72baa52a2afec48f01aa4f02afdc5212be557e6028818aabef09741308388abeb4ca437b55f3846a4d6c44c88970fa64abc9e9d3d3035157c629086c92bb7576c9ad55efaa221c0c472872cabdb17042fc55eb81520b1293dc03b24f603f280ac3911c51159632e8564a02740543389012abd312f449b55e7847e579a73fc193048239faaf3c17f0a81579625e850ea8eb09841fe86bd0b0523261c8947504f62322a27d4972996513c07055e388820b027e9cfd325fd4eae21593aa9c77220471d46fb84be09746eb46f78df61d2c37b55e18dba1be2ad9c0912b65577e08a8230abbb1e1c36485452bb7226444b88d911821bd43a7930eab3f14d45788ac5159a2bac3c3959e967b2e149648b3cabb332cc9648c28abaf1c040db872d2bab1f940f255d1832a4192ae5c1b729a1572605482c126721122a23c70307491cbea23872eab8f2364460952f8d9254baaddc82706e556de15182951de556ce3c093f8ab533b7c1518f42a1c756a487155b1894e17c434a50e3a12a0a548715353a76e4d4aad4c2a3053a40ea81fc2a705360a8481f5463a8c6344268ccd190de9567e36f94e2ab1b2fdc2498bf2ab171e1c2a65579904655e2abec02900460452abcc82d06de0bf41d255758f9e06a2ab9c7872aad55be0bf93d491e7048c0d344b782fe1e1c4798e7c834f05fc65f85211132225c3e992af034e082c25b555f8a2a55762638516aaaf09042a68897255e05fc73e8d6d0416555609181e0a9c70f44a71532da65a152aaa7c27b057d4ac6120823d145141a6958935aa0cf1e1c5e44fd3854e0a847e9486790ce3f4e7e990692141224e44990991faa0d7483352ff9d8a4bfaaa4c1b52a7b0654a5c47d18d921df43e887d511822374a97c72b0e9e1bd2a93c079090d41a61ae835f20d1543e3ea88dd01c149c60da94d0835b49c40d6467d8922090433e5501a55e07a2479c20b11e5536ea6d82a705463b72a74c19314e51ec604a879d8f621e72a6dd09505423cf2724c78f1c9153563c39496a9a3064ca5cc17f270152ae46088d6a92f0904a6d54918f161532a42c78b0a9a3f5e1208ad69fa7219c7eb488991123f4a9c0c235270206a21bac2c128f20b120f3c54b1132225c41392af06ea082c0f3547984f60e5aa12d4251a2151de0338e2f9c5e344291cd239033d19f63c5867d0a9949e601d9278a8db51b40d44523847e05fc29181aaa8d305bc1185249a49206b2a1cc03b01fa019c93d542f8f0e06b492486f4a84b22b491093faa78f05fc9e3541f9cb21fc2a07c3592341001e3018629117222fc42f87f9000e09929fdc5bf2af14fae0b792dc9e3b08e446d4e499c92152a77bc0410d52549c1324ecd82fe0692762c2631d8a3b441ac8f1e835f06bc766420586be3bda0f4c1e9040a07aa103c04504c906be1ac8f1c835706bc10381aaa7ab08dc2908cbf278e226444b81230fa64abca5553d3841607929e3c521197e4ac40f553c3a6724b0c187520d838e48329d1c44302954e7e3c49064944b28ac5129383892228a29bed1cf238e19c48e253518f164e3a845d08b1e560a74775508b854e0a6c8665065847e4faa7e9d08b1fa60d748325343a4d20e3a99fc5211ca54c4e0e783b69dc3020c1464ed39da60a74770500980fe4022984c5b703b21fee3fd85e2a5ff3b147724e978f1208fc74b52f3847e3a2a973cae11ca62bfa616c195032630b2551c6c9154615320dfc6c929990606a4b8cd482ab1b243be80f90a7608f437a88dd11aa1f5443782152a2222940d481ad08e6055405e870102fe060404481bf0f414b761d68354a5af2cec964c2410dbe064c3c3854d11324a063e9882711b24a02941c70329094a0653981a906ba1bd28edc67123b5409e813902b8cf619dc8155027a04e19c4812526f8efa1b2437a525780ee01d41c7523f9ed6048c76e521d8f0e09042a65219a082483e7e5903386ba40ca8fac19327f1425e92d92d8a047489413b485990022164940500b85fa485a804c37d051d401e8048677200d402684f867b212d401e33890949d3f019c1a04e97a9aa543c1f14e9382560d02748c0391db537d63c38df49d170f8cadd883c9d0b08fc7224e838c0654a2740c815109539fe0bf8e7da6a2153273bc6df0de939d60d4820b03c139ae123848f1c89398e2db85e29cc3091c7224e5fa472062a72ec2290289394e9998e49a52a2112722c78f273e2112717d313012938a612683ec9c4f19842544e2182fe53da70dc4a3029938660bf8235278538560b884c49c130a9c9794df5ab7a15326f8c4790c5d1ffe3df955c81cb1ef43ff40e18dbe1be2001c0e5000603826f0c0432b3a10126ecd3290a99375e083830e8cfb226c463867c9ba31b246574dcf8612198a6e0c217044605126dfc8f7012936ee23c92a69b7355ec2034db7808656126d9c249028936b646a86f49b0301944238851109248843db879f1b0136ae11192189b530fcc70c4d9faa1251a26b8d3052a0135be29c94b89adb0904a1247db86361f6a519c57f14650f7e12183de8ed3163c3b44d67806e557a6b0c5871cc1) (ReplayFast.packedGroup 6 0xcdc94484e50a32315cb4a8c6d0f0a1b7c070923d06e1315e1908c551ca6302262ace8b0dbe5a525b6c3fb2c02151e084848683d311040a482f103d10cd6b558c8483d310bc22096092d6e052407680d5288a10ec3af87750ee61d9c57c96450eda0af4b5a96010cc64aa42be93d9066a40541c7833702e60d1c28b83c916da07a225bd67318ae33120f4c5d5195e30b40f486c10dee235446b882d103a151c25b968b2c5a2b82616c7870f1231fa5b6c173066e1d9c3af87750ee62be495485170baa2db43c281e90d821bdc46a88d7105a20742a384b72cbd151e59f962d2cdd12de0bf836483d317543b685010a3212dc0f4968b2c5a5a9c2a344b7985a59dc5a796a7096d30b6729966e83d308d49e9967703d12db6b2c968d2ce659b40bf969d0a3a31f219ac44102921d7c3ba87730ece2be4b2296b50cc615f4b00842f2c125adc9ec92a92c220af407680d5288a10ec2fa811705260e5c1ee83c307721b541a88b6d066a205c3da81170ece333c806851702ea05dc5778c2d21c24e040db81b518a943865bd94f716dd403626692ff1112019c04a803d007600e47e84ccf99a22c145c095fb19a92db6b08875f0eea1dcc3b38af90cc60ee41a883c30daa11040a4857d2c0210bcb0496b727b24aa45b64cbd86b640325b6c441029203b406a94452c1210ec2ea81170ece190465e851702ea14c40bb90e11536333c3c296890dba0654a7b86f916da237411a9534999f32aca4c8c3d199e572c5c24cbd887611042ea84ab099a12fc2638cbd0f0a438454d96891c771b7471d94e6a1c3438433b91e321ce42747a291f78b3212d2870d1f71e76424c25a90e0997b32ac65e88929d171e2474556b9864208fc11c8a90ad6f041404256b5857a11040a49609085e17d43af87750ee61d9c57c876d0cb204242439293010a0fec1cb9687071d58a63b3876d098258a2b59d56d2b255a4e09c81412d255ac6033927d807649f2b57d68b198259f45bd44158cee1052979c78925e52db65b68b4316fe4a0c59c56ad80fe592ab55d6592ce64cfc66a56a7848e5a9ab54cc7f1d2e30ca973d68b298e4b9ab53c23b04822a4ab2ed65d18d15a963ba87731cbd5a4e12d80e701d61dd43b9876d072e0aa4b4d921b071e51a49ec55af8c2e0b8aa1bc1052c023974b3c9437058a0b0cb4982672d4a592aa1bd6011cba59e43ba87670ee61d7c3b683972b5e4c541549436ab5f0b04ad782672d4b0d1ca7956a382fe5a72b50d66f169d5a7e12480ed02895a763c595f29cbb086472e569b820a0674042568dad1a2c12b38c5672ce15a660128021002e0a0490d8084ad2f592c16055afab5e0b0ab4acc1706422f3ab49c7750eda591c8ff82c2998b3314a9e8b04ace759cc5a9568d95c60c84560565fad1a2b5a5a6ce612cb25a2cb37878902fe599256ec2c10b5a09742b245478f0e4d6c44a8897105a4abc56e8b3e896f0ac41cb838f066e059c1a384e50a3207a60f48e612cb25a2cb37878927a507a66348547112a225c41692af096e1e2c0f48b3f967e4a445a644b7acbe4b9c25b8b50ad231d9c3b682c1058a0974b25803306ee05d426f84dd0d7e16b42b2568f95de5a361908ab8ad172bfc56f8321157928ce4778a32ad13325c60f95cb16b15a1e130858306964f62b04c2192c115a1611a968382fe51bab40c2f9077a0b8ab3fcadf046a2d3ab3ec1952bcd4e3e1cb82a9071d2b763c381e983d24e3c0bf8adcacf709a42d6567984be096c17c52798b2649e2a1bc6630c2e0be20f5d61d286e07aab3bcc6b18d21244631567585e20af2b39cb2f06422e02b37d66f16f559c62b48662acdf0c845954c57836e06d462b566d8f1e394c9c785190a2a3292b16ce53108a146441e850111b258b2b35c51f194146ee79391c7236246ecb34c0672ccf16441a0566584725874a1b81e0acc731bcb018b48ac0315d4b00564b8eea1d9c3b9875f2c9559861db83c8acaf597c6368e612cad597e6688e61190959761908bf6acb71854230565999a23204b2bc32118112d2e63c96031695595673095dd18f1594e35992eaaca3030c0608230ac9f2c44511564d82de0eb41a7564ba62a0a420f3c6df03cd5926643960316a1591e2e085cb0585591625393bcac872b94b018a92a88b085ca22564182d2062ab1fd47509c930be0c98c2eac7b132435f563ba5da1b52b1cc4d7098e24b2b1bc2412bb558d611a963382fe583ab18c25f04c2269c989898cac5f1e04af9562d8d821bdab03c2192c0d58ae0bf82350efa1b2468c56298da21afa70dc1090152386ab07c7010a3e06dcb0755db8d921e1caed56279416282438186df2c4d50be0c986df04821b24964812b285d589e94088a6a0d314848348d42ac4b1e1caf84bd19c262f42b11c77d2a5d538e36f853b29c558860ca939e83cf08ec0f355e98a5a57a2940c1930dbe4a02aded58b0dba56f2b0fc51909c952c612f825d04c252c2777ceef054240eab0ec23907c5586e12e825b0579586646c86f6ac2f17dc1625615848a124c2a6557983261b3c19c95791035584e2238148ac2315cc2bc8662a7a705fc11a83e3107a21043e987e327a5583e0f287e58fca4c3ab06c53b0326047a68cc1930dbe3462b05c38b0712067414655fb8f0205fcafd5609845205327f2cfdb052a3f92b03c229029558163b3876d2bff))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4618f958ca5cf2d441918b22990f321c1918bf0a5bb1b7c74552d7892e31aa520c31f2b1a3a12518ca411462291a5e6c323179924e63c08938a32b0d648ca528384860cd2601cc0314694a06b138a1aa4e31e243c28a5ea4db2474190890ea47b0c7c5ea4a31864228c2593c6df24de06d4381833924da2352590cb1f16422cc49418b269ceb08d40bf8e74a41b30241918cd0a4072a1c4ff8a452c5628528ddcbf9063e31aa642c6dd1d1531f651f8321151531de3648c7c97d305fcaf3820b2cc9296e53d8a3794b628da51ccbe9147129ee53d8323063e31da601c32114b12fa6642832b241929ee5f4832b180528e651c8a8294b7296c1908a7a95c7302418f8c8095832b8c18f8ac0990b31fc18f8c0697df46ec5f78c85063e30325f7d20317dd46ee8dd8a88a3ff2b241918ab293eb2c14560832314050a2e8ff828b13f60c844fa520d86462faa8ffcae114020c7c55f51f9957a2bfc19189fe947328e41908a5ca377480c53050e185a648949fd5077803a00ac078506b87da08641c6501387220ee41a7500d802e54ea7ecd54306a93cf63b3875f2ba939fe6688cd50a422e02694ca85151a148450c4c0594fe331c1918c0483cf02a40f34ce58efa320a667c7750ee61db41c7823116da4b72665c0711a511cbe290872e98fb05fc3819578987b168c31f4b6d8eea1dcc0b59468969b072c9064b4b8f1a0f8a59fc38b055e0e3a56ec0cd2b5d23be33b91f8866b1e241f141e783ce0cd434293dc8b831474633436fa93632ca19ac33527ba079a19ac1e70c1a128c33185c10b960bcc16041e983260dba0f3c1e903ce05245a581e703d21d7c59f81e7029259140f482f1029251141cb82eb01da1d9c47741e7ac8a128cb00848f066a07a43b3875f15ba0f0412690150786333c0f382c104b6099c1788dc1028a040ca79965b198a2d346198aff16f658ac6694b4d999e2d345838a9b2bb92d363c38ce525ad079e24787750ee609b4b56964b020a051411880d50362079c6198aff29a22dea0f3c787169a2b2454f94c703cd2d363c392d7292e0904af88c3a95bb5914247833518d63984654433583d20cd40a48add16970bc41624add83d20cd43af8add167f405494993d7020a5a5a599c5c908412b760f48335029251141cb82eb01da59143b382f111df0b049048281076e0f2447787670ebe572426a84db0e8d23be0a480e7288a58249f68add16da23bc2244add858209740a480e7288a58249f683f9084a4f64b48962909962b72477c4c92d21176e1908bfa866b07a4b22811705261dd43af876d091e128c21a960111de38a4b2382c52afe0b0c1338335049203b4b4f8dc11cba0414a7991ff078e059c10185192cae5974b2f878504825244b2a88990dba065444188d90df24fe427786710bb6019c1a091b6866b23bc3af8e292cbe07a447782c505865914251964705e239746e0848f0ebe38a4b2b826704c64aa421a87670eda0cd41c58337169a2d2c9348517167d0cd6136964b066a008c0c5901316664ca40bf8b4e966705fc59948efac8a128cb088435091e07a408b82930eda23bc12483c101da5a7c1cb8dc11cba040ca1b83692b5e0be4154938f078e5acc10185192cae597cb2e87852caa09049ad86dd29ee065444c93f91106236401c84ef0df2019c33885db012a0d043d790d7244233725b9ce6118d923beb2284a32c02123c3b3875f0c8223bc126901507860ee463e825b04ce0bc46e08145020653ccb2d8cc5187a2dccacf8aec96e71e1473f8ccb16722d9c5a194e316e5332e11a8c23250258ac4188c5d9996523462e4e7f8f0a4b2459a8ce5848257c4aec4c3d995630f4acf4cc5897e145a61ec78b16c239fcafd8c3c98fb5914251961106a259c436a81e9022e0a4c160964b002e017c011818b10ce4bfc338927b1883428c60dcfd906ba41aa477d64509465804b08842b086a123c3b3876d11de098cb498dc11cba4e3c19b8b4d18da2d2c1aa92690052596c28b965f167f31a4b53958b1132225446c882d167d2d2eb228c6d086a0efc5a596432d152d2e6348b491c422d2a5a6c78d2d720f8c722883d2d1659bc40f817f06c123be1cb96450946580421a848f03d21dd43b387730ebe0b0412e931505020df4331861705f2035409c814127b208c427b81b1038e2d3463e88ef10662374b2f8b3f169e54f463a4b3f98ca53dc20d817f06ba2cfa477c89d18ca5214b45953d169d12de25b867b0ce23cfa25bcf3d0cee3d2219ac3211cc22af46048e9717a507a6b2282930eea1d9c3b9875f0eda175457c84410bea10ec21781492c12511406a80ed03d20ab41588e2916da0cd41e48c1b11de0e2cb4392690c2a145c66284b719ca2b846208b512a9231da672d62d0f125aba662c117198931f6b2c967326a231f2662d1bb0cee46dc62ad07718871664a864c1b84da052407680d52c9604140a682331836310c63f8ae1190a339460c4c43995e58b4b54968a9837315460d965f0f0a4904b4a4c1bad1a59cc6219271183531561908c5517f50cd61df833498af1acc1a943358eda11040a4960903d209741589645085e2db462b93ed087617d42ea833498af23bc1c5834727b10cd63af8e2904da052407694452c96008c082818b029a08cc62b92e7066a5aa4b248ce51ca62cec2908c3a98af1d9c17583b72c76) (q (ReplayFast.packedGroup 6 0x2a6a303c7030efa1b7c19c88ab105e53c223ac0e108ea2d7224fc17f0d92384c64c41558dba06540aa4475841e038423a8cad19561df411e875f0eda05fc3648e13093e0e441f683b904320e2c19b8365103620b4a788c52893f038423a8cad19561df411e817f0d92384cb158c2a88eb03840f38a85150e28543be817f0d9208d4a1b40e1841e060424f87dd01c211d432a9603152e1b243c096151132236420d8a9888eb060432a949715a503863ee81810caa19945848ac315ee229c1e980f70f0e25144a4875f05261d9c320876d2c2a351444a844b105a0384565839107da0ee410b821915aa0e2c19b92692522145c57e40e18f0e585444a886908ea226446c8d450a6a1b7c07088a50dea16d430386c50d96518a3eec1e713f9127e10781810caa090424f87dd0f0e1f9447984932be22d5a479c78704821d7c0c086550ece1904ac5889911b2580c364942f299a23cc6a2844b13ea0e441f682172bb6146428d851516d527d6120958b0f0e226446c86c9299a2cda479c6c9299a2d923f2c7dd0f0e127c120875f041e060432a87670c821db4453958b0fca22545b4882d1a8a112c59e839107da0ee410b8219168e0e2c19b92692522145c5bc48a7892632523f2c7dd0f0e555c24f47dd893e060432a8cb3292e55bc5b0449f83ce127c5389603141d127e0f38a19151a34a40bf962e841f079c107849f15c63004634449f83ce060432a820f093e1f7457287e515b22a4c24986c9197e226446c88a684f301c413c48a788362b6a3f2c31f25062a4455d88410926227465f47dd83ce060432a820f0fba2d240f381810caa083c24f96a70fba58943c396a718e62d54249817f1cfa065463c47dd97e6391224fd6a715822d4c644849f18e223cc9e3449f8a421e040bf81eb02524f52107c20f14ba2a144ff8ce5142a59f453c420fad4e083c5068a632c062982107c78f07c6210444e8a6f14e2084c507418183020f1c1074411832a4924a66420f83ce06041e0828b041e2fbc51c84112a9231acacf8a7a88231e1c11e83c10656125c643958b1132236436494cd14f5083e0c083c703ce06041e08bef14720f0451b828a8303079c3b3875f0eda0604107839107da0ee41e18233042e08641c5833724d2104424f89f523f21e1c3f2946902522a7c56887dd160d127e24f88a714020c8c5c18b4516f61b2438194870a32146c2898b7494032cac59895db0a32146c2898b28914f52945c0449f914e127c0bf953518b2334ca37960f0a32144c602449f864605fc5008c0b17be1b2424f94f094031e1424b9556914f48340bf88a718be28c466a48a786461e2c24b8be30fba3042208c41113ea27c44fc8a0523f21b243818521290d10465008411114e2a2cb018a829403286450d8a152bb6146428d85131425229e208878502fe229c28c851314022a1cb078a7e940357ec28e8a80914f57cc543946f14a5104652b8a8d1a525a0a107c41118d610440f3828b17de083c3c4831f165a148c0918b268823308410742138efa4aca107c20f03ce29b2107c1e7180506060f3864108220ee41e18a010302083c8ff83d10dbe229c54f8ad1160e0ce4381877d0425229e1918ab2841f083c612823d0f0a0c8c58f8bd902fe1b245e8420f8c820f4436f8a49149a2e0c5a2877d06721c0ca748825104e20bc453820f074d29363ab8c61285e31623abc17f03261d5a524c6410f0a0c8c59083232c56064c5f2817f0eaf0ce40da811f29d21d4c76b8824830327d40c08bd7187106061ee875706460602518ce7f28dd1d5e0c98be3165e304419c817f29e2047c41887572b7528063208a31149228044fb89f113f228143c283d10dbe0ce43818213a9e220c441788271156084c5394a49946229245238a0929c62912524ca311492285c51d8a5518ee2a2a524c6411462480c3c283d10a6a0904a879280946327d45248a1914ae2a3411a817f067234a4a37441183ce2fbc1458a31149a49c41df823d03262f34973817f03521f3c41194e906721042938ca4d03ce0a2c5f78a31047a4e7c5e68c86949b079c1458a3117de49c41df8ab503262f3450694a3149949c6518927118fa1b7c739962b14194e7e3be86df1ce658ac9734bcd8dbe3a2c2ea8193273e3a5c043826d2c4d28c65e68a30a71f0d3c011938e95cb2b0c18f8ae498030c7c605959f1801589e1cb82c299cb1e246724bff81f203dc5ff5601809603c2aecc2f1058107ae0bf81eaabab0c7c5fb48ed8c4223b2ae5c2c506fa0b02ae4c1951c3156f633d867723f9567e364877d0486236c91ecd4d29992c9e3c4923c956b08fc11a8a0c95672a445618ab5164e2acaabcc8d524dd5526643831f181d528611a94a0aa7b183431f553b848a562a5f9c49317e60c7c6314e45848a391263ecc7d14c554d63c395f1196154061e18cb0a9c709043c395f12a1e292aa68c63d0b0528de52c878718fa39cc36e8a36a47b0cac18f8be916592f365e6832b2479526e6a18a6e95a70f0455087810fba0ee456954998782350aa4bc49319255216a8088969a87350c6364b5396a60c7c5974d43863e2fea644cc11063e32223f2c78728d22a7c5688b07036a148438187e51a8551a6191849715222ad43ee8ac297af0c8c5eb54379c2629e29ebc7872b794e3e08a8b6ca703550cafc4c19888e0af25e6cbcd1831) (ReplayFast.packedGroup 6 0x155442f82d2a7ab507c13253c7955e05fc58c48a786721b7c38188a72af14f163ca8692914f208c41688a6a52b148411d9486974f2e4494a8ba69d7b0f6c32f87789d633ac475e835b1d554efe9958698a7230934a2641cd839a4e42941c04b25052bd60bf8af4a75314ec29a8c8e8e5b51c4396539f8e5a500419a5399a67a160c22c8514a72b1abc3588936a7230724019538fa8060f8a9b8c2230a2d4d8e0e793e2a67b1c4438a85828bb7176c65753078212122a973c0cf08c54b16394862aa567015406380f0a52314e429a8c98a507031c01942d58f36548a0dcc85f01760b540dc879888af180422b5281806e0252938c7f901f949269c98567276d1fb612b87ec9c93091c7244d8d8b46363291ece65100548361268e1aa40b18cc9ed5203847a024492551ff81a25592831d20505214016831835f06b640127cfcf6f06b63e7a831cfd106ba418a8fcd41d06a11ae61ae904a8d6b1ae435a8778a1b755a4317810b245940fe80e835923353ebe2e3828e9ef708d411b89fc90eb21d44254f658d5e1ab43bc48578f1248f41f247d7830e062499b466b82024dc227ac78f048e0f9441e88d90dba1be4420889d0a9a06547b286dd0f1e091c29a83cd092219ec335931f07ca20f441c87d3110622943eb94fb29ce1a9c27a815900ce215a7b2c78f048e5304a67867b28853b863c78245035239f43e9812b28813b5e31a94d09da7103ca5f4e7f85d64e2a722c5f7280d19fe32384950cfd38be13d945f05d20afa6ecc243273204d25d3c32b27352e463c58245092e1532261cf4f06ba3d9204dc4c30a2d026604d800101312e2e5c58b9114560c7c5d34c778c8e31da2e6c5cd0ef1373e8a291490e52452a5c5cb8b06560c8450e4b8b97160c8c5104dbbaa1200cc99b80770629368614a90cc862f097418b4d4d848623326a1c24307c934a6a55872a99cb090c3ee4c01a28e30048264ccb8f065664a1e47e5907a20e4413882d0fca0dca663c7670eb61a4a662c5eb0be21c2a644c7670eb61a5a1c4c39d0711321e1ce838a98f317b42f9870a8013002408e4c778f1a4f141f04c7380ce19c42c382a71c5d31c65858b1906422c32630d3911f31317e1848bd695cb331c669851f16f52b8e5728ae296f3185c5bc4b2f8b322cba559c6211565314e3c38ce4956b08f455a4c2d8f0a30b261cc64f27c930ae2c98d2a98231c44af44c058ba23b82601c6151b7501be1fa806e88270fc42094c01853242b25f9c32706422e325f5d25b080112ce259840680d701ac6524be5888e1a525f1c61508b92f468718bd097b30c645fc4bd780ee2c9a286c0cf0a1a074254bca9717652f4682a9177053242ca5e6c4a7029122fe3e088bf0c552eae083814496a7064c0ca8c2a95cb2b9418c8327180d1fb630487ed10312bf65a98afc95c72b8c5d24aa9955e2aa41908aa496f3172c6e74b759e0a451c14f90ac96d753845b4cf15054a417254bcbb109222eaa466d39b119a2a5a5b2d33d2ad12d56038930696a740fcadb8ed2968f16548504b3d807a5612598c59723192c865988ed916423caa598cb31206a0a7c83a4b31854a0a5c8664b2f8b22162c84f4b298b1a164c2cc91e6964f172c1464b2185323baa58fd2c50b2e16648ad4b098cde3c5257ecb091e262bf476a4b0996124d8c8184b09854a0a5c85c4afd854a0a64774445590ba115257bc23b27e92ade18e8ab695cb31fc18e8bea95c72f0c1908b8e95b74714865829f1e4d2b6632c92990a8d2b5630090f495a7019c0328f7a9597019c03290b0958701147644ac18b2e3bda55dc6030166508c06f4ab38b224b3a54ec06700ca436a53dca7b15392a8e11d93f6953f1e240da8da0953b5a9cb3f47dd8f121f741f24a99848e08fc49e4a978f1a19fa548c78b27512a0e123878f272913ae36e84ea95030b6407382f894f75a9c11f8239153929e63c69064949b041ca154a4983923312520c5bf199528deb38953c9463168c0ad4a139e5e048c7d746078c0e236a506c7871545280617282c093eb1b24479c7871bb2106a41ac61508f21172415c7750ee6185c1718add019208c23acc3cf0dbe0ce43ac882b106a229e53987e584160e9a0f3d5490656321a0c0c52b0e8d038607083c103ce1f9407083c113ea31a44fa81e70302229c31d862101c20f0432a8bf311e631bc11e958b112e230444c88d90f0e54ba4fac1e72baa079c0c08655063e563472241e783ce27f407083c103ce29640f38181114e18ec5378789047e188453888db0d9239cc41d89498e9e56e2453c0e1078e229a472c6c90fba50f2453c0e10782079c47280e1114e0f044a495d518d1252645380e10782060432a8bf301c2229c4798e45047a562c44c88d9078231bc4a2c6c908363192479d49901c1229e07083c10302079c9df8a591cc229aa070c0e10786079c45388e58fca27f2453c18101c218ec2fb8695091e19544538d4311ca2d2418f8a4116552396472957318d1239618f8e8517ed229e0c080e10c7617dc34a848f03ce29647428a6a8fcb2ae418f8ad68fbb353437b46079a9a49ba23ac34f00524e3a107cfa702463c9a070c1810caa079c10780e108ea2c044ff8a9d15ea2af45ff82370a760f4c1dc8b03153a1d9c3af86410eda2b3c0da87030c0e2b1c1c883ed28ce085c10c88e507164c3c93485190a26))) (q (ReplayFast.packedGroup 6 0xcecaa34e2b89464c1a711c2df1c2f1c5c1db4e0f85b623d26fbc339291a5394a3e4de9a45a4eda258c06707ea1e6c3cc84b12a45201e40388130661374eaa5923703b1003601b800c9b9347fc9b9845e9b7b0a3c919807b245936963cd954a9b37119caa54d9184f60c526c4c1931c6a53a26c2c2a52871001e2c9829505fa19dc0034d3f85fa2bea69bc2fd03b1346e2b5863e874b0b1c1d24d09839212fc28848f78b7e025447b94b48fcf0f440c987e699eb2bb4677d5bf15cd33a60cc8cf5053635f2446c6e90e4d14162a5888d0a0933869d081b529752fce3a783a697c351445e048eba61e58644754bd986ba417a5eac85505f12e1e3ca8e2896ab01945a3c58b068124c619283e6902b0a5c78247ff864619243c58b91092e4de2393c39d07191c8e4d0899d00651bce498892f006519e60d5823f288519ce3b68bd7071915f630884628aef48e411840dda8b20372268c4d117462f9c18e8c6a89a32fcc5ec8bb288d70b44b3c445584c6401481f44538b3216348da44458b22162c2ca91fc8867162c5a344158b360f2c31f400389a2000a1e5c5710ad217e218bc46908a90bfe2bb856f0bf10b462be856f0c7d0b3e12f831684eb4cac349426fa58e09da034c2cf1a6e0bc46f48199082a0f2c684829b00ca0b3c6778e0f00d239541378dc90c060bfc6c48593007609943f8885f24420b4419c8274882b0b3c6778e0f1bd209bc17f80691caa0f5c3ba876307b20f6c72886930ce22f8419c8bd487970f2c6f4826f05fe0f5c1ed8e2305762e2413782cf19de383c6f482ff07b20f6c19c8b8687970b3c69b8de903320a541788d88859f09bc0348de90332035417c82cf05360a7468488551ca10b3e1378dc900d239546f482ff15f620243da80d503320b3c6848d8500ca3642167c26f1b9201a472a8de905fe2bec40387fd03324fec71f8813086639443388673066109be1e58de905d634dc16781231a12105413783db07ae399472180691caa18040cc8c2b06861fc433892211ca24fec22242cf859e10566f48199052a0f2a137cde903320f641ea8415063209bc60b441587b60f5c7328e4300d239541758d370c0237a4167832306860f2e1728d888687164c7158c2a859f0bac69b83db07ae399472180691caa0b946c48c2b00821ffc3fb40699bd206641768dc905fe01a4684806505360bdc1798d371b0a4f546c440699bd201a4176819905ee0bcc69b8d890686010423540699bd20bb417f8dc9033233841e58e51053a0bdc1798d371b120d0c0208453082a1fc43fb87f500e201b4034885f0f7e205471f82cf0ce60cb419880db0cf208e40da8da48ce704a42168e4688d710540388445886638fa20acdc903320bfc14a902285ff066417e8dc8848708fc12189fe8013180c31640018002366c1788009082a04746fb867b0ee61d842478699045e087c69f814b05fd10566fb8009088a34fc09484151c9e010c23588510f8250da235c4151c9e111469f8043080511160008d9b088a00246fb84151c9e16442358677109649640008d9b05ce49846e9446b882a393c2c880011b36234c42a8d1a882b00242478773045e1d8410f841508d6562469f8e991bee052c34b81290cee29b220ace790ce63a642138e670012123c3b987610a7e37dc34b84148ce700046cd82f5084e399c0048469091e08bc10f853f1a7e052c21f87231a35111617a8e9880133a243398e89086a393c220811d0b1600046cd8727008e101c4238e8f07de1bcc0048e792b8611ac6e98d3f017b095c059879880131bcc74484351c9e110408e858b0002366c3938047080e21243cf884724423a3c03083ef19d214cc222800904aa0a7ca7c82770f320d042f181a1034603dc05a80bd06461fa2222c4350002366c220872708e23a6c1ae8e172b6a1392093c25516a900360918c728003111408e858d27ea00040068e890cf637da006c44527ea047400681271c9e14fc21c84a91a36045c379927a888b049c21d8e4e801b049c727800d0b1a10ec08e400d8cca049c72784450002047421b8e89001a346c01d86f304ca1fdc3da8095025637da006c1271c9e1994222942b000300340938e4f08d639e403085e3115a22d43cd87f904ca03f40008d1b0852399c4578469086a3a22222d3f5024e393c21f94031a35049e0938d1b0b32500ca8641278b32012409393f52a15049e22284331cce16640248e89257a045c6fb931b1cf211a4203950d10920a4c14a88731c6636f424e80770b8e1994a8d92a3024d4c6e235800ca57b14fc006853d26364af473c531b9d1210cc733800d009616640248469080e543442382930f363a8c98d8dbc801b34fc020800d27ea4fdc68d84451d1250bc7278599080e21443e09423286f037c35480b51ba6570c73c542fa7ee346c006843f27e9508e0948df6801b34fc9fb8d1b2846393c00684db06be3a6aa15c43f0239003621f800ca84734fc020859904ca1fdc2d58d14a83f516c4695403854237da9fbcd3f008237dc150812327ee39e405a80df0de6574a9fbc53d0a7e570c6e98ef70b26561c74c46f38a7e019403386f288ab11544314e8f82b2055c74753f5823a0a8c6fb4e8f9c2e56d4747483b8f06236c41e95c710754f960ac93e38d3e12ea9edc05501e14f560599023a7aa15442a7902305a54f5613293d50fe2) (q (ReplayFast.packedGroup 6 0x24f44f2823d0f0a1d6419c91030742362280bc25d04be4a327f2c97904ba097c9468979059e1bec7f290171f3e247424989d2a02f0974149825b05fe2f427f2c9790df60a4c12d825d04be00744f1891b06523e7c9a592aa9f3f25e41678fe51f3e246a7f2c979059e125c24a89d099d733ac9c48f9f89222452167c1130cc20b3a73ecfff20ba0d6489b4e138c4259e2622c63b17e741dcb3c4b8b81aa59e24f3c2ff1251277e5f98372927f073c49f49dd8f1237624e7c23b042527261a383b6936f1984b2d49979956324c2488cae8c0b019c2df829b0c09262e2aa8c44930b1a143468f6492fb16642c5905a92f745ec4b9cff912cf0d7c82a4961939a26f44a9899d0a424e224adc5bf024d252e3018943807a54a249fc26104be1c641db493b847208dc48748e191c22e2a43ad08123fa21d249ac59b0c7d24962ca84069227019c5a347a585ce0b123cec0f909264d94b0a457f902a42b22bdd3ef0b7915d63c0935a8adb00f44a545458f3a025a00fc01f13910ff61208e7c87f7162c68f85b526c1007e00f89b687f3091c47943f78f2638a2013c24901da2eaa00fc027032a1b7400f83f928d21e24b3e823f0f120fdc1fe83e30a8220f4420817711b2227437a86c109ca1464297933312c10fe61e1801f803e273a018c3c10315007e3d2801f128624fc2ba926f11ba227446a877d07a60fe41fd85352c062494a21893b0e02146c45285450c82193c2478934803f15fc2b686d50af6244ca348f9f12ce09041e0877d00620fdc00f83fd0316256c272926f0a3256024b3c57b12c22774489c57b1226277c4b34913a87a20f446c87830d9253344db457b8afe15b436a891328d21e0c2bd49138afe15b436a801f0062074c0c595fb0f4a0bec489933513ce007c01881d3031605fc2b6826b046a1df436490011c263f944b9491387ee0ff427285192bf605fc11a8913072225ecb15898492f7262ca4f83b9132d244e80b86c913cd1e962bf856d0daa25ec4a1897d12261e0c3d249dfa886277c4f3851b1ca525ee3be86c912f626dc36e94cd1ce6237c4218845127d25ee489897a8f4b50f4420889d0af6259ca2189e713be146c999457b80620fdc00f83fd03a64f4c0c5961e8aeb15fc2b6857b0aea1b743d25471820e3642a21c52d2885256e36e895aa8a356ec4184935890a24d29ead04d188644ea834c64109093866278853098030be41dc82e296ef1e341908680805b4d8c29840278062009c016801f0de5079611c81b703c921762348d1510ba554a4f7c04127a927761e0946893431e0483442d585aa211a4c8c59904c925562c8862924b6234a4a5d551012d13ce279953884f316fc13c49299b423002489d451122626444d0801f0062062c4948967128605fc4f7857f0ada1b541fb83fd13ba139428c8b7713cd24a61dc8955124a252c49487030d924a5449f49558afe15b436a94c5003e00c40c583f707fa139428c80d512aa38640ca89b6a8df1b2498854698062009c016801f0e45514648993ad820e480eb4f844326190a3e1bf828e9f3f0f044b34f5f8eda0c424c8c3c31341244e48989a1078226444d049c58f0a177490149c19f3e3f124d9d133230e0d6c82c4991938a1884a2889b312aa0f0c4e783b91322270438184931ebd2716a2889b312aa4eb44e2849507720f0c4c889cf292a27029d6c79524ee270424783b913220f0ca4a89ce90d73f147a38123230d14de9d6886b0a6d519e93b84412681518e122813528b71f1c44d8b90a8a319841fc83fb02261232a26c6550909510e0e29480a88350d49f7941aa8735704934816f0d3550dea1b8bb0a35329ac1928c6890eb46a45d9449d90ea12728dad1b517ce0c6c52c4b8d971a288aa1bcb0f267e2eda9b5c4a50d293df611d851d26593d7e290823b26d50ec630d83b105c5297e7af829514bd3d7e7be82a31ebd401628584e488ab401422a496b92ea25ac190896e971f28a41918b8ea85f18343078778a857064ca674b8d97460c7c5c6542392de242418f896aa8075944aef4aa5954a0c8c4f948858ace22128d4c66521020cac51151a1a3524682597d47f2cb62cba8fec327064a29b2840ca5923fa2e8a690c5691a412eee5dd849317852cbe317831096532ca459790810b0e41fa8edd4030cf6476aa01d1d90cee479a9fbc497292931664538c588e5b04a439653f5a8fe18ba9bcc3db0216033c1184b9397260c8c516531b8ece0c428ddd1bb14d94c3e15a9518a57b2ecc5c68323144549ee20292398086516a86fc4210ae21192847ca490a6140e602181290d5140de81c9037053a41fa81cc2a3052a4352707ce0f05460a5486f4e0fa11e0a7481c4bed8af2383a52fc29d1ee123864708a5f17d947f61948c6aa36b0c9418c8a3494bf0c6c18c8a5e97db28ec1928beca07f04240818460a047010c74dc58b0b6e36e26d0cda1206a0a7483a4e998f221a626d0c2a31b413a3e14e90ca9d13195c07040038b1604a40014e7985f63012733c75d0eda1a6272ac129008656742014e51808602cc06f87b90f82217c42882d30aa2101a727cc0526e64ce20d6c195035a53ea723c42d0d29390e32a8b329c7f041c18a4e35a91e2e422a5c23b0a3a152a436c791268113b636e8195092a191c07c847310da13b2719d13906b24002305c60b1781115622a90828677) (ReplayFast.packedGroup 6 0x1b406a96790c42203433f929b11961b5c676818d06da0e3c4c14505a0023fbc1ad8fcc86d7062c719433d824e0b26167832301ee19246a6893327a1060e0c981950bcd05f60be83bf139905f6093877f127e0e7c16786490cca0f4c1dc8979127605f448a8919121e14ec08081b70e02147ca0283e50a6e18944208839106e21bc95b88a526da30e4a0d85bb030505f649f836b073e00bc012802b003a05f439141838d46261a0bec2cf01ee1dfc32482511a9a4f446a1862301ae036442088390fc61f2443792b727be223c970830500ca4c0c40487a707e2156c480412785920cf40be89bd048a060c282812707860ee44cc85212bb62652093c2450a6a0b3c07b83d311fe268c4c6864f127e0efc4d389af036e147465f878112da049c6a34505859e0c7c9c485210a3a263c49f83bf13c1060e167894f1f3e24fc1dc896912a2257418f9388824f24e49b488950a0a3df430088a50d9a049a0bec33d0592241c48d83f91219049e3638e13089e060c0be85bb024d0fe649f89190a3a0ee4724890e867b0b243d087c5120e246c19e83f88f8b0b244de87c507ba0f0c3f488608f8b0e7c16483c9059231144e147a185920b3c1e982510f420c7c43087c513a2240c4d4864f0786279449e89e902aa2762430c2cf07a609444ab88fb12a2193c1e1896912ca248c0aa89588f8b1f141e187e9a92a27323e2c2cf0f420c7c16489c3188a52544d747a18592270c015801d120e246c19e87a1277e24823d0c39f0e3a0f2219ec3c3292a2482164c3c105920cf448d83f99506243a19ec33d07f22a0c1e389e887f30f1c4d7433d859e26f429a878107f2268c4b6864f06790fe63c081d3059e0f9c9c48d2d108220e428d87c910de4adc44789b1006e0b3ca7f941b017e4934a9c42c9859e0f04164831f13390cf616783d3134a26b436e93212a750b2648d890f078e248448b891f0d920fe2036c1b5046e14ec16780f707a6094409987e90f861f1495b882d10d24abca0d866b29e253fc9c281e1059201b419e851f03061e844309538a7334e64a118319121d4efe31d80f12cf14e6616782fb0636508a040c3c708d501f6040807ca7074c141015367822200ca282c1b7047614129b2c497048a4d9a9b0c49527054cf615b92d0900f201c57d4e699cd2106242cc1590975204640888de8bd34a9c9b145e790b209e22e6c5e90a9e179a2e4c5c90b9948de91b93fa9daf13043598174803f007c76b5337803e520a5f6c01f17d94a0e00f9282a66b007c9cc532d803e4cf213ac01f04e9073600f81cca657007c9df4dbb803e36ea3ebc01f0fad4c1600f942898f3007c63c52b9803e4f9a662c01f1989481600f9204969b007c5a6526f803e50b2936c01f2d31494600f96868acb007c2b25249803e58e2496c01f1259486e00f95029b3f007c6cf51fd803e53ca6b8c01f1ae1440e00f9304a1c3007c9ec4fe5803e4caa7b9c01f24a123d600f88f48e17007c3854e73803e486a6d5c01f1b5500ce00f80328b07007c2c149df907a20e4413882d13bd130e2618f7281bb3f9412d825d15fa0a4c017802504be007473990e120b6410c7e6905f0b1202ac0c5811703a607f47b180b301ba137482740dd8086037420350e19fca09848708299226a0d6c8c550e19fca097413090ab21830d6c85e4e7382ee3f94130825b1ce6219c14c903397b2412a7f2c25b04ba24a47f28293202f0f0c1ce4fe58b0215bc36a4f9f877e0f1c4a74e7384c2096c12e8e1320820d648614e1384c2096c12e835f206536a632783de9b231a6c1e44b778ece1a62397c23b0e5d268611d89a092df19245bb485d8b2221724b5c96f12d5205614a881483031c3c0c04ba7848e2e9a674c7892cf926e62c089b89393071c4e4499180922642427c84f19d135be32b8d909a8b165468a44338b3210ca56cc79524ed090e123824283930aac924409b8392026a54cc01f05f60b3c99b4a3384764cb2397c7810e5d275628f95d6834f08ec0d349d395b24c1a0f5c23f03d526e63748a3293131e0c739467d8c8e19f24c3c2571b5126061e88d6e842708d4109497fa6e64f0a4bcc2cf12f20c7c19189aa92f349b416749778212200a097c091025d25be1678319063a26aa4afc3e725720c124aec36b12ba146c4af496d8dfa1c04381963085970e9c16583a8929b2a644d4824112550dae28f89b885970b2c1b5493381aa384a167c97904ba097c6eb82ce924f1e2c3ce47598ebe086c1f643a184b6097422195e2859f0e844bc82cf202e12a21d0c9790742249c37d8f9f0eb2124c80b891c924f0e844bc89270df654243b694b112162414964891e924f274c1d08fe512f2098412e825f2a120c3c3b38223076e249c4b6896f07820f0c4a6949512ed249e4bc83a1126654243b694b104be0974320928d12fe261c3c589271312487444a8d4510d2156c4ea89812103487444c88d9083606541ae83fc93ab3f94130825d04be440c86080bf0c1243824bfc9790742274ca84876d296225fc1cb825d04b60af4043892b299626b24bfc58104c200bc12d856f003a0f041e1818b0daa224a499d5090eda52c4167897f12664b244ea49d39cc20e823acc2cf04ba097c94689d2874325e416789d1202e278c323853b04c2097412f86fb2a120c3c48d8f9f0eda1d9c079822329620edc4c1899307a2)))) (q (q (ReplayFast.packedGroup 6 0x1f1628d8b148de70494a0f45bba9ee296a0ebc53d028e56440eb8d6a87531a7c35083a91b2d158e30086031b26570c6bc43a9ab6a360a17fc23f05fd03fe64a849314e101ae1d4853d0f8a1bcc1e185c100d60ea412380ff0de6158c3b987610a7a1b747458e610baa123c2dd863b0d211f161d4822f0a7a14fc1e083c70f86569c3e282470dba181c7308c95091e124c9868a7087530ea463483c107861bca1d4c80d189632641e68cab0dba1e241d4883907c614ce11f8aec875314f465081bd0e1214fc647822f0a6620b445283a90c8e193c1638ca926ea2fda406c3bf077a1bca3f4c6dd131117062e08b488f9729c428d8a688f8b537c65947c398ce146c63747a1976e146c5d7479d832a0ff2391d5ab15d51c1612088f28de714f4371c6e10a3f32b4650851f16b91b863168b630a362d6a366ce1f06ba3a9a316c51d0a42329a0ebce9506be365a0a3c1471ae6353c1ad8d5a828f075c0a345bb89222d7c28e8ca28ac714f429f8c8d191e14745ab453780ca019c0464507a4e222d227dc5890b1a369a25cce4d2b6a384207fc0ff16b112c608484a3276a122a1c4c355071d0db62839004867b1e44a1f42c998360d7c65e417d87aa1e5435a41278b424cf2040c16710f101b60ac84b8806316740ad402b8712049c036802b0caa0b24012801d09421a5c055833d0a6e0db40188909024a0bdc27d403182fa0984017825b003a0a5c040905f20960e741ae80311f990cf6012801d024e02ac036802b09420b24130802f04b609742b183c1067a062c449812b12122414483829b054205fc7e54389824e00ac164826104ba1d743ca8563071212c22b1c2cf05f64e6219ec2c904c200bc12d801d00624bfa040c2cf04c2096c12e833d01020bf481a90d106b642fa093c5bb00da00ac0938563072d049e093802a8b7701b4015865504c2096c12e85bb094217dc2ad869505821dec3ae87910c42021c59f894d031a08a4245840f0c5a26b483289408c5b18b44d281ad125518b6832883b128d16ee015806d0ac71e542adc65509424f822a0c35f200511ae3dc952a87f333741b5c369072d0bfe0ca85408103098412d825f220241141ad910e8057009412d825d003a00ac040890905fe02ac57e4081810200ac48e891f0f0a096c12e83f906d6243c23582c1010e245cae8890488d700ac48e83f90102247c1b5890f2b3620f446c87850baa578448b436b8722242c1b583c312410dae1648261005e096c00e88a70d92243482f83bb06d50fe6040802b123e25e41c8890b07860ee449088a71219020601580812c36111cabf408184b609744f389088057271c2b182930ab60b240368261005e096c12e801d0b7600ac1b683f920be412c1ae8fcd031607f4040402b8b7611ac043802b135658844ed402b8f0a00bc012802b003a1c8cae889b48b7700bc012802b003a1bca2b1c46b0ab60b241ce833c8ab70b3c4bc832313d60f0c1e089ed12c6580c4f1446b8ab60f0c235455b805600742a5c3c101e114de130825b0a0744c48bd835b20a913ee130825b09c33d8c7c5835b1f3912c61ca833c82fb098412d825d02f90fe623383f91c66310c26e915a87f3023c1ad835f0b2e42ac7f7818b03fa3e2c092913104ca310c3f8912b0f363a8c211912c86db098412d8250867b098412d833ba2964134165c35b22510b262c0856f0daa1d041e38bf28267091409941358a5a118a036c06d026a2442128ced5293a3c0a0bed0ab218240c209ac9b1092626f2093c5f72afd01b6167812700da0db41918e351506049c164836d07f201b412282cf064619249c3855b02fa2a441678135089a113c1f980f70646094416592db26ca158c2708895006e019c2c385b5111618b493288b90e0a06e4258850285970b3c09a82450646147427c84fb059650d43e3889b29210b2e1f98245059e03dc191878b0a6a19241e987ff29221e742c38895281a00dc03392b7105a229419d82cb060904d6227824501ee0c8c3c5864925c2510440792b7113a1f24461854b026a529c34080370b0e34120bec36d024e0b241fc938700da0b3c191878b0c9205f440788cb25c2529c340858706790fe64eb83c313450db6164892106da0f0c487436d8592248448a806d059e049c324832119d60f9c12388cd108220e441f886f256e231ca7f941b12de161c1e389070a3a0cf6a9c885310f50b26093806d059e0b2419e832115050cf648783c1120e0fe4a4a890c8593049c03682cf0c920c8c122833d15220b2431082cf0a422e2c2b142c9859e0c8c32480f70f160b241b693a7059e0c8c07b8649048a0db4407830525c2188c312878b0a6a096c12e85d50b7621c43e581350266021c14f80650a6e0b0447e45bb859e0c8c07b864906da203c18292e10c4618943c5853507a609449c3855b07e602fc03885bb053e14dca1a85630f86146c39088a5282e1b8c37085e68b770b3c1918245124d14de41982cf07a6094401b829f067654ac38187b9115206e4165436d8c46091444e87c910de53b409a8133006e4e1c05a95cc8593255c1e089a282fb22745c8406d824e00ac0368911005e009400e82c90e4501b603681270782199483b846a80db01b41e3895280db246c03683c3024e0b244d4406d824e05f44d889e90a7608dc16783230c920f4c130825d0efe264c0da87031206) (q (ReplayFast.packedGroup 6 0x239e13187a905420a8c7a548e3875649a203fc07f00f60722463c1730d7a3a92036c69f00d91bce01e86f29117162490f4879a9de066c2624871809a1c32089c11319b120fe06681c8906f177437b480b8e064a52403c2391d991ea682f918b054a3c5a22fc46108be18642894779861256ba0bec1c9260a1c32000c00102f901f6000807c8ee70004a2445c9800217223b7c00113091d8600091f88e1b000472f46cd80024de235ac0012805192e000942e8aef00042bb456380023af229fc001101514f600096508a6f000435a44fb80023d9225cc00120c511c600088e6889f000457c4413800250721d4c001297905c6000817087270004a25438980024c62129c001248908c6000870c845f00047b9422b80024c5210fc00124a50776000928e83af00043bc41c9800208c20bdc0010d6a38520a3c00103da397a002c011000a037a08ec66f24c102de03b82b3276502be6498a6f092632aa049c497177102362df87ee80d71fcc3cf8d1080c315ac2fc400f8d3e11da000c00f05e600040498431081e0182000c06b000202341008807001e1dcc117822b043e1dbc05b856b015e0ad402782e507820ef4916839303920e3c1aa8023274602aa057c00f016e1684049806b000202341008773045e1d8410f853f0d2602ba05bc08d100e003c3b9822b0ec21dbc05b82b707820ef413583950036110434b93270bf215cc1c440b78ec2201c00787730d2612b4049806b00020234100822f043e14fc057c1451971024e03584d5000102363d48093100e003c238864b0ee608bc3b082e5245a023415a88550862072408e86931cda37b46da8671053a4f1a046c09300d6000426a8061828e04740468061100e003c238888b10f202bc7538d231c02395c2c4817a815f201c007847110f2023417282f10c961b340578d0b1bd612e469c8dcb07ea056447e40af8b0e023400782f1016e37b46988cff085614dc14f80af068102de1f7858700c2003c17282f111161b340bd8d25016e33c467d869f201505ee14e8836828f003c17282f1100e11c4217843b1a1e39b46f68d3b1b9a390443c81dc8127024c08e800f100e0adc03580010a7a051a049c09302f61754207806b00021354224417b801e201c03580010a7a0ad40a3d0170a6102e61b48398816f14f468195911a2d024e00784430baa1dcc1178761043e14fc17882f3028a02da038c79b04aa3a8c2278412801f01ac00084d91116075c05c8d4f02b2369c1d4800f07ea051c29e853f0126111c21e844302f604746c58d951aea018427d80471a3e095403888470f321fbc3cd80ad0bf6105c2328d92812702e46a7888b1b4e003c035800119ee019c01c8d7f04a6024c3db8851124a13546c54093812e024c153812b023a11046ca4253817235fc6a78cf70072003c033888b03ae05646d383a9081e0fd40a388070d9a01ac000853f034613546c58595080e211c428884910ee1edc3cf885900da094c6ba83770ac60e6408e844905260d046668d1084a748843cd806704aa16fc14d8ea30f320254a5a80f9037706ec4c040b9911602e4403835f04a610ec4818597088e003c4828067028e110448085631aa221c46ac4563856220fa05cc06b0002135448180b9088e2414621888b118d02e6445811d01720a8c70340b99886240a007c88b0a7e02e44839339085e10c4007811d04a6241414b806109f60d7c022842512062f046c08e068173222c0eb83f51b4e0ea46c780b91a9e10bc2188159023a33dc27d829f0a6e00e42b18847178210946c5456380c2095491087ef0f32238c2b182cd1b460bb46bc4907911635941af8e70920b222c692835f19e5240e4458e5b06be358a480cd6911163a341af8d9482f705ec40348c78542381a447c2b12aed20de6c08bc0900f01ac000888b1c7a20dc172880710aa341c3668e0d118e357c01c853d2b2238c40ac85a105e234d41fa8773045e371c1798e391bce48b447e8db1055a171c447826a91fb02cc12b806511f9201e08e88071b0e0bc469a82e51b8e24041798e389203222c71e80610a7a1b3470695911c621a7c1fa806b000211dc423840509aa3892403c88b1c7a01ac4038000906f361c403c35f09b2357a366c9030d9a0d744458e3c8d9b240c0bb833700d600044808903120a0474030835d02ae09643b9822f0d9a0ad498782e500b64e4c178922d1bb6396c2b38d4b1c0e072405983ef008e4b546e18e7105fa0a74038826e8d9b240c035800109ae241408e835d066e349441b82930552370c70382f11a96048c17282f31bb61b3417e8671100d20de482811d00c20d7419b805b05e6396c3668bc110921e7c41b490586ba0cdc4828855056e0b94178805b05e6222c6a5817710f21b346ed8e071cb634940eec59101660772482c177066e01ac480800092070cdc0358001118e357c325890189ae051a47fc2a11885192e1298773045e087c42a82b705ca33cc178864b245a354c6938d59028a0bf414d8123143923f6a2a8d3e91f7005ca3d47a980d61ea400048c780d61364000464b8b421dcc117864b1aa1223e00b828c8c970ab42e3826b002e192c146488b80d6135c000487b809a11ba2b0c85310ee158243cc879008e00f467948799ac600e4685487185363a4a430c04d031511c60938470907f0ddc1cc48379ac2381a406c36906a5) (ReplayFast.packedGroup 6 0xcf4328826b0afe25c453d85831e7a14647088b989c9b129ca184e25979a111c6f3cde7172f2e5c73f8e249c2b46cc839914511fe3ca25cbce2505e22e5c0768e1497332e645d292dd17892e5e5cb92331bd6393272bc16f03913936223857e9c4b38945e64e4198da1b246374a1d943a2eda71ecaed159a2bcc93f8a949c730b6c9c54e3582c22442719d60710561a5a718cbb11cc22e8a712c447172d387e0e38bf0972f2e5c17b929c972f2f345cb958f25392e5e6f58b9726ee544c4948b97077a38566f58b871ac92e5e94e82f7179a4a746f58b870792563c6f584a72772544c4948bb7172e2e744538bb496e72dcc6554b75a1162dd2709d1c51d1e4502708ce5317452dfe5bf8b489b9717ac9024609a316417c85e860922b52dfe587831916492d0e6e58b1528252ce65bf8b39114e2d0a706c783271d381e99686be9c033b5ca5b4df5aa820b026f5c3991bd637b617b9644934f07340198531134d187e7f2861e9bd72f3405483989bcf18ec94e4ddb96c232cca4a8c4e9b9b03341714d179a2e3c4485b829720b1372eaae85309b8f0a8484d4dc387620be264acae7192a57ec5ab4c798a3257943704a4198f2075a0a1c2fd148104ee0a1813b039118de1ec87910c6e1a5a491c17712452db611f883a93232db41a748158bc650644c8457f8afe413476c829b206915fe2bf881505423baa6dcc3af06a136d603f828c9b670a647ee4db1898e13644814d179a2e3bc414a8ede9b5f09049eb4da7875e14fa6d1cc050891365e38781d697d706549f44a7594ea49821f0c78907c118a62c88beb0c5108ae0cc822a9b2b13244964d93819e00ca348c75b0ece1a426c7c7830e565004a1e4d8b8b1212721a3c289068e00ca110c22101a639ca6c3c7a11761360e38c955e9b030f647398033039205bc1c74d7f935a07226bcc1cd25cd25961af918a8bbf42dc8ba90f922d602fc8b044af8b1612bc2ef4389871225926bac34b23f935ce5558bb5176253dc5d64d6b808e3d3a65cccb918dd35a632b8bd69acb50dc5d14d63a2f63fe41ae91309abf2ed45558b9729962ec26add04f22b60d6c8954d5987ae07224afc8e91e0d253e14f87fb8b6e1fec66e4609809216dc30440139a2a16d400946098532255a24ec29f129d105e24e92d886af09349a941018202193c4af40bf8c1202fc2348357082d354e03282972ccd35461ec8583135e104cb05495b87e2256a6a7c01908c135362e186ec8c6f18c431b870b17710c5e3048316958f229c5634d4b95e62b344538ac49a8f162c2c391589a8747f46d94d3b95ae31b4a7d8c649a73011c7e64d3581522f32698c38b1a5a1d743b692149663164c5984d2d935e0e2a000c3d5000213ec2724d27a95e490a692c6c914f9348e4d7838e93b713ec4ed461f8c3e160a68fc4a72c25345e150829b2079343e25e85309a17113c9514d07813e4f3a682cbf31391340e5558bb7176a1e84b1b4cff8f0a1be267dc7870efa334a38bc5950b322acc8514713876e1c4c38b4cf78b3a13ec36a4cf39112115474f92fe93d30c2415e41dd87ae075c0ee89e899e31c4c1db4ced8e324c4a675c547152d333627d94b6935b00844d64cbd8866115265ccad72c6e31b260dcc1b06a5329e10e822d02893166568829096ef1d6c5bb4c3389f64baa582c70d031623ec6494ad187220b12564cb07160a2b444538ac895cb1b845724c098dc22fda5efccd118b230ca5e9cc0b17be30244538bd2992700a408a4c8d80fe0a22622c2490405306e1c2837b05852fce3b283af071d274611584b88e6f1cdc4e84bf1828204e40e44bb9935e075a4c2c02113092ebe555817f161d2e2e83c906106ba3f3a5adc67b025628aa58ac531098e4d8a57cd08f00650c1e183838e943b2c3c93f8b9c93db0dfc0eb49eb82ea00ca307c60f13d31c4c2c14985802e26124f3c49318c5279659f839693c729bc4fe8a591d2e290a4f0c24113f5276e29b84e492ff25fc22449d9a72e1d7c71449d7a79a0edc38bc7170b05274639f81d6939b305c9948c68936307ec12749af8dd61ba42c146198c32075a4d6c029033d26ae094812b1d6126a628892e2934f05c427249a58246130a4d1ca8d150a57ec50c43a9875207dc0f7896493331cd439e81d6932b0a9c4ab49938326579a4c7c7630eea1a4a458c03d0b1651da313c6271161263622081488b9f1bb4325428f8b9e0a3a4c4c26d0332104c1c2864b0b05261e298932d2ab926160118dba9307164424e88d28a9f00f4032854e92f310bca5f496fa6e612a22a7c09506821ebc2a78e5892db12745e049699b3618ba4b2c19f0391258e2da895692bb1ce427d4959855e4eda4abc58b1b71254e17e942492a3162cabd8d14829709340a5494f80ca16dc6d7494d84560a424a3c1670065248e4919032928301cca93493fa5fa1aa249ec70b0e8d24ee2bc83509273249c1c64933839a144a495d32d0a1d249e3ae876d0d2d248e1af8e3292430fc4488491fa28a077c7c6491d800a12ee2ae85fb097613c4232491ba9ea399248cc6010685245e1f883f522bd2456193831d17e1244635480bd0f710d4e2098352921f4cb428a490da4d24e94ac8490b87aa1e54227490983ae1d1c1eb83c8920f40441ac918e920b072c0e380329207066c0ba49018dae1d749ff8df48e2b116438a93710919))) (q (ReplayFast.packedGroup 6 0x2f0c3978ba0947b2e4c18e832914792e4e606831b151128965c98bc8812728945dd8a2526c2024a746d10306293a2e7c7803f1fe539fe0218f629cef2ecc5118497176139d618d832917f139c6a13964f1b7217746488493195139b67c690ef087a111c89d91470b16397e02184b29cb72d7c5ab849116b9043e0878d9e9cb331c418c8b2c964731c418e8b229cab2d7c6358ca9267e32c271ccb5f0bba2d82189d51500ee544c08383129c2b458c85c8e1522ed346e2bc8d1a9c2b43ec05f916c9b97006c98b4db994da36ce2ee8a6e9b13110c28f4d818c0218a26bacffd20b60d6489a4d7186ee104c4c24d6990ee36625bfc819245254e21c9cb7f03de0e4a6afc359225104762c3811c9a6b1e1c8404d2d8b26002268fc7891ced000e021800299f7542499b4bed8ad22fb2228c04308a132ee37d8d7091eb1bec47a46bb8d7636e265cc78519f5325611d92be8e2b196438a4c87892a4e1a04dc71101351bee37d802a98f3029c05080a9005600ca115c26d045509be12a826e98eb00f4a0f47558f0a1d525f2c60312a92f361e88d888373095c0dc4bbd8f0a4dea3f6c3f30fd92e3614f9308970f3fc4826835f2295273e52c89e718d1147e5f282f70a3d261631c80b7005648147f285d29217325424989fd141e57ec538451f97ca0bcc05b8abd088e273ca03865517ca596c6b486530c7200ac3ca932b07820f54218843d130a18ec17683e916fe147c5da8bb7161e580c5d8451f97a2147c81b8e0f1caa297a28fcbd116ee02dc015866512162d3c30484d70d62177c4958c790a3d2dfe43081650725242e82890311216414a5a7c35f1b663ff2595d01906be47724e7c39d130b10f45f282f3016e111c7338087130a1e54a0386551ad224a4835964f1abd26164c280b708622f944e78af5062f0bb418b4af5a36a2e324e7c0b70862111c5f2863b157a1884043956919b2195465b822304361a64055877b009a273a4c2c0b70cae2614055804d088e1a643bd940717ca18ec310808715ea4dd4111821b139f372c4e7851904050c5e8268f8d227644f48a090ef227e02cc18b4af585da2f9255ec01925a52a7e08a81c8943b180c31449719f1a450489d913d2292217489f4939a0a2414c8189055121702fc82146739fe6413c1ac912a8c3f02dc015861e8c6f456c827835f1fe512c650e8bb0894f2aac5d18bb5175a33a45874357976a1b245db422fa65a087a05bc22f05ee32e411782eb27164a742f584a712e2249c05b84b12c120e3c1ab8c868b8b31bc2908b4889fb0e2cafb8e72896308bc09f82f717c908be1178bcc894b34b412e8386845f347c05b8cb912e2129cb038e6707160e3c6b494070739040617c8deb05c502de0808cb9197625c432a867326d6129449388cf045e12c46028e390106171472d80b689630e3410c84b0845f0ddc1bc8726820325c433980b7121624e472c8b8701ce09840758e7301da035465c83d908de129c2f88c89124e09ac1c6826d09fa4ddc1a48fe5045e1a5c3bd810083d73c9c15090708203359421d81eb1c2a18dc64a94c702022d24afd8c6e8203211441e88410fa61f8c73a8b2516fe040231bca7b18d22bd45fb41eb8a32320453d81eb18ea2d3c56f41eb95ea2cac0f58abc89fb242c4b88cb91cb202dc073826101d639cc33984a7124e0e3493485f11272511464485eb01da2e1c06a83d905d60f249c587910c6e08bcb2d86b30a2e1d1c28c85d5177a2a7c7298c3f18da2d2427e8c66953f2fdc6ba8a9e969f57245a74bbd9746394c5e28b17155a33a45de493981ce09840758e7307b204fc69a89389217129c65c839d1cb2093405b8d8112e219cc644814d119e242c08286511cb717c49284d8192e20ddc1bd80e704c203ac09e813f026e341c6c04e598ce64a7205bc4a7016d38ce010828c9bd70eac17c4bd58c5e0be205bcbd5170e19cc65c89712c0e05244938695071a35a405b833d26ee4ee41e44bd58ce625c41bb933119720e743ca824d0772129c0a486951c662f52339c2f70ce5354634186890b8e354269ac261027a04dc03b8deb039119ce4b88d350ce618e41308633135e0f6434186890d16104cb0392050b8e0e325b3c40128b240e2339cbcd05da4e2c69a8b870c7225c41308633135e18ec65c83d9094e581c5bb838d0ce6075c9db877b0ae62d9a6f6cc9918d257445764b6da0e2310c8d84b678c4237b45b64af587c620e495b83190cd63fc457a8b6696db021c4e7cb6d1902531c4e78e4dacc631b24e7c84520ca21040ca889d193e32744e78b589bdb029404f826104920ef423693830a32372e6408b6c9aeb0c646344d3592e209841ec8d350d061a242098dca9a6b25c41bc83770c72098431989af19721c9c3ca84a7253e052c99580a51ae92e7e58b8bc7155a5a145cf4cb99bda34d254fcc6916ba312c54f8caa96db2bb46348cad16da32aa641cc5327a52e5e7308b969903394c65c4c7b94f62b7c6418b4f18f658cc6404e258d921df49cf4e11abee4ae26f5c16f21c1050e0a19106959f0ce40da89de92e325c42fb8ace828746bc0a190c4959f25c456796449bcf0b94b304b97a7f22b5a581cd4b15e12b3e4b88deb172e0bd4af54ac796022b3c5638b0297330b741db4b979a6a25c67128de7172e393491980eb01da175431d8deb170e129c2f595b1088e) (q (ReplayFast.packedGroup 6 0x17c6c4808704e200aca1384190bb239646ba45d98bba32a47078aee8833184461e85a30f261b443988565177109c621e845708ce10c413842998c06410a138cb1f284e18dc2828965080e0ddc2ee85d9108e0a645fc879b20a240c4138841892830e7402f890b0296040c4a08971a72615a4230494192160e740a5810300be24fe317956905f1242e6c4885d89262e6a3eac34b071d1d66b2d8b508cb352fc268454782fe06aa262cf8f22b22aec87844579d16011c0218f50862f3e3c8ac90f10c0624fa0d3c17f1ff5029681d8c4321a5017e0528457062e4b7c6c4844700be021c1e1867507820d1c18e8bfd15722fdc0d38b24868f037457740a5814a10f4ac78457062e0f0c6c4844700be10c42a38117152e33d417283c101ba19dc33d831d23b63f1c728912481bb32a465895fb16bd02966c4843108ae151c54b8457062e0374714875b0eba0fdc0a58103088e017c96f80a5013e581c65a843d1b4209749db83472a263a7c2b3857309fa05cc36a846d0a2e13941e0853081bb03746c4843119d6115a06ec457062e052c0818d89088e017c96f809f087a0f541e184c505f230041d883eb18be348406e44c5910a4edc6c680dc88af115c21e8d89088e017c04384c520064c747098674898b115c6e58d89062e111c02f8087098a013c9c9931d0ad619d432c8329063a27f45358a350f160ee48fa83551b76290a32ccca914da39d41dc934b189a0f0c16383c1196249fc5af44c588ae2af46c48317088e017c2188087098a1214a5f865917ae0f0460090e307720f0c3108b19154a2e3c3c58d6d27f205fc0ca8b12898b115c6c48087098a19d233ed1dd1886426233acbb115562ecc3c593f9032a2eb2262c4571b12111c02f808717a24c941cc837717a2131433e83290cea188433889fd14d635b4a0790068cfb131419489fd14d629946dc867c898b32a45368aef073232bc1bb953b112622643608e0f2c31115e6c48317088e017c218845700de131222bcd89088e017c22b804f01562504262c4c509274aec53684931921115e6c48317088e017c218845705f20f041dc83c31056242c262ce7719520ca453544579b120c5c223805f1b9610c422b8485297e2f5c242848707721db41148399071e0d542b58f4a88af10f4043809308ae10f499284df01b9115e1cc84570d8229dc7388cf50dee23743ea81ab02fe0f041e1890b16b9115e04980dd06ee39c443340dd92e204a452f406f890e1d64242405f887a03748bb8f9522a245a48a0858b0086101c05a88510f823dcc21e91511f2a010c8bb858b080e211c4299169016a10c48ae85b51b962174027958f27264c7405591790ad642cc02f860108ae095403784f1098a45ca42ec43d22a23e5402191770b16101c423922108624574234c39920aa0da423490b317a209e2234d32506ee3fe41ac913081bb10f4218846901ba217421883170a8e36240438cf507862a5c4cb85dd19523244658946f1c1f1e1c12085dd0d8220de2088c9a8c130d7c82840dd886211a42a38d891f3e2a5c0bb958f08d20c5c0a592df014a10c42a3843d1b12021c06e91fd09be13640c38cf5132e36ac0d587d511ba0f0c4428e0f276e1b2441b86089c1f32e465686e11c1d3e7eac7831708d210c42a38d89152e052c0529607196a10c42a3899701ba47f47cf87411c013e7e2a389650bba324498886c92a0111a621e843108d2217455e8431062e36247388941090a52fc0558659009e300242ed1571f3245b48b1885d23113a9e1768e15927236de621863688d311a46e5831707270f54430824b072511a6ac784311b1211a4ac78485297e19645eb82ed1c2a24e414c8741187911a667a8e7122da458c7fe89651aea11a40bf8a31078e2d5a18bc447087a3a9c18b8f9f073a4df48d88fa7238236dc8e34ea7887a0c5cac7839d200610c46c48ea6a00746c48e290711f9f0a8c6214f9f9b120c5c2188ea7810e21d42688ea70a8e4ee44cb9677152e30b41938f7d8a462d7a707c1ab04824d3a4b8d0371c1e297c21980b52472345218bc317087a10c41ce8970862f10f418b496592ca416a2b1c5632012094a7b9c11701bd0c5e1ce958f08620c5a1a3c25d2a260d1c1c54f6585ae0f227abd053225e0d6c8b84f4f82d22182415c487090a52fc10d822910553d2e24283c32a792d3e6f58354853339dc14c8b4f217939fe7fc835f22f539666f595c093ab05fc4ea496592ca3ff2491c9fd15de125c576450592461412638c0491cb12ee61ec8bb895f340fc0a540d3839a14540698af896a3227c0eb4b2396a22c8c1938c7098bf0a3c62f81d6802745247c6913b2282451c89e85910cde004a5e4c0491cfd2abe5578bc89e5345247c6913b2282451c4b8804325b219bc425841724b20474233862f21dd3bc68a08e71228d3b368c68ebd9ffe0d7489b4eb1a97e18ba753caef15ae0c9c5554d6b808635aa72cc041008a3d5a5cdca6b191e12546544b519cb22d42557cb9b1786532c5574e9fa3fa052a74ac76d0ece1afc2b24e93a4d63a8a747c797251536ee6e58abd015636ec3b69256981f217482940618ae60182606c4bd12552ea65d48321172925ae37d896a977732a41938c689743394cb3b4b9398fe38346694a3d9b1221d2512ca3d144928fe5c9831d065228fa5c9ca8b0636303a58ccb191796) (ReplayFast.packedGroup 6 0x432414d8f24951f3cb4867829b229129de89d8f21053643124d3ca2317622ed4b278bad048a4f5a314cc43134e18a20e8c02303a1186e30d871a94bf08ac6da4a3d83ae113c33149d7891604449d9420fa5f6083c8a049a78c0641124bac44f0b05167e2cf932692d7171c6de4929812229aa0e8c02103a201fa485d60b2465223601e80471d8d21c611f939a8f2701fc9d947738c922a4233ac485090e1db4a5745d98aca12121f2d39b07ca30b4668405fa9ea017a2b7ca59092a318a2a5d58d1469147e32589348913122483e4509876e27246c94489a3ca0d6c8cb44638fa6201a1d6c379075a07221c3c7390e622ee2189c661166507d63cb864a83e7122499c41ed83f607cc0e441c18ee6451a09fc6110a11004e2238012827b071c4eb409fa65a144a03cc66f230901de0fc81f10391004e21e8013010e027c1cc8077016e04fc09b80791c520bc43af813d0862122c17582f70626368454b937d03e904f6009839905d60c4c09e40ab8ace4d1203cc077013e01e400980b705d6118c2684079802601dc09f809f0732297a03bc01300962af42a58a3d0886027c1cc913b0a3e451c2c58013009602ac03b90ad00f244f46f28abd01e207b47f88047080e211c3cd8ef108ce3a8a09ed13b05e224a4621904c813f0704009888d027e0f6409b813d01da21c4073809f016e012c17582f705e20e1c1e1856f005e066c4b884f70392269c36085d91a061e4a2ecc347204e401c1ac82a3234115be1e180b721c209742b782610b021b54449890b10ce19ec4ba43878026039c09b813d016e0f64025839d12d643847398971070e0e2c3b686eb1bd114fe1aa96110a7d0706446801307b204fc04f813d026e03b44388a770786039c05b804b010e0ee41788a8f21c239cc0b8897109ee07042728d750862274c30485d9152e19d2304c9970c112a3e2b782610b021b542824a77873a297e8a3913b22820bac17b90ef2292180c337862893ab310c7f9488d911a004c02580ab07824032446c013009602ac03b802b157a39cc6e5839d111a0e1c1aa83bd201924fe592831d16bd0c66554893f157e0c64570497182d6395a3b9c66f229107d65e88aae83db012c0f681f50ee5250612e837d02f924fe1938ab69217219c151829d2431187630e8aac8f272ab45e18bc7162e2efc3bf823513a918765478aa7292a2ac230ccf6505f118266ed8caa88d3185422e44638626375a1c9cffd0726462a20ccff50c12459a0e0c3d91ce613dc0e481c10a6105be62b86b302de05ac6ac83508027110c009439386ba44d2138cff122960d74894414b88a243ba02fc9370791013e55a89d4802710f4138804f0296040c1c9805f12e2004c027827125be017c0a581030c3909c602f804f00262af41388855086211a2138c619263a2af40098463009e017c6c48b2f04e20f0420c8baf204e2eca30cc431157a004c027846900bd12ce2da895088d31e4c30e401380be18440278af92b1e118c0098469088e400a234c44708c62af4ac7804f0026017c6c484690afa29dc87192bc88d310c455e94bf2ad1118e027801300be3e548a8804308c6045c96f814b0726040c30c90f72ad245e42c884b288c7004c8a08abd002645447ca804300be118c8bc8591080e211c3cd843122ba11a49c9931d0ad242cc751846708c111a6009843122ba111c8a8846322f216447ca8043080e211c910846888c7004c6c4804f088e10c48ae91512b1e41542cc805f0c222af4230846308ce09c4a5f8ff914ee42cc5e88ea310b61fe4103404f9216045c02784310026017c6c484d105f652fc317839d1f4e46c4728910a921728f40274793a97e2f5232ccc4322a1024e17290f6809f004c1ce9140802710f4223804f0862004c6c48941121624fc009404f809e004c0498431297e0e4c233913b1f1a451c89e80430b16101c423879b1d4642b498e9325276e544c5eb85670ae2122c10d822907da12943c9815b170d024e027805f1b12217431781171cd9004e6c4809308621964049801300be36240438aa5272615a452f4aa580be2f5402f86110126004c6c4808714bf2a5c81f8cf52cee265c98683270f123df2049c013022e013c52f80130126013c2188467297e4c1c5eb8b508127004c08b804f0126297eac78a5e8127004c08b804f00be44ec4be8bc9080e21443e0862f0125297e2188f2881272e6c7c64013809e3624218801308ce297ca5f8dcb22763e348a3913d0086162c20388470f363a8c856931d264a4edc5c7857325d22e1a009cd8910ea10c4027913b1f1a451c021858b080e212c92c80932b1e4e4c00991490b5219bc31586c92295024e0278dcb1b12024c4949325154a2e1c35992e9169d25061c9894097371aa48774b8f970e39645524b51a276413489e90ad10c73a4c4314aa5a09a357c7f8461d85f218746004a7787aa01dc14793b717ae22143c98d9694bf10c4a5f88e08c330ee473244fbac2213ea30ac6150c31013e1ce804f127f017c0a5893f272615a481f493f80be0f54b038cb5049a1f640a58103127d013e6c4804f0862242c4a0d4bf1cee106673a8a6d063a28d2027c447073a250402783938212052a027cd891cee0e7402782719b960e4a027cdcb086225041cc839d04e2013c9c980ab0ad601cc245876d26de495a138cdcb08622504a5f8399073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c1ac8f029ae7049478341f383e611226a1c62f254921e62b9959110f134f601e80471d7d07b617681ec8dfb1bf48f04cbda09e455c1528f06954b06245524c7b81d203bc0194c5f86ee54fa0f6c2f703d925b633d896c981757e49c0816302ca2fc25c9c79d18c90b465fb8321195107b617981ed1b820b443a084d725d24bb426f8c4507912b9662186fda3a6361479943a186fe0e5a168c1ed05a20e8437e4803997a33ca37ec149194e045c1cb842b073a1e5c14982c124120dfc325863f0b0a33ca1d0c2d100ba35cc0f681490c7a18d439a873d072e200c1ce80e107422ee2168c4cd09b207b46b98c5f05a2350c1e494f50292123c6e086210b760e741609209076e1bf471a8a7b2d4231ec5728e0d172634f46054d739ae60e7416092090a0935ce0f68c5f05a2350c53d8149091e18842dd8d7298bf0524266839d0742317a736d5410891395e42e8e7726e6368c57e4e13988645326dcd05f1886456a54fc07f06fa2a7a6d8c2a9258126a600f870b0d7d25fe7b18c431f1d0e1e4b7897e83db0e1c6c681ec928326bc6f446598cb24152401c397073a09ec3ea45bb872e0e74285c27b058107b61c3888505e6384c2dd83bd1282017468d802b072e1e5c1ce83d905820a04ae5837706fe4c1432589a908924ce40f684e52706086c28280e103ae200c285871a935300ac982848f095207b427284ab1b7214120f6c3d903da36c46ac4941877a0bcc1c3802b030e06240f781f7099a13641cb8797073a0f64160828106fe2504019864b1ab2032c31f89a90cc516ee1c3888505e6384c1e485bb073a0b049048ced0a0a28e471ac6e1190136e66dc8a388b770e1c1e484d9099a53d40bb8a7b0c4222141798e13073a16ec14982c1241235cc6cb942709c21b846168a6b024a37b2709d373095225fa6e5d4ad095113ce6c98d96870f00ac31e86351b961ce41c3839708920f642794dcb85e6372c31a863d00561cd43a2873d077e1394934839717720e74160827b1c1f03842824dcb85e6372a2ddca39051616ec5f747ad8f5a33726f4d59325f2058c1c74dcb899a00ac62fc7350c6a18f41ce8397058226bc141837718bd36f67618f0306ba3c5a6ddca31181136e61458bef044e296a604cd211a460e5a3eacf5f0fa92b966048d3d15c9350e0c381891a8521ae43591231f8a39448f24da9a9b641548bb82a51e19368662190549b2f416462191549b2741648c182a51e21362606595688fab23d418782290faa2a624b7cbab12dd32d680c8c431fa92f462ca8bd088ff11fc22448cd996a2a0c4668ca89ae7186c65a8a83107632aa6afccb90f021e2c66a46638cc6075a6acc10d26cd340e5d78d7299d7475c6219092994b326cad18c98870f1b442548387072d2bae28e8aeb192e53dc6524cb598d62f9c3b98c6896cb2d94ac348d1924a165446846638456198a62fc6bf003d3156227930097af39cc1c74bd58866165c2c691e897a302cc379447d869e1d841a8897108fa58425e3c23910752efe011951a8eab17743aa4b9b9dca428414f9040971f0d44b088760870f15941c344f38da21cc42e4801e88073ecc7bc8fb11f0a02fc7da40e38806211c42888530f82038c7b48f6d1ede13cc7b040e3aa56038c05a904691e3184497346cd8c2223c436689b696eb31a45fb8a6b1b52323a56dcad70e464c7a259cfa9096646ca55ed32d0a2d2a4625092cc951f42bc13c914c94ef083c5114a1d80360d524a9d0970c5520fe064883e91633f9434b488d891e38c240ac0b715e9186e6378a8319590ed61da861a8f4728bc51495fb140d1816122857487db3bd417e8f0082873d440928ff8800f001c3328a1d16ea223453b881507da10ac30287a31e42050c7d147a38b161e8c7758f2312a63bea3d1c58b1162048c7bb87a31f0522c601e858b1162127486346059e5643347d591bf221a048c302481596ea1994179881494ef0b0c1798ada902b44ec8569147209a25f42db8814943b001c05b802b0d161a0c34485f70bd60fb4946888d041e481455e8af50c76188405b83c107720bcc2bf8a29140e28bc3978a1e911b0bdc00343ed85da001e0038695091e0b0c5ba83ed1c611e8e17e8b8c8a0f141c68841438246050a003c5d507da02dc2208007041e29644fe8a6f25e61b74533400785e20bac2bf8665000d18a691b8ea2828729dc0a143ed8f2a0fb4125862905862dd434a848f07860ee455646298f2a0fb412580b70cca17dc2208697248e0f0c1dc86290afe29dc547935f26ba22342c88019080e596c42587a3152118a6b278aac800f2874314906f236e43148838007236118a63148c5496a3010cac14ae18c06560a56dcb21016e199456d8ae114452cce5d88bb7161e1cbc5ce422184520882570cb3315c2049479090231dd52b867598fa3007a2b847bb4b339e5604947d54b2f81960722570c5b715c12be63978b9495c33eac4ab8fa28967472c25991bc95b72b6c8e291b12196408c7d345258f0e149255fc4bf126d262e203898b12ad27c6122823b13e11f1629087c4957b44ec6f28f05215a45047c690ef07de14dc209803d00ca4bec8a18e3522512ade36886d30b052ac629e80f0955f3cbc1af8ec6943b452489d8a1d21dd043e32b810e955b2e745878bb7292a2ec2554c05326b92a9e6768530954b061c6cf4a91a27e) (ReplayFast.packedGroup 6 0x2e5422183b90cc20f043b386211a362e141a8885d211e29240d58177112505b605a826e821b0294009816d026a03842608a29021a22144ac80a7014228dca9e85a70c1a30f43b380a90056120c6bc80a908862be4a138cb900260a4c0438d971bda1fb4272850502e6564422d8c788fdb05dc266851315b619e43e14483814a004c0708443014e0a4c3b680a90056121c6ac84831d4d05b605284c1026a043400982af014e2e543068c3d0eda120c272817302da2792241c163030e2a12086c4c1026a54f42d3860d187a0294054802b00260abc05080a7021a35e42c28a370906004c157858501c21dd405489b1039213642828379072d1f4670990508b0b51fc5c2410d814a110c00982af0526130409a953d0b4e183461e8a2909b2131c2c28a3701c2121c70a8223021a56bc1de8b428b0b0a4ca9e85a70b0a183461e80a905f651fc42e82ed0c1e421484c908d212a424482485b50d3e1fb2307cc431655122e176860f079106ae6758a9b03561f4c44c850d047a122c5e78c34891748745a941358982346c44280a5015228a42218013056a1f44a5b813507aa0e441f583b90ec21bb40eb864b0e360db4242896e826b13043e880a500260abc176831105ee029c0508443015200ac5148b37260a28fc42e84850916184410d80cb026a080a59bc39700260abc18880a7088602a401583c9147e217424582291a0a3562563c37b075e075a3e8c2ed014a130468d8a290c421f44ab6887a8fa313640bb8013055e0c44054808718b60e441dc83c1158e509c1a38d4b03561f4c3e88899195a2e445384ac780260ad4149844301522be46758b370a1a2b1c5e9832301b9316e00982af0622029c22180a900560e5c4308187147e2174618cd59091528fe22180a9010e28fc57c486190c20f240b2816317e60eda5e5c3d7069d2e560538c7905b2280a5c2cd43136d2df68ab8c4320b52dc64488528950b0e5c2378b3e89831304542465d9ab24a0c24344c1814a004c05382b5088602a4015876d0c6a18f426080e115f2217432e8ab70e8a0f1c5b8963f0a09130600980a7055e02a4015876d0c7a197c90d83c716e21d1427282ed09812be60098af922a12a1654280a496e318f4b20846f13512a16054802b15092c2e015954325052be614982b51b4102a60548012950b18d431e83c30e6a1cf45dc8396947f2fbc1458a392992296a514c4310149289e1eb8e1e93f30fac3cb42d185a231a20e8c1d1051927de3648a3f172a2f2c1918a2e93df2fbc36481e783ce31f23e2c8f5279a280a366d05f217a0a5c78b4395825604a475a40a585ee029209fc9f3145e28a45038a27256205fc3e2878129510296052813f082a04fc1ca8391014a1b324ccc9a313f22c5c50d8a09114e282a366c3d507d61b32286c50d13ee2a122a7c12b02523aac6218eb48a3f0a6c14a8edc872b04fc4c680a5027e105409f842f08820e540528797056e153c28f839693234d0c272460f8c1e57fa28fc02b0b36346ca988d8d0a3e17641bd885d0a0520ae732882a872b0e7409f842f08820294158802b0b36175449a8d1b2a622fb42ec885d072925be42e88928d9b346c6a6851e814b0f0c17b813f131a0f1c052439594722fbc52d8daf051502960528395027d153e034884f188635f21cac59b260257b41ca85c307b22662201d3f51cc9029609f82b7056200ac31a859b0bde1c2c00f82f705da1d043a2873d072e2ee4052805d09ca1f5435e8e0e814b04fc15882b7005617bc2208641049e29ec31a859b135e0a4c310842f099a26a41bc80a501c22c7c4bf8c3101662334201896f209d100e6218d731ded029617d947f0d9a2174052840320f63b747b5854f02464152201cc4308063cc48898a9d13dd25be3798ed491cf2bf41bb8a568973239c85095611dc907b6a9f8761061a264209fc1ed027e0bdc94f848f250a04146e0928707820fa41dc83c305e622141c3828d12dd0e1e1ea839109720b0209fc13f070e0bcc176848f1cad25be57e8aac870f04fc1cc81ed07860f041f483b905da0bdc1798621110a36344b78b0b15fa0e1c57c4b0b88920e1c602496f92de2c2c146837711f62be452bcfd30a09292e9b9885c93ef2864546949514ad14364fb89f925922824b018a4a827f0bcc0f683c307820fa41dc82ed05ee22146c6813f08920e1c528413f8722346c1a8888505820f544b782910972008c03d88fb027e2dc428684e4827f04fc5b8ce0f1b952c6e76181291d512c5eb018a7d1c4228123d1c7a313e52a865b88b1b15422e145be81952b652c4e5898705162d130647a84c114072a6418749a39346280a61bd02520323fa47f08ff9204216dc2c582fd0fd930d66618cc918b637dc61a4b53958e2d4c0d487cf0fa220b462e8c36985f10742244a5389e6294c7998c431dbd2f3e6af879d185e0ff211dc23b0a992e2615382a31dbd2c665e98bcf17f64b2455c4a51872237d2508d4c729ee34945088a7d10162942585cafd15f318749588bb116322be473887a30c392be65c48bb115f22c2a618d0f11886410a529c123148b3dbc7e18fcf1f6d27e65438a45114e294a4fbc9f7140627e44538a04982b312c4538cac966f357ca6383fd0f3a064c60a8c31292a2cda73ad1751f7a048c79d4e7186461dca71ac3912d2d26060de833913010c5696183149c1b)) (q (ReplayFast.packedGroup 6 0x183a1a8d2ed07910cce6e38f4283a31484538413f827e07443078414827f0744307813f0b4a074431f833300260e742608d1b05e60ee41f58d8d06a228fc282460f87861d040fa41d1827e10ec1ce813f081a0ccca03865516ee08bc0e883990c6618ec2d2801305e600ac26d84dd099224b46bf83770dc6179457e964e866710d409f422f87820e72112cf411f82048c8bd421f8a0a26ac44941d189aa04fe08686330c7618e4332801305ee0bb4179862100560e641ce83d9135e0f741e0879503a20bec32b928d199a2ee41bb8287265a481468786e3027e1a2c62d886b14e21b244d1413f8dc6004c09a813f09e6369c52284890666010c740840683a304341ce83e90f2a0ee41e0802b0c7218cc1cc89af07b218ec00982f3045e08942f5868b0d06087c902800108261c442a181d10dc615f42178d170cea168eb278cea844b04341ce8795005618e43198399135e0f6431d8013044a168c0ad8ccd1b9635e432a93390c1d0896117810d073a0fa41dc83c1005618e43198399135e004c112871b004232dc47d846109ca2434386471b8ae61e541e086330c7618e400982f705e618840158d79051a1a1457e8bb90e2204fa386c57307b200042728685097a35e40e8860f833a0e3a112c22f073a0fa40868795005618e43198399135e4cac6a6863b077218cc01587950c723f945dc871b09e24cac2478013240a30bc1e083d905ee0bb4179860f0a8623ec08a84610e1a00d40bb8013155a04d41128cbd1eae101c423885110a61fe4a9c904321f603f477c4225844a284418d8b2517fa14845fb4a11934628445354225826a369c4e08489044a5172307c63b07720f041798a571b3d08be1ce83c10056043431c8633073226bc1ec863b0a6208bc26b810d0c760e741e085310f2a0ee401586390c660e644d7801305ee0bcc70985730e22343c5dc8c5f0caa1a1457e964f0f461364307923f12f5384e086839d0f2a00ac31c8633073226bc9958d4d002600ac31c932b09b20bdc179842b14ae269622a850510ce4bfc4018fcf134930be2f584a1185d383e2548e0790ba2db26fbc2c5057e028411582909beb2b5c577832b13f9336e22380069997162c2dc4c498e061c0462449eba60a27aa208c77d082127fe4ff8a5d19962a1a3b7ce610b8904fe00986e314a604fa2d1d4b70d5e168c34686850ede2ee466d4dcb89b611226d7d533050651d26d3cd932b520a8415381231ee1369672780069b430e0c0e44d9f8c422cca6bfc5131266143c0678cb708c103261718dcd019235fa6c1c7cb14d5174e0eb85d3265935e62248e43280d2c5e5078b1714d535ce6758d97025229126afca5914de20ec5384a7dab1a0c7c4e7464b94f6268c325883b14ba1714aed464b8c9629f2531c1231eb1298672989fb14c258dc5314d4d87b21a34342842b1ae1352e76381231ea9343e2988d0f1c0d350e29881cd130d316e73a895998b62562117c5eb045d2c2e2248c05000d089605980b52231051e1128146940b4034585462d8c5a2812692c6fb1d1926563ad8994827b00bc09e4abf8a5a2afa5f6c6fb17d9251e1308946938700ac05b89c298371d7460d4b6787e239a24c4c59516cd00063ca8000842f09844c44147842e051a47ec03711f90fee1f883fa932b1d9c6d341cf839e360a322c03d1329190e32186450fdd341604895ac99e317bc2c14c5d8bde10c462e4cc99ff60d748994cc39cda0b0220fc41f186131f6376854c98f311249098afc986b26bc61a40cb858a0afc0508c7904da033c065819903920e0c2bb4c3d886230f262ec2af0ba5150e00c8542831306240c3803298b704ac0948eb6987b10bc1624bd1a2763e348778f0522962f448a04c3584420e2a597d2d714b127c647889ad0af926a64d490bc8ddb09044f842538dda094a478c8f1165e15f260cc27b061d2f568ec8c4321292f4e83c8c4323712f3e60c82be970b36944234209a1de3e348a5913b1a8a02cc021820896b7368c59048f5a64e018447a4b538026537257cd4dd264e15fa309caf928be38bca3987650eda184c2fa8bb8968712a442e9504966f10ec21e82c4965729bc1958cae95f3517c13d82d905d20af41c680a71ce52b6e141838c951b110ca6b497192e20d3a51bc439146d2816b358cac8c97286c5318a0519d22a322b7c56f18d50d461a883d906f6192a54dc35f1da92a165388c6f065632c2016c02d0791292614f8fdc947f4bfc52b886716b6224a0fac10d087607d251bc437058128a635d964d13a1279621a810c83eb0e7417981f489ff1b740ca84ff09dd07d60fa89e5021926a67ee835f206107d61368199005604342d2839706ee0dfc14181f5099226a20fac1f50c7d279621e82c092df25bc01f80451ed525be7ea80411eb1256678881251f2d1fb61958b488c1b11bc30646e184fa367a306c18b0792059470b44c189ba0436052810d09070aec009445b8056346ca9885d910b910ce00d81ab9d4a15cca8d417391ea0c3c1118cf0826b2f5421990830b1241fa086c4c1026a183461e80a50026029415a8173026a043407081ab09820e4468d83b906a214120d5c173026a043407080a5014e0ad414983c10ece02a42608f4f0316059422184d915f2144ca138db91b2e1b243708cac82e7029400980a5010e13040548135021a0a4c15a82af0722) (q (ReplayFast.packedGroup 6 0xa4c176812d030e4dcc5c389ef17a504b6179813f01c630f459b80cb00060f040c3806f0c220a4c49a82c5010e54145c3942719722f4c1a386c90cf629c45798c9f025a492a0c3c2f301c6000c5a140e38006043426d8003021a10ec179813f087a0b04136819903ea0e441f585a51a3622142e7863e8197000c052c13f05e6110c54684350149028655383c8800704fc17980e3187a2cdc2fb81fb16ee399c15f826d058a029c05086330cca0a4c17b82ed0c4200ac00184d9099a137c49981dd03fe074c0fb8187042e184c14192050d7e032ca2684b316da082453e8d82842f061c015930503a6137c0cc857716da08243eb8d5914fa278a0eec5f7058a0f0443d81dc8007038c179813f166e17dc0fd8b77058a029c05082bf0c6618e414982f705da1884015800309ae02ac0ad84cb126607740ff938311f2086c6989375052107fe3718d730c9507762fb8b7719c61e54a0382190cae34c46fb4003827e0bcc0718b3703f617dc15f86330c720a4c17b81ff03a60ef40ee84e51b5e000a0eec02b027e0bcc2fb80e3058a029c05081ff260a0f0461e81fb16ee399c15f826d0332021c28c89b1098e14b40ee86130506481435f834b070607246ac9505170e29f46408a6a83bb27c4a82944d015e314c0ee41ff827e0bcc0718c3d166e17dc0fd8b77058a029c05082bf0c6618e4332829305ee0bb401581ff049e0f2410b84e5043e0a0ca3a85091869087e9448ced0dc612ca10bc3c90bee0b1405380a1010e0afc28c84c70a6200b40e68ced042e156c3bd81dc83ff17dca038e89170d07ee09f82f301c62a320eecc811bd9045676f8f4706b63c6a071c21f087a087c08a839705da04fc157802b0c7207747f280a705ee19542fb80e31cce194c2458c1117c608846dd80a11c863a24332829305e604d45be897f0fa2344449c88b500821fe40cb41dd85da04fc10f82af022a0e5c2fb80e316ee399c01581dd289e0d2462e920483bb087c21e811501c604fc2fb86990ef60bb410f82af251a029c043839716ee00ac1198a3124d20de40ee84e500be10c40bb8167186237b464087230f861f2c6b693510cf1077608a83c905da04fc10f82af251a0e5c1ec85f701c6399c332829305ee0bcc310851903fe14b40fd88f1086251344c281dd0d3a0b2c05789cf14fa090c729883b150d0b2e09a8c3712de2f5433e8bdb0bc622cc2d5892506be41ea119c1150792038c09f85f705da087c053839716ee399c17b802b167e08a411082cb11f208cc2668936859704fc10f80a705ee04541cb82ed005617dc0718e67167e088411483c90a5a08ceac3843119b1000e449850508aa219c62180030985087e08a8397027e17dc07182f300560b04ae5828106ee0a0c90282f705da188410f83bd19da192c29886e318b5087e09f85f71cce2ddc1658425079230440e9813f0bee2ddc733829305ee0bcc310802b0712087c36084d709be01749828e01006602b41198d830a9e2df44bf8ccb0ce508ce62d8a6114fe2a1c38089fe843f00ac35f84c7099a01749c18233043e357a1c4c38909ae137c6758cb51b060ebc91f9054875f310c8ca43898d7e133444942cb8892372cb1e4115827e1e542ad83c107aa17dc07194070cae0fa401582f30c720ee408a80a7160a0284744866505260bdc721843d03bb115c5be897f0fa216d44a8904f0b1a01ae0358264822b17dca03865707220b046618a511b96317c6ca40e3827e17dc319863905ee0bb401584a10d1a1a1408a83c1072e0f644d780e3014e0abc21685d31ae2561c1108b3e81c700ac34686390c661a1408a83c1072e2ee41ec8ccd03a61284247813f0bee0a4c17b82ed05e6142c160826d06ee4ce41419205265a227c29b81dd086a038c5ba8e610f85038e24489c11886010c07141dd83fe10d44d241158d0a1a3409f85f70c6618e417682f3005604541cb83c907b226bc5dc8719199a07741d78531050621e451b82c110c2139208ac6850d1a128409f85f70c720a4c17b82ed05e600ac1ea83b907220454946937521b609fc1578223240a14dc55e85310dc610d45298998822b1a3434283d5199a0fa41dc813f05ee0bcc22183d507221d84250848f052610d44cc93a9059605dc2a188fb022a15dc0d88b1907a603dc58194c3047a51b2165c50525fe11540918c430985085e13681991b1236846c4846100520e2209fc2ed027e0b2c10b863b07861cf439a859b11ea31544708de4882b07ac8a04217859604fc176802b082a1104223843b0b3618cc2f586890d06001c4b58d51042e4dd41148d308597004c34583bd078e0f0409f82f329ba0bdc3108711041e04fc179868b07820f1c1de860f05da346c6c684a926e623845c3914b209a11b4165468b827e0bcca6e82f70d1629da38dce7715591a2e09f82f329ba1a2c1e1888c8d1704fc17994dd1aca04fc17994dd0c420ee4599460f802604fc17994dd0c1e0ef41e0863b05ee1884345820f0e2328bc50f89f3145a288436487031b1d1a2e247860f078204fc17994dd1c61183e388868b027e004c1768dcb084a183a388c13f0d160bcc00994dd0c760bdc3108711041e281c5178a2d178e2882388c13f0d160bcc00994dd280e195432b964f16161c3626e95048d1704fc179801329ba18ec6b2863b077219d62478aac8c1f369422444c18c76) (ReplayFast.packedGroup 6 0x161c33786271a250b2616491ad21460d64817459b8e2e4b3a2a7c25d010600ca067c0cf08c114b65bc81d68a2f1114261c4c323d2163c8f344c38b0e16248f544b3a3123d2414d90e88917163c697445b90fa366209ac135022a019c244811518860d04559909c8713310c57291e08697143c3714349920e41c2199c4590b050b865c28bc085bf53d46c842758b2e49f2121cb890665089e598905d0b0e416a10bcc69195231dc64741f7a13647ec1ad91a4826b4674843835b23dd04061ea8dc1250e3232077cdeb12760402069d0e11cb90216121821680f7090c22d823d14b9017e03d80030056136402f87910e8e3314663405f800602142fb869500f6034c0b383370886128424780850bee133426c81770006331c80983972412017c160826304ce043c0fb8d8306c2208444e80ef28121f0a069c07b031a110c250848f010a17dc26684d902ee000c015967b198e53f44c7892d0d7e075c9e2877b072e017c06982c105f20a0414181350b0506360fe9380826b0b8416f81890791034ea7e82a91a4e0e3c0fb818d1b06034c077cbf7137632ac4df8c9915da32b413a8c8e81a71f0c3918ee1172d021603d84cd010a00ac001839d07322b641e088cf0d2a150c32886530be2049c6008583125a0d2cafc408580f611041ce8003278a194c3288795268253f41cc83c1270223ec2a78b271bd101ee03d808500060f0c9de839c810b01ec00186950bee0e741e0808500f6000c34a85f7073a1e549238ad9088e1b8c29880d3201a2aa49d98d170b45034e62d848a810b00ac03d80030d2a17c42fb839d0f2a32244938d0103ae3f9425e8c1109ca000c34a85f70732249c01585f1073a1e546448d0103ae3f9435f837906ee0d24328924715b217ac21784470cca02148068aa9254e4fcc6a1803501a6593c1c480ef0986122c49c8d05135103be245831b0a95034e4bd82270a3e2ab2042c0030d2a17dc1ce8795248e32244938d0103ae0214317965b05f200649ae40858a32000c34a85f7073a1e549238c89124e34040eb8ad9085e111c2ea86650056145c4d381b104462b7404280d3006a03bc2a5848b0636130c0488125152a2bcc4d08aec81df122c25985090636024478640e980a609aa064c29f231501ee06483c70006110406483c1073a53f46638293072e10ac2218665005614b407480ef1ce60804272807b2b2204d203dcabf006649b403d95d88a5b000c22080c907820e74a7e8293072e10ac221848f0cca14b447c84e5077a49a409ac38f055204d2296c5190a5a07de6408509194229ac6558c69195a08f43808e248193000c22080c9073a53f4663839707b2110c24781f70f221d1c39b85191d122dcc2bb857d96ba31a464c8ce915d915de98f8c651692388456b41f78192123c26084e5095607dc23a44c18a3211d66408b5d195631a46418aec83ef1dbc0fb8cab18d23264165d59f195909d61e9864f02a9032622084430942000c3ca93c5268209d4064900d05e238d2064c3b9278a3a2422b839105260f0c328879526820f54332802b08ea13941f480c905f209a415482cb216e460c74d915488eb0e4432883d500560fa406482f904d211d492442758882000c9e28653078619443ca93410856110c250848f0cca00ac26085ad04ea153c8068b2715fa0ee43d180d507320f5430e813507d20cdc1bc86bd0d6a13940d88519173e2bdc5508b1d0d922c4a2a7c3d50882110c17c83e9077237346da8afd1a051306178800308824f141e187952682110c24784c1106a1b8c29884e50956243468181f709660c6c07144c18772000c22093c50ca21e549a08cc7098237c46e6955e8983110400183c30f2a4d04221848f0cca153c27284ab24d2340c0fb84b30636130407194c715d9153e221848f00061464681848b09660c6c28480911df23c547838eaf0a6f180c5a8450995da2bccaee8af089873c5478595851e0d13060488dbc89672c945fd8bfd2c062fda245cb1714dd116e121821715bd10b652c931f14d50ebe7bd86ed16b90e264af88e91db60a547764383a22a02cc7dc435384464dd2165c3c1278a1b8c25e8fe4857f25f4827858d22ad0a4613d947e84673b0c54d8f16844f439481d835f1fc108865658340843f3d447ce835d1f1507ce66181f30581085e12289e0841319ac2de8a6483ff2f2c1a941fba17a3f741ae90aa83ef299c4fe8a6b044e29ba0f7c45f0a2104d609a88671112115497f8be11a2107760f7818a830f3c1c0928f8e827f0d546498cce81c733248c340a5853e42d200fceaf053e3dd2001c003098204fc1798b37027e000c260801f05da4dcc052863b05260bcc703401f800600ac39e873505e604fc2608bcf0456007c61e80a50c7a1d1431a863b0526038c096826d033208ac5dc853705222d9400b8023083d038e14980e3025b03849ea40e3890a383a052c0030c760292065c777152501be63495d514d5000e03780031b1901be03782f3027e038c61e8b370196000c149812d08b6509c2cd8cb9058a2f4c04386c91bda29c424b8cb0825b038c065813f05260bcc5b6406f825a1334179813f01c62f3c26c8c3d0196000c176802b07820ee42a188fb030e4dcc03786111a3622142be893508da0a4416280a712661d9427e418785e604fc0718b3700060a4c707412d85e604fc0718b370006)))) (q (q (ReplayFast.packedGroup 6 0x419a1c3cbc30f0a2f120a3c139028e2fc20fbc60d0bb60f041ea804d00a237041268e5d0fb205149438057003202dc1e182f91802192c1cc83eb077239942b8856907960e1c57e804d00a237040a4805700b2007400c8117130e07da306c3d5009a137c01645db80b202dc08645c1887204322d7c615147915f66388d6a8a6715f42998c688afb091c7eb453f85f20b741e4452d87864d5a285c0a92775133e05b8a22898b0abc00944c383ae0dec3b044b3855a0ae40034489816e000a238c2af28fd111689a8f03054a412a1c4c07f051d0e1e1bf852c868f51fc33089ec8443382425940a183fa302a017c78d05fd00b6016802f131900b60178149016e279401796791cba37040508387005a0aa411083c3072e37a426c84c4844302840178dc11cba59e41c3802d05ca09a402b82a905260e2494284d9022e36ac371843508560d1c29f86131e2211141104347816e0d1a1c4c057072e18344a0438788e25a7c0818188805b00bc17c82c11b82123c05080b70a8600b41e183bf072e1de4285837f0c360ec439b851516e6130c2be402d805e0be41608dc1014202dc4fc8387099e00b41268391250a4a1c308402d8a620e5c1e4802d06fe37c494543878142150c0178dc10526045c21a84a303ef133421581ef0dc613cc30e8389210e291435a909b001a3b7a0bacde9072d05a60eb837f129904d626e8448822b176c636402f81420a4c0fe80812bf2150c605816902ca058c17882f7005e09341dc83c30fb204542a1811709b210ec21781ef0dc604d208ac3eb049a1f649568391058205d44e892e509b207ba017c1fd05ee57e40b1816511f602041cb802f05620e1c1c784d9264500be1cb82f105260b04285828303fa57e40b48081005e059417882f705d605dc26c84dd05be16b4224871326720f24233871d0a0225dc94c85fb022a356c1288c43007a54a482e41158b5e02dc08b82d10b8207dc244896d0229170605b8aeb0b9e1702050c0a1131a028415882b7052602dc17b82eb1bae19f4345839107d60ee49068b8f0b3610bc346468b8d160efc05083970bde17d433e82b105d6375c17b80e7056e0a4c220842f2d361afc130837b24d2494427285790e7e1cdc2b2875901c2385235fc59b0d1b045c679468b81420ac41cb8441085e5114b04969b070d19f621d80a0870f0bac076839707922fcc1db89c904c243820f9cc6b2d462b5a050c67d029203b40504175a88a093495683868143028416081750786482417b80a10582097433e944502ea0f0c1498117072e0a0487089030992112499c84671126141497f84550d7e310c4c18c4080f319ec03c417582ea19f405082c103e60ddc12692ad0d1907ce0ba80a10d1505d617b867d014205d41c883c9288a0bac160825d05020a0c8708713120613242d641758cfa028407382c104ba5824a2293ed072e09349569293070e1f648fe857108c205d426481f28b4b169408646fd82b20c5a376c66f09391afe803902706be56f235ec32117f919f633e80b713c919f6215867c8d1b0fac514467d8d1a0e4412680a1058219f46e09287028a01fc32583eb129919f609c868d072209340508117077225c421a92ff0a0a115401e867c8d6b427c84489131dc51a36215843501420b0414981172412200a345d20905811a264338671059119f697f8867111236146398c408b5f02dc2d7461b9cca47fc1df8e8e8c23192c4e845778cf623ba29fc6130a7e3d143388f4281430bc4050452f82ae0c5a1dac413076a075a284c67109390286179857701420f040a48dc1188a14bc28c848f0c3614246408c6919561fa464c457781420f046e080a1049231142978519175602dc64082d0862f0fc403387b0842f163c2c3918a81434d5414982a9014209341c883c3028a370472e92870292096c215821709ca4a2418b82671b550c5e08b86e3062e184429fc4450a7d0c5e7a38f1b06ba3b2a10bc3eb0722131c12687d904b602dc13383b923fa2e3c0ba40a19cba37040a482a90526045c10b83c905ca0e7c050857708ae0c5c222848f016e045c21584751caa186c110876f0efe37b22bbc2a905ca375c05b85768b5f130c168457787920aa41cb8bf3098a1e5c07081d681430aa410b82e51bae0f241cf8149052602dc08b8397094610ac1b489f901422c5456392a901c216bc22b8577088a101c423922104423ba4307c2791e1115de8788f8f215e3c1c8ac860326064894a5a453f8682019c03290dc898739842e0867c842f0efc72e8dc105520e5c10b84c51321085e39f852b0a320e5c15482e51bae0efc134871d14f60524247825b016e045c251842b0d12115c10b837b0a7e1cdc23481510c82183c46695290c062b5210bc4570292128c2478e5d016e045c1c789af0bf62dcc26185772a52085a344c51905520b946eb8149091e02dc1688e610cfb19f45a4817f15ad1a1630a903e898b1d941bd93231bcd130e26184c48cfb02dc7308b4918d65a7456b451f8a3e3bba33cc22315ba48f2328c59118e9193e97f8867054a0a7c9078b9a8c97040c6e1463d864e2d2231ac2f11a1918ce54b8e308c2318448aa4627806e1aa230ec6fd20f9184e8aa91e10ce2478a308cf3323a63edc8f0800d23c5183e78384571f1e45348788acb1241174e7fe8a491d85122e301848a8b9f2d7c1908b248b47) (q (ReplayFast.packedGroup 6 0x21403d476b8ed626524bdc15b181125de1498c7887b30f6454f49758b0e262a1f2c3e707c925be3b68c1a92db0a4c57c496b94a20b1232ec04b0cb9107e00b841e8ad715ac60641edaa8a07b24afc0030d2515d612085748a6f0a7c00f90a50a6e42ba2fac5f519e1257611a8237047227ea2d2c5a50c7d25460548ca6926b041c692492d85820e723f4c42f20a104363f4863b021a000c054892185ee4d523f4c7e9000602a449082f3058924863f48003022e24848a3874105e60bdc176914b0d6a41347c690ef0b123bda490c3c30c76134417982ed0d6a4dcc31947e98e22000a3e6c56512ed1e0e0838cba8eb30a4c00942f58a86251a174cf13024a45da165c0030d2906160c2878d0f0632c20c2cc6b0efe31ba035cc99059632aa008c03f080e21443e685b900220612006c06b001a10bc816400d8fd240bc006901d00d610c44908ed080d724d480f87e9205e003480e902905ea111c174902d1fb619bc03542f5925a1fa4817902905ea3b4480086770eb124b68148951088e24b40a44951801a02a4224492d888e3b443f4902f001a40748008677125924ee032803d0b222f0414f85b7108e3a6c1a0856d0c164884336823d1a32337249ac4431da2003480e87e9205e110481689218c8a40023f4c00d203a0bcc7ed80490b321fa413287f70b56345417b8f5c8fd30bcc7ed900105420a8c3f448ff8b1625423bbc00b0681003621d800c88474a5c99a400d801a10f4768400da00200340958422801b40b40068f5d0eee361449d4777884a407a211c43520510036816800d205e035421a80870292000a006c00d203e19c409180d5010e0bd4211814914d90bd63bb8ed1091240bc80089351eba0bd48168695001a407c322892085eb1ddc76890010876407417a88ff1fb525461a0800b18e90bd621d8665091240bc80089351eba1ddc76880370246407417a859114e92536a10926092831224ab34935926a24ee1788fda926b24d480e843b09121ddc7688665205a1a542838423203d24d6800877711fe3b4218fc31f14e11dde22380b71276407c49a80030eed24ee22380b70006391a49ac2e91fb64074223902d0cca01ae80080490b1a0a8c035492d8b2200f49ce86031fda0b9c7ed88ff20011fa6768844720590d0e2c6866f24760d0a174c2e9087a40723bbc4390d290ba617482f10eed0ba68008447205a0ba481786710b164e7430182f585ca3fb2174c447205a162c17482f51fda3d743bb840710a21f043f486a89243108c80e4913824a49ca34cc7630eea1a62486c1251b150c7e5fe831f18dd242612c8e1c87f3211c91083f88c8b00f432246e78dce30848dd49078cee4742478c4d903fa137c3b587750ec61dc41ea82f71211213e1498013109d23bea92843d033209b421d82c291d317dc0cc826d07b20f54223843b0736001a466d5251bc9227e14f923119b9223616c83090eda27a41338e1091132f5c1c780eb1cb921f685d90a51eea1144857487ba2563fcc1ae915a88a7114c76c907520de2d5481a445388a6310c79084b5218907760b281dc90f300b41ce486b886a1392430c02d05891c4617b871090af180c933926090a70bec14646118c22318a2bfc6b50b8e15fa284c85710d621848538853208e045c1788f8705e600dc87a911d0b0e1422430c86110d7446c4299047010e0bc44c6486190a6411c4309111007a0bcc87a864522392186429904719be4422429c85710a6444408b843b22363614212911690af02a477e4853815243d447f8efc89db50cc688954b2a4613b46f747b1824a47da24ed13910a646ac24e8671235a1ec43f4c1170005127624e906d2272214c8d582a30b1a1fa4a86919a8fd3214c8d5849d20da1fa43d89139234604ac42b47e990c2467c28387e890c321843d891390846468c09584291e3d218624e906d2272214c8d582a310c11ec689c849d20da214c8d582a30f622186621919a8f631ec442bc43d1e3d1ec624e906d10a646ac6c287b090a744e42238f1f10a6127483682a10b32110421791a3233e04acb5845078b1a0a9428348538876466a24ec49d2325200e09288bb2b424a023f4c4391e3d1bb609286ec893b0bcc24e46518912043224ec7a31e3e46b424e81272356161c328919b00b6337c1499139218619c42db8065171a358417e88b3220a1ed41738d1d1f4119468d6849d024e46ac3d18f1f007a191489c449d8f463c7c8d682f11f4212748d582b705ca016c8829139233602cc0918650893b44e48d6858705e23e843d18f1f201e00e409186450ce2466c24e8cdf21851f2e15b935c8f6310948cf46458ce2161c322855527391e8e15a80128bc330ac1a187f30aaa17823bcc2b500591dde02380431eb91dbe154839c85c3460c78882e122c11d660958a6c8e8b02d467e942128291cfe9c692e08e7b2d6c54b4737a20656ba39ad5f524391c5e5978c688e2302a44c644b3856e12ca380c39724da0e720a5d1491f1a052c89d46bf816a16e235ac29316a51a36a95942100111a2e3ca93408d0715ac2b38bbf1d4918c63c8859d0e6218c4341895d12e919f694494f52925003e1fa800e80bf02dc02f451f8a3e4aaa325c21127e1187604894ce8c3709044fa4613847e215a308c78b09224dfc5de409d813a004a306d3c10bb7004c0a4414d802605321c3c3870f16) (ReplayFast.packedGroup 6 0x77c00840a5814a45f2007cafd001e0bcc78a400f9e262bf4149800f1e2e545c029801f006a4d642e9805b1e0e162c202884710a2212c42f87c124b20b9477c845108122b8457d86a90012047411b81df0e064bc407b924e801f0a4c57e8f1300b63c1c007801b00a6007c31a8f1508ee1a74350869f1e063c3c1aa839f0812238c77c463585e62bf223bcf1315fa003c029801f05263ba402d8f0707de16dc202884708ee3be41728afc801f2bf400782f11d5d003e57e82931dd23c4c13585a71e2a016c78383ef0b6e1014423800f08ee171a007cafd052609ac2d38f1500b63c1c2028847001e3c3c3508f0324d20b941cf84091df1003e7898ee90b6e2bf400785c785ca3be2064cf17019242f22bec2a90d0609aa2afc655297e275a2a8c92917610d0e1a19419185514be2c888051031133e08382d7183112ce2db889e87db09f450141f59b1a07d21edd1550b2246121eac0690ef20b0a1c1c3690d8202dc08b83832cee1f744cb43839e1a2a748ae90b3007623da116c5930b1a462210ecbb12c062ed20ccc6571c4d053601b866f1219032e4ae8ab5019501a64668069045a08741ed83d50706066421a814d0d3223821c1c8ef00d1066621d8069919a01a406a838280d3549403480a9033101a600180690baa0f6c3ba876307aa1a4c37343d780060be20ccc0690baa066413683db07aa0b0c0038ca711c101a6034819904da0f5c1f6852f0aa2168426782f112a20bcc172855f09664e4c003455f899e0f6c1ea828b1a6635746e28e3702fe11422a8cd0d01aa25441ed83d50dce0f6c68680d512a20f542fb8af48a5f0fb46ab83d70aa248bc702835f0a5e35f22a8cddf0a5e0d646be452f9bca133e15b8d0087db01a41eb83ed0a5e133c6be452f87ae0fb40938de487db23a4478895107aa0f6c37343d780d237ec1f683d71b3a133e4278c4287af010c0cc83d707aa0bcc1728e9d1baa164469f880910be1efc45c952b2a3a00221f6cd41070723c431a43538b16514a198d54d2a410c5e2e3890a861b3a249e242d39ab2121a072cf9b024a45e206dc2e501b61e8c79b40db85e23ee401b911504ae0e0c17e91e701ca435c1549159054e048c06d8ce7180a0ddc8ea9199062e055c0b0901b099a477a06dc2fd23ce039486b9159054e0aa41788fb90246133c01b8383222a036c0e982d3061a406c198835323b64f1a1a9d159024600dc1f6809486631ecc3de86a8861b0c3415480db03a64b449ac868300ae1d9c26c96a503ba14041f48de685a7479c8ac82a7222a095c9cb922d117e476c47a901b00ae2a640a8842b12f903961788fb905fa45648f3829f00ca00dc88a81231b7e34da06dc0db05e23ee206dc2d322b20ad479b82a921ae0bf48f382e5006e048c06a9115070634dc07280da85a70bf48f382f11f720b4c80d92d105ca004c8ac911507063cdc091803701b61ee49108d3721ae1a0c8cc84cd23be15f40338e4f23a90b4e00982e51e6e0d4c8cc815704b20bc47dc803f05fa479c88a838322b20a9c09180db0f721eec91088131a6e435c16982fb180a25f2169d1e722b2445442f8123054e00fc16983310abe476c05e83ed80ce10ac8ea435385e23ee417e82e522b244541c1801304ae00fc8f38f37054e048c06d87b9244234dc86b88c72582477c37e91d485fb215415b87cb00b62aa400b801b006a0d4c1f68f371f720b948ac91150706048c06d87b924420bf48cc81ab21ae1dc448442fd856e016c1f6852f23d60d7417e452f856e016c55483ed1f72215479b915902460d4c80b9347016e14ba1f6c855056e2aa43da8ebb06a61f2c01a80171e2a0b9478080b32a5616e43dc855110be0b4c17d93b307d91ed61a982b715521ed44c48f9b024a26123dac2b7155211042ed852f873a0f04507435386a60bf615b81270f96005c7ff82e51fd60bf442a8ecf15523d6c091805b1ca2406a17ec2fb05fa4ecc7f1435383a60adc3e580350036005c554805b0b422154217835305ca260c26b897f0a5e4ecc993865726ea1104467833d044632246f3452f955221542978ebb10ca3e247bf8fbb15a60a6c3b888010f6a02544c4c441130d14be0ef8f4523da44848739185234e095c059829b024614ba4c1cf4d1f9247ac8f89127231a048c033898321d60a6c6df877093074ecc17d8e5091eb05fc4f9435383a61f2c00b82b70b4223d444793b3264e195c220833d119e322417283531bcd23d61728983056e2aa402d88f522b23e6c87e859501661bcc4c2c44122f123d615b8aa90d82016c2d084410bb6261402f88f4930f048c0958fbe91eb17e447a88e107aa0fac22749858ece3224188839d144a0f0c4fb4983856e2aa402d88551e6e3aec1728f151e0211044c48f3e8d0f1a3c3438cf692ff57041df803092fb0c5c8ea4909885e475245fc4cf14551dc603385bf0536565a39bc05f09510896112812502563e72248c66f117e359a182c29f1d350b565368db3144502361f8808c8477124490e41db913a08ea0eac6490609054e782913b227a451c16a8bc080c702cc2c886f307de180c0ed81d5006e54a4ac188d318ea1dfc423811910be2bec3248681119608540a9806301791a161bb8c568afb0fd4484425f84be1cda1c4c7710711107e1168684804b009420f456b8ae615aa0e5c3ff0af902160e58b9880f7))) (q (ReplayFast.packedGroup 6 0x14de14282eb1bad13ae364871d0dc623aa1e2c129048e06b41dc83c509d629b416a89fd07860c94364870314d61e1439a86f70cee34a2275c1ad048e0ca45778091047a54040d68aef02521df43648836878b31341948a4e864b29c41948cb0848f0e7403783b90026091c511810707865a7c33a92ac848f04a45d883b9173a06b45d987851722226444b88d91182091c1e28bb706ae1c0c37b86710e55091e5d881ad17662e4444b92af11321f4c5558241161e2ebc0da95550a8d06b60d6879500de195c05b895f091206b43ca853700dd06b62e784eb0252091c05b91a90f2231bc05b8a5900de2b5c0488c65048a186c0d6848f1da6279a123c0b723521e443ad8247064a29c499f8a0f1ca60cd428c8d83107a24dc44184ab14ce539c4fe44eb80de04a45d880b7144609143c88ba30eb635947298e31066a14643d08b11107a24dc089888309562eb420784ea8b9f02dc001946700dd14de220927684430884637452d864e127c0f985210441127e24f8b0e864f2eec5d8422199620c9c5db41f38b8a31a2094cbb50252088405b8a6f064a07ca094cbb500de04a405b8107015232bcb4f832718da4ab41dc84a30c1104a6659806f14de0ca41928caf18da1e541dc83c119560dbc6278b61075e1e046ed848f025223b493b449f8c7a2d7a18dc7910c761a4a11bc2e529b908866578bb5064e07ce1e18c6c822b394c0f9406f80de0f0c11b8221022a02dc5388bfd06362eda186c477053908de0378115016e17dc001830c844304540378795093e088411b83c1152a03849f0848f05a352541dc8acc846f045403782370782127c110879501c22d849f086c9091e0b4211bc06f022a127c11b817f0a4255bc64a8129290908de05b83c1141e580c5374221893e045405b806f078208dc11095fb141d0886296849f0a4208dcb1b8220846f08dc555452d80de0f04592831b161d127e037811507822d74655877d016e0ebc24f8aec863b229cb158b40846f045405b8ab9063627f2110c115016e29bc5da831b17f504560378115044229b418e8cb1195208dc1e08b5e846f32bc2908781046e1b241dc8c4d0e0606d43969494863b0f0c037422180de088418e83fd87862ff218ec221022a28d4037831d07822c9218ec31d07722f7218ed3f717ed088608a806f0646088450783b90786293c5388a6b292a19dc3974221878201ba08ac11500de0f0c1e08b6300de088408a80a916be0c7407380eb152a2d8436483b905ee0bc45a088a7166a0e4456889b90baa2d7429689070e690c765b086c9152a05242478b5d05a31c145ac4221822a0884037411580de0b4408a83c307fa173c10e831d0a6d173e5fb960317f514de1e181d301b90ff65fe8cb1063a2eda168c06f05a20f0c5798af10d922bb41e18af30772202c56642d180de0f0c0e9823505a232cc657817f0efe0dbc655935b112e4abc1dc932f189d0c86225936285a301bc1e182d11962580c65442d18f0a08d403783c305a2127c65642d18f0a01bc1e1960302fe0ee462881b505a20ff4afe94b885a3065464f4221878224fc587411595de2ae418e8aaa80df01bc110832105a214dc08a83c719d2173a291c17f2bce148c730820b010e123c92f96648c6b09b492042d1844218d403786bd196108860378c6b0442038408a86e70c6a0b4435288dd0d3219ec637878515ae0f1c5a4817f17251a66635869919fd1a9656b889d110e08ec90e8c63091e4c1c2078d3a8d331b74632463580de1c7416886351c9a1c7431a806f04421b9c720824915ae31ac29982d1022a1df470d967729221cd450688970ce2252231ac06f05a21b9c99f85cf01da39842e9c48f0c190c8664d832117e914de037968e863f123c165406f8a6e08842fb80b700061a542478ad700de526c90e889911b2038433289c308ee0a744a2831e8a6f02dc29b8003016e1a54735806e8a6f17dc11044d18c7653f414e4477816e17dc00194fc853b01a431d879114821a4a139c1950f1e579a110c81509a10476034844f04560b0a064cd470681001614980130009029628a86e2803f1a5442e400f914e2e02002cafd000a007c0078043014a032414e82f3044219c457082e51dcd032657e8005014a3bcc007801f05e60884202884710be34fc1728efe814b0014153829b15fa007c007812300860bcc874840510a21f0435482e52151007e0028afd0526007c153829b00b6435200fc00515fa0a4c00f829d00b63bb200fcafd0526016c79a400f801e001457e801f053a0bc4756401f95fa0bc475c400f800a2bf417892f4800b2bf4002800f05e23e62007c0052172003c1498afd00b64bbc1799189080a212c92c88510f82211c42f859100ca09546fc8dfd007a0fbc17290fb117610243018afb15c2002405e839f0e060c04139877f02a248d43f786a50d3a0d5489a4005801e0a4c57e805b25de0a7c5e0884710a2217c3e080a50ba656549ac90bb019211dc00f82e5023a429443e8537000a19a445d840915f619b409087db265d11de1788afc814b003c57e829f014a0bc47ba40a588ee0324007829315fa016c9778bc110a21f04423829f05e642ec1ae90ab023a056405288e324d21c7c8524477801e0a4c57e805b25de2f0442887c1108e0a7c2d480e9003e132c85a8159023b00f41f782e5214a02f404586a88023) (q (ReplayFast.packedGroup 6 0x580c4538c2282e72cd45b08b41114e2d8a06ec24707860f0403783b9022a232413f82ab027a03740b98ddb259206f2155ca7118a232cc614875716c509fe08a806f1192199406e813c848f0f0c037811507722324581421b8cae0c3206ec11500de232406e8c27185206f6b018b3481bb03746278cb316c206961b794a081bb045403792c901ba123c32b8e4482e71e2c0378493284e125c33d947f0c6a290a053c06f0136293408a409b81360f0404d83c300de0ee408a88c91606029c09ecc2314d62d7465587571895029e08a806f013623241dc83c3014e290c6128c1318524fdc59a40a7822a01bc04d88c907720f0c58180a7091e124c9b994bf05ca30f2053c1152652376a04dcdf500de09fc3b38661014e026c16b83bd019608dc0bf81bd02e6296460b8c63027a0f440c9853b01f2021c0d287df0f9e06c40db8869076e319c6439289064105ce0de809b077e06141de82371bea0cac0b995e6837b026c1df8185077a08dc0538df514da31ac612813d2c3a064c04384631079026e0538df50436026c13681bd18d6309474b8cae837b37d4155823d00de09fc10d809b061209b4053866105f60cac60b8c3f18c60f440c98247067214ec07c823703d20f1c4148825150a21bc10a882f190e06f45bf94468557086c0438df514da29640b98a788437029c094813d0555026e037821b061e03cc13f8585022a1bec15682b904d2099c17991031532026c053806f04fe19846fa832509524df2192ca6d184a31346518c9b047a2602156cbcf0229086e08a82e5179d029e037827f0eda0454a2f821b014e223213fc11500de1bec13f827b28be51845f682e50dd217d4aa7427f9bea01bc13f82ad078e2a141938a6d14b2290c527823f064a2d2a193c2ad078e2a1413f8df5047a0c9c1958c17187e229c6364349990e318a193c06f18d6309462688db064b0ce441e8839104e20b40f49465288d0ab613f8df5046e05fc15582ad065630946268193036a0ce408f89df0e9a5872156cc17187e1d5c63642ab846e032c6fa8a6d14b205cc5218a4f159e2d2a13fcdf500de0b5c1de93c926e60c44065823701e6042c136827f027a29b452c8173148629941e68b4b0a7620f44208215104e06dc0f48a69066e33b213fc115055658041eb421b84f6517c16c8e1082e70654533413d825208dc09e8df5065605fc065811500de05cc16b82e5189a0af40da827b184a064c19c811f13be1d341f14173825208dc09e8df5065605fc08a806f26e6517c6488c250a76064c08f8c4d077e086c9c084a9041d04f60948237022a01bc1569381064a091c61f800305f2564c97c8269027a09fc0b9432582520ab46fa823702fe045403782d705ca30fc15e827b182e52240c983391c16047a156c21b1bea04a411b817f077e30fc12382eb1a95091e6fa817f022a01bc9b9945f18c6583460b421b9bea04a411b817f022a01bc10d82bd13960f2413382e50f8908de5af87ed141d086e08a806f04f604a40c28df507920b5c9b9821b14b2290c4c98a0e84373b1c09584a9202104a608a8129055a2a3202ec40d00b904a608a806f048e09ec1e0802704da278c1de821b046e083c17882eb149604a2156c247043601bc0138115055a0bc417282f326e612a4107937d14d9091e08a806f078e272c5f6821b0c7e0af4133947f004e59d417283111406066442e858502a2470488590cb1f4e3c9c8e383f311f908de08a8237057a0b9403786fb0fae0c3a11bc069022a01bc13d827d0df61f5c1d4421b822a01bc37d865704361f5c552827d2485086e08a85f7058a0bc403781150bee009c00193412416331c32b82c504ce073455f8dc90df60b0c13e930508ee4ff41e083bd078e09b44f1827f04d20b949ba861f043608a476b9383142614646408b031c82308c74b8caa84430cac72041eb85ca4dca0e6c6e119f506b637191c282535414a968348822b004c0d6812903d6123c0e6811507720c9c2998221174631ac2ee93d718c907360d6806f004e0f0443a4115822a0b1c0f5848f0026073412383c3046e12c2123c11503d6123c00981cd04422e8c11bc441046d08860d68e61064d04560f5848f002607340d6806f0df64dcc25481072d3e27649cb849f064e18cc3af87670cbe196c110810d022a146455b8746844304a40d68327093e01bc17d82210a5a398465f8c6b133e2b5c61f87550bba189439a95cf154649fc36186db242d07ae00981cd035a04a4037824707820ee41e192ad03d64dcc42e8aad1e4e0c9436482a723924d1c8e241eb802601bc12392ad039a0f0c1dc83c1035a0b1c1e2823703d625e442e41eb835a073412383c100de0ee41e18013255a0b1c1e282e503d50f1673b84b0848f06b443a85db002601bc083969f064e073417882eb05ee4dcc9cb8633082a53744b68ba10b3a1464280852c839b0e7412381cd025201bc1e2810700260ee41e1969f18a22d04b018c4a848f01a4009806f078a4a1c126810702520e640d686fb15de0f0cb4f80eb01ce14dc6588b5f1ce600ccb1a84f71945073603481cd02521e14009806f078a4ab42479287049a041c1cc86fb07865a7c07580e70a6e2bcc5b18e7321c205fc0da84f7195a1b8c51941cd8e06091c09485dd00260f141cc806900de4a1c12681070df65a7c07580e71ce6072429b81cd09d5) (ReplayFast.packedGroup 6 0x29604d802f01ba045403786570cc2029c636804f0ade037404d8c6901ba026c0378115005e195c053804f14b2012c6358245044223cc63240a3803200a40e6409b805e0f1c037809b022a028c13d928d01962804037809b019602dc00193410ef6037404380a51bd9028e04d81150bee00bc1de80a3014b026c05b80a4819704542fb809a814b0c7c73040a399563054611409b80de045406e802f014e013c5958df5047e0cd441e88d9078e2a143c4823f107623940df86711935013e03486fb020e5a7c9dc80a324de0ad42e0839702762a04739404b878e00be052809b009602dc06e802f030a01bc06583cf01ae08d40da804f182e30a461394c3183e1c0c78e85390dba210441c82152a2220b4106404f814a037402580b7005e026c06580d7046a061408a806f052209ec71f8641009e20b4417883901b20f8c63640d9879e0cd46378c6318ca1c0c29d86dd1155013e025806f022a09ec6eb82c70196037405b802f0136029406b940b009d035e0c2811500de2d7c5a48b63166a2d845ac823f05220cd429c86dd16ae534c41c40cb8136012c08a806f01962d042678b348197029402580dd022a01bc065827b1bae0b5c61f8c4f19d2311a065c0a50136037460b8c2719d2307a052c09b00960374017811500de2a5456b8ac515e609ec6eb82c705ae2b34a05882d10723c7204dc04b016e0374017818500de026c54a8ad72c3a069441e8acd104e0b5c6eb826d29d62ba204dc0dd014a2d2411a802f0326012c08a806f02fe0f24a9b809a814b012c05b80dd005e061411f83e3107a209c03781150792026e37d82d72796375c3b3826d04fa07a419b83b7169a071c8708dc0805f00bc06e804b077e1c7408f80b700de2a545af8b49168208fc0c98b4b067220f441c8827105a07a41b9826d0e9e0e946eb402f81ba01bc08a804b016e00bc148809b152a2d7c5a48b6116ae08fc5a58841113a08ec5ae402f877e304c0178b348097037402580a5046e026e38e811e8097029406e804b072e026a025c0dd014a08dc08a806f04f60f2416b931b0095029608a806f0df6195c0de81730196146406b829104f6091c6b78bed251a100c11182290216036408d8639198e029208dc5191a4649a40f786e281b301a42f685f30d1e243c4d783b51a45035e0658173091e03740de806f0cae045437d85f709a22c0c0f98e850279032e0b9848f01ba032c6368e491955032e06e8665037a05cc24780cb0f12035c5ae93d315d9035e73581728197032c08a829300de0bec56b8b491336267c61f8a5918d20cbc1e781b5154614d43c3935b102e28cc06b8123023603640bc87a7032204c20dec115037a078600193bc837b037408a806f05ae4a3413d8657077e0e5c9e48223000617dc66383b72512110c06e8115058a564cb2984c110d505ce16585f70229013e08f8b62809701bc08f871d02e6037404d81f5022a013c1cb876d05ae09ec4e49605289e280c97593571cb2012c160404f81ba047c0de806f022a1c7416b9373013607d40b981e1053a12a438e818500de0bec10d804f1be90a76525806e8437447c5bf91f283c3196c4db8585254e0aa429f41bd8e3a39043648dd1065629ba0b9c0dd013601bc16b811528f20c4208fc173077e06f40b980dd023e045403786fb187e313c52782390656313432b863b067a0a742478901189506f60b980dd023e0efc61f8c4f159a312c3c4852282e7037408f811500de314465982d7037a2a146eb817304f630a20dec06f05ae03746378115251a09b413d8c291d2e2bca0b9c06f05ae03746378239016e4f2c6eb8cb1030a2bcc3b3826d169605fc0c9883d0fa6209c40381e9010e0cdc1db81b11b820354b32411f82e606f4017c0dd022a01bc37d82ad005e309c1cb811f0436026a08fc0dd182e1e2406e8c170a46308a017c11500de0a44123811f02fe0784657802f1939078611a8ce9066a326c6458841113a08ec64c411f822a01bc13d817f046a037414986fb05f631b408f8a59065a375c71f8813058e0b643b687f3055606d41d188311066207c3f1836506c207843658d2a823f0454037829118c614ec0bf811f032a3192156c0dd15ae037413f81b5022a01bc37d8ac515e209ec19a8839105a091c6fa8dd71c7e0b1c16c876d07460aae19b888901462f5a123c27b17da1bec32b84d1053a17cc4d741bd81ba06f4123827f84722b5a123c0dd037a069419c81b500de0bec123827f15ae29bc36f8a73066a541c3f28211108220e413687510e1221bc416947f074629941638b7f08e64a3442e41a5816e069213fc1b501ba06f4123833900de0bec08b827f108220e44ef886f105a08441d1948d074e0b1c5bf874f0ea24dcc1b8826d251a0aac19583488557324442e847284ff03740de827f108a0cd4655427f81ba2b5a123c33901ba2094411882f10720e9c3a483e315ad06f619c81b5022a0a4c11a817f0326277c1238825037a20bc08f8753074d091e539837318da1d2cb0e41bd867206d441488250fc6207441781e10d9e0d8456083a2834b0ce40da806f15ae2bbc11c8b4b107a20e4413882d07460e9c163874f1bae09b41b84173873e0f2406ec11500de23241dc80dd016e0f0c58183c102e606946588cb31852543c65641a5878605cc58181a518260c7462741a5878606f40d28c26837b))))) (q (q (q (ReplayFast.packedGroup 6 0x47fa209c25528d50b56a7a8e650cf214420cdc48f18b60b548c140d38336034a201c2f71b810fd6a5f882a87b7224c327964e87af02cc2cc86f286870a941a143d1805e3fc21e6c043007a012475543c5955e3b621dbc16b1d7e0a5476043a989121a521c1c05b05f10dee26b805e83c302dc0f042cb89421954053c0b706f5012e0178b6116b2012c58782cb016e283c54a8091047a4ec43e9883d1a922d24053865509420dee00188ce85972d840258b0f16be2d641658a0f138a2a52165cb5f16c22d6436e804b161e38e467f88df10860b2c5a488dd113a2a540548b5d243a123c72d810925250b2e01788711529012e5ac8b61005e012c5a48b5d05962d7c27a8a948597012c5a48b6116b21b745ae8a7b005e35dc3c483e7107a236437c85d51506123c360931f0a32181c5b1863b0595012e1bd83c316c602dc5ac8b61152a1b745ae804b141a483472d437b96b22d8454a86dd141e08f41bd8b5f0f2a17dc1e18b5d16c628342ad8003003d0dee5b08a95047a2d6436e8b5d092e28341e18b62857b0bb49cb416782ce55c210dd3570b3a1e4410d88b080eb00b415e4073a01a01d4039419f805631ec0cf8329849e0722177ced70da90a6e62986f8828700ec56140e5930e0392095c1430256298a130d32d04c1041e0838b4e84c3360c49b825f941e07460e88a6a80e701cc03b41f38652125c3c380910c9653020b5c2a105363f2a09fd209125904b692d8d2c82532c8422940e1827e0edc35993eb04c207cc070813d02d6067487040e18e760edc09f83c703e60bc405b80e1065a0dec1c286eb1c522f3c05492a329ba129a070c73b027e1ccc1db83c703e60bc426d86d301521acc1308565220604b41bb80e1058211241ce812925410386054876d016e1acc13085d502164a8c21785f5041a0a4c80a80e10c2e29ec1c18938825b02a4b04876d016e0e34115825f254625b4096425f858a368a0f9c4db005e04fc26f8117076e1acc9f587430e761d04130871d08ae07cc12f869b23fe0bbc36983c50752052c1bd832d0aca05ea1e2d1ff1f363e3c7418f80876b180c92e43a983be0f6c87c8abb23090bbe22b8fff1fce3d447f985911575097e1df926883e70efc3a183c709be1d041db871d076a0dec35986d3065a0d54014825f0e8204fc19b86c1078602dc17c8263095a0524247853316e630b41b18821103a227446b854d299a326209fc3b70e761ccc3598261078e0efc1e18355004605ac1d482ef03e61b4c90d8565049e04fa1d4c741077e1d0ca1c849b09b60ea41e3871d078a0be48ff83b5805e0ed47f8913b1f1a452489f817f0e890f163a083bf0936136c1d483c70e860b9401783b51fe205fc0a543b7877e54b21daca95123e3fc21d6c1df1ff10ea61df86b3078e3f621d3c22b05190e96621905c874702dc0158fe4838f1cc439c821b038d0e869488e6e80c74a440314373a5224a6a1b8d29117990d9694887e686934a44af74215a52208521a3d2910f550cd694888a8865f4a44452432d8e761ccc06b432b858a0e84160401f891e007a193c3271a72413a193c049008a3fca192c94709f90c862828377170d04de09b95d8863f4734839835b23210c763e18c68861f16d4858430d8c1a000a184c4a300050b6605980b50a110b5e9a3806f8e7601ba165c69124e90ae61ac835f09390ace6028004855b10bc21d855f19b50aae2ea8004853b37046f3427da27a45248a08f05228e4134337850682d30a0c140870b02d1091e92c8cf8847f2e2c11f800d06b2127211fc35b0a8108ee12b8fff1e2a4624432917f217600fc66e806501660fd4963414d9df2429487e90ff21f63e040a690f6846f0ddc35d406980d21a1a11ac06910c108c60348878844301a441f414780d2051a10dc0690c61083603485ae814301a4050402d80d200b20fac069145107ce03484c283df01a41d641e980d20d1a0b4c06902d1075e0348970839b01a46da41c980d22ac20e3c06918a906fe0348662837b01a423e41a580d2297a0c2c0690f2501de034807682fb01a430a417b80d211a20bcc06909f505ce03489da82e301a4619415580d225ba09ec06917e101fe034807e827701a40be413180d205ea03ec06900f904a603485c8824701a43b0411f80d214f208dc0690fb1045603484f6821701a4227410780d2104a06ec06902e10366034823081af01a40eb40cb80d20722053ca0f16c22d5c2928b5c814b24545d4409b95ae02445d1406f80d2342c39993468097090411a8b5c805f045402585f7013600bc1e380dd15ae31bc636806f014a51fc63193ad14b2267c4cd8c6b0ade191c1de80d8814b012c017811505620acc094404b81360374636802f0096029c05b8003013603740258ad7005e029c08a806f26821a54a39848f1399013e9948c168097037404d804b18de00bc08a806f009e2fb413d8106809f037404d804b18de00bc08a806f0196035c635804f14b20294083cc17077a229c61f40a5814a037404d804b18de267c4cd811500de0a4413d8c6306222b5c32382d701b330fc1e7815518c9035e0378115014a028c06e809b009631bc017848929fa331c63483bd187e229c60b829104f6349c2308ad724d258dcaac87c2819700bc037848f27720b2c06e809b005e01bc24793b914b204ac025811518d616942b78471096d) (q (ReplayFast.packedGroup 6 0xc34278804d026a13340288057005e016401a801b003227e40fb81d109521c546008199020e0944048845288a353d417c83c32ad60c342dd8e64885b012c27982f9058e2c7c8ff86e307860efc186813f073a356c228829308590c36a6e93d4861300bc02b804d00b2014400c8003061a0c240868dc12ad2133422085110dc613ca210c59d125655ac055431580a2108426f831488a70afc5be842d209e44ac8a9845b032d1086215830c862b014402b802f009a006c00c801705f2114c5a78deb069e15cc2bc82e308420c4c18a842b085e0a440b3802902921a54a6e8e7688a7015c017833b08a6014402b802f009a016427082511ab626cc22f802f009a0144215825f80520524092825e88bf13c4017805900ae2c7c01a83c3073a0a4c266842c88a70164028805705f200bc58f804d23fe13841288d5b1eae02d4379842b005111464d98f570a3a13e46348ca919c2312a216c4071886211c8258d6920ad0c1e1148306879b0f3466b8edb006e3d9a03cc57700f100fe6388f67007e3f4220ac6570ca61954719965a875b02dc2ea87dd015d0e9e0178f048217168408585f88693195c32a957c84fb09f43f7424f836a522a107c3591d8506ee247814c82c700bc014406d8b261782014c0290992083c0b181bb00da45dc15b9140841f00a410784cb22f5083e107897282c7058c7fc820f899a00a20b1c16320aa05dc73f84cb0051058e0dd817700b601b48bb802922822aa4263820e805345040dd802922f6136c0b1806d22ee0adc1274163837600a48bd84db02c636a432c4163805245ec26f84db075a3fe2014c02920aa0d2401483a703763c3482a803b02c645dc6d4819682c706ec82a914122a21b042818c430526147c02f80938d064c9a014c6c1037600a4036917701263fe40dd8162805306ec01443a783760e9c20a802989ba13548a08029041f45d47fc820f08a110563fb85ab03763c348a8803d12490e9e3fb85ab03763c3482a803b0b2e0d24203915086931b0426e8e7e82c701b40b1424f89be3fe42d480e9082a10b20ddd1410eb2004c15a843d0cb1058e8bb8127228104ee2d9834880db454478685d50892450409d8ff902c61b046b18bc110a21edc4238877244200f42ea83ef066e36c412790b3000a45cc12a845300ca07640ac93e500da2d1c3cc809701ee08f40dd424fa51236c41b48cdd2165058e8bd84d705e21054228413b8276137c8bd413ba282175402b84cd22e645447868bc1108e21dc224825b0d8213648ba83a708de150c97c88fb2262058c6cc855309e245a486f848102760fa4118824e874f4544786803d2282175402b84cd22e61a7c5e0884710ee213444884d922ea0e9c46881d30a52149c278845f226215f4859800508a64b24a7c445f878e547c69a872288a71eb45e04451885a45d48bd8f95007e1144179917b22ea3e548a88d45109649640bb8d6322f2392c87b88e309c9114602d82b7074e0b94179917721ee45e42c3868c885b3e5401f84cb22e6056426b84db22ea16a47ca915105e645e496c84510096211c87b83c70ac21b548b4939523fd10560bb820f09ae45d21d6c09320aa0d6489880e10061024e8b9917b2282259c0ac84471e1a454402383ef0b420adc21780e922ba3e5492a8067108e02f404943a78e520bcc8bc4383a59230ea1a6d05d06b644da16ac6890a090b4e01b85870dd909f636c86ff0d861df41978dac82b703840ad423b809234f210cc047008a3a42107c3ad1f2905360a6843b0d2a12240a641c9874e00120cdd44d022610520a6c4d50992136c212821900562174206840b297e05341fa82d523fe121416985d9069a3a520a6c219000603c417c8425043203c426d84c909ba1354017843d08761034205819b1cee000ca1381c90552053410786c91f3a459c78b80671005083e73b82a910ba000c107845300560f0c280839718620da40a8823b042e180c13e8c610b4619bc78487fb216109f64ac842c841f012c1e384528393451c8a58ff1229245147828dcf1f1a0724248419b8336000c149885d297e09f410783bf07ea09ac17c427d877a0fd41c1420f8006217412f86e305aa083c0028cdf05f1066e149819a843303c421e81488393077c7d68fa51f061ca430185a281e310f4078407980f2460a0cfc02f22ed03c621d843501e21a5403f800281e300a421d82f1058a01fc21a802909b610eca6e8e770e19031e17894dc81830f0c718407f85e210d417b80b70052136c21d8425046a537403f83c709ba0f4413e937d278d01fe014843b29ba136c11a8435016e03b403f8a9702124a4c6b2407f886a00a421d94dd09b608d4a228425099213540608d87238500a626a843500fe00a421294450992030628985110ece031c983845e80ff10d401484db005a016c21d842509ba13541ce8399078601fc4738d8680ff274c01680b70bca239c54b402985e213742648055005203c421d81c9058200ac0f881f9078201fc1cb83db006500a621d81c9004200a408f80c100aa0fa40cf40c188760724060811f04322b4403b824e87b70ddc481411f823e572c4d64329805e14120e4c3db00aa0724117832883930fa41e081c887b70634114843500b6015426d843b084a08bc95980f1090e26b41bc837d07b5118eb27944d1ced114e538844f9962125c656441585aa) (ReplayFast.packedGroup 6 0x237444e85490a323cf428c8c690b8a4e5418e406f806214cc00080030bee0ce4017842f0b3a1b042ea81e30fba21044cb89c71956227471581d102124ccc28c8f3d24060dba018c0010bee0ce401786c10baa00c4a1386f711be210c38b8ce507ce29aa018c001078617dc19c8441085e2174a5f819f0b3a17bc2ea809900de092c42e94bf033e0f4c36094270dee237444e88d51972132c01584d709be094401883bb032a1b74227823d01ee08540d8842304063124690929920d20cba037c09907a61b04a1386f711ba227442e84cb0056012c26b83af04a200c40ca844f01ee084c10a81b1036e108c650400181fe167400080b70411000607f8001088e10ec220859d0056071c097806f000e2b640ad8927062d082695195ed0b860cb2097c001088e0e9c36085d5005e0264299812f0122026c3ee8bb4825f00bc53787dd14b103fe26b84cb00020ce42238441268e199405b85eb055a270c057964f0132167436085d5074e1bdc04888dd113a00c65338a6b00621b7413095ce806329c45358d830ae9000619e84df00060ce40178447085e10ec22086c10baa0b5c33280b70062270c06a821b0d62135c368839d013203fc2318ad9000251342108641015e152c37b88dd11aa1f2495b820904da345c6c1823d025d0cf6017843b155200c416b4339805e11040144319821a0f4214dc4a905350c5607b943a849f0be41dc83f4825f03dc0974239836a08e40c9833913be0f8c3a4874b28a2093a184c5b706a50bb60ef8ff285973f341528ffc8487090c6c942b385660bd2163c6e50b7e13ba15ec43503c10a7e3ca8a90812f0a7c04b429b90ba058a128cc9b14ce125c64c419f97ee2fe424b8a34825304a4091419b8a3618120bdc2490446040c08281890405044e5848f1281ff03fc034c9270bee10bc156811319b201a492382290f2a1c9c1cd40ff924e17c407f869702fa05ec1d180cf252d03fe04c80b70bee00bc21d84470f2a1e4403d89cf075a1b0402f8f051b9e03fc2a84129869e0a6c0eb40698bee30141634031806217dc80b4031800600c417287cb0032005c2fb93570d621abc03484d7085e0e7411788cf15b20b2cb2d8b270696177a018c00300d24d5c35885f70062199417c84df09ae10bc73e803f0ce60944117819b2b0a012c317817f1fed000e03f8002821b02dc18c817f164501fe054892105e602dc054871100fe0c2408681292a7a0af416282ed033e0bde35a8e3085db123c39e419f821a01fc38880a907720f04179819f0d6a0bdc2e98aac825304a403f8315091e1c4405485a7058a02dc086888505da100c35a8e31049a27640e6412980fe1c4405485a7022e04a218ac0a927b90c2605484a327b901fe0548651086a01fa182c57d002e10ca167c2fb059e486c19643038b7a515c18142f581e21122153cb69054e0a8c77142e1923647fa168c03d00923b520c3c389030d0b1e2fb855e8397005c1f6409d807a0c12046c255011900fe0e5803e80e7027403941438092050a012c02300490aee2c0856a853702dc1a4427f82f2160a12fc25710ad082e01789608203093408041e387ba0f920c3c563034905ae0b592b4828f0e540c3405180a2051a0d4c899112e1f4c95781a90416078a123c8fb003a0bd204cc02f01322bb412f8ad7048e531c98f4247848e0a6c124827f005e097c56b8a8315d90a6e4fe8aef04be2b5c5d38aec84bf097c126827f0782012c576809905a22bca13fcaed048e123c2858cee84bf0ee4566809915e62bb41238923292a0f040254099848e2bbc04c8aab15e217741e18ad7078e012c13f8c8515d1026604c83c3078e012c1238aef15ae1e3401793a110822274576892318f9026608b825f052600bc08680a922923c1404c87b30f7a49e482682f105ca3e3431390ee84bf0f0c56b8247005e2bb41f3883d11b2097c49180a915e200b4360841b15d1097e57683c31cc22b5a123c247078609465768247078202dc4fe824515e6091c02594c7192a225444b882d255e0ee4566880b29e20d74997424795ae2bb43c78247016e27f401783e7108222745419615091e2b9c32a8e9915ae02dc4fe8af315e2567c574424795ae17dc55580b713fa2bb45788931107a23642ea892f005e17ac2f8848904a2339498f82470d82146449e425195e21e44123c29b0dba2ba211ac43500510826017820883ef00bc0a6c435029a00a20e8c5651c55067e05b8d8d046901fe03f8148817f02fc09ac0a9140902fe009829304c604d405480bf033e0aec01793d4833f004c09a80a9017e0a4c01780c59886455a05fd601087210a421f80c5033e074415780be83a300bc8a340bf805e458c8b690fb017e42e209ac135033300bc0c6c443005104d601780a901e21634009829304c6000c0c68327188609948a79159048e1fd2083d05f22b61ea4621403585c2455200ec035003a006400b8188806b136401a4059a2923c1489d913f0c02250a01ac05100ae0c2417c84df062a00bc0268059099a00d422080290292041c1df850107ea0cf442e4107829200a417c810700be21741fa83b929ea1b8c23a4107a28a3c1412f8f8c806b0c2426f802f00ae013402c803500be331c93a961729ba0d5c6dc4035809a0c5409a848f005e016402b84f3099a014418482f9058e137c01a804b085a53d422883c91c7a))) (q (ReplayFast.packedGroup 6 0x21dc70c93e4804f009c073c07f04b6046c0548267022e039c076969f1cba040c082818913d5039e07381178152027c3b2875d014200b408e807f07aa09a435b838502aa1e0c93140e780fe0bc403f809f0eca032402880a9053902960c581651bcd028603f809f0eda1d74064817080ff027c02880a90656032402880270152027c03f86ad01ce1ad405b8bb30d8229ec36b848f176a0e1c9118ea111ba2c340ed8ba4804f027c3b2875d00a202a4247824901da009c6e081a5022d01fe0288a7b00fe10d42d6809f0eda1b5c06480a9091e02dc1ce896d02722ecc5da93cb014237ac19d8ae3141a0292050c05101420c640db413980a203241e4411b80a2132c0548231099a131c1e8821904c1045e0028e3081cf0e74975832a813f027c26b80c9016e01443cb811b0152045cb4f81d301ce01fc21a841f005e452c89f913b22923e342c786be823702a4028823109ae027a08bc09f019214640a8409f81ce032403f8435022e027c017811b027200740c58d090dc645ac8aa91851bc23e5a09cc04b01920264017817d274a050208dc07f2cf202a408d409f827202a404f969f0206067a04fc13d013e01fc0288435015208c40bc802f1b9d027e04f813d0152039c064805100fe10d417c8619043616b41d880c900a202dc3cb84a3041904f604f813901ce0324028807f015202dc2ce85a905f2186410d83c9076247fc0b782c10f2e04f4945416f81ce01fc04f85a905f247fc02880c9079253d42ce839d00fe03240288619086a1ad426983d1021a4f5204fc09f02de15cc06486d482df05bc8ff80d1013e15cc09c80a90192014405b817b0f0600b417196471d1d05ee0b791ff01a2027c0548051046215cc09c80a901ce37040648051086a02dc0bd867d034e24d417187191bce15fc5d993d515c60ab418f41a780a203242e581a727960f220d3c28919ce23ec11f417b827202a40738e5d094a0e3414383ab05c505be04f80e700fe0be402880c9079205bc67694f50cfa04e40548e5d099602a40bd826b0032067e251846082f700b456d416f819205ba04fc13900fe039cb3c80a91b820324028858302f61ac404f91ff06a105ee09c807f01ce59e42c180a91b8203240288435252e47fc1e4871328ea091c272413d88f206fa09cc0e70192014405b813d00fe59e40548dc1019201440bd8e23027105f60648051015205f20bdc07f005e02a46e096790ad215c44878579019201440bd846d02fb08641e4417b813215e46f583bd2d66012c0a0c6e3034d04f63cb817c82730f2408dc17b2d3d039e02880c901da123c08d81390416039a09cc051072d039e06480ed00a20f2409c814101ce03ac0548e7303de04f45138bd7120a153c380411b85e2046c01781b682df1b8c0a8c05108e9046e17880510152123c00082c505ed034e1bc816e819305441e38051073a0a4c1cb802f0236000438e807f086a02a408b84df01a61bac195825b05e210ac55b84570bf6032413095291fe5034e08d832d02a2046c26f8051073a1db406982a9078e0a4c0178435033b09840cf40d382a201441ce83970236000407080a9071e0b0412d80d282a305441e3811b0da60144054848f016e098471883d125a225b20a8c4410e3a01fc21a80a902f20b1208dc4a3078e054408d805114f6123c05b802f1c622dcc7308611057505e6172814482a302a401682930e3a01fc21a802f028a0b949ea4145805e44ec7829149129643ba08dc14500a20f1c03f80b7005e02646348ca90096098443883d11082150c47d87e302364c8c1df8c4b0472308c00e8324828b0144054823081a70674069411b8a320264025817f03ca14ac65041018cc251c2028c02f022e02a421a807f088201440808179077259e408d83c107ee09340a2848f155a0b14172826723fa054421581cd1e0e3abc0e38ef8839b073416c914d11fe458a16cc03707e2019c488966721e107367c796691f2105e68ac8f15231223fc7cd40c9a2b23c548c4916500ce032208dc3eb049a02a40808145020639746e0811b250e014403f848f016e0f0c1e083b9155a00b4690817925d63002080c3c104c202a4050802f02720144126807f086a045c761810100ce4eac7fa41019ffe3b0cb338ff280a311040548293000a04041cc837706fa073409c80512d3e0264025802f05e2111416c820f1da90b66017817f05950736017824d01520514081807f250e37042208005052607342b88c0105ca0f040808567183a0f0c055903f07320ddc04c804b00fe10d408b821f10f605fc16c927b1ffd04062208005052609340548e290d6a1d741788e5d1b824a1c080838b039a159c2b983b9143a09aa16bc00100590aee6548a8318d50ab6052852116450a9e36a82bb0dc5033e69080ab08ba033c04f4261813205fc025421b81ce040c942853e84330924b4f80ed0446080a109c2a729c10826996893283c7489c3f0932e83a30f8441e88d91a3d01d6054800100e9071e059927a82db0fcc0b641b7970e020419d41b19d620b820cfc9d51f9904be0148a3917de23cc52d400b8016037a07fc17f167101be10c8fd080633b241ac8f18800300c400084470882167403783c3049a4f04b0494451a0e137c36a82ef0b024382037c0310002000c2fb8339085e167436085d50a6601bc6368c692cee267437b8e2b03a2) (q (ReplayFast.packedGroup 6 0x626000905f027310bc827800320ba163c828925506ba211c8259221011a09e434e880c80ab06440cf81a5084e10dc02a8938821f0bc400982311f9a01440158191033e03c476a904f0006417482d858700722f04423884924421e7c26b905f06ba412c0d5903102820fe40ec8cdd1cc600a41f483eb07720da433282fb0379014601582f100a2043c26b905e821f08c417880511f9a06440cf810f000a0d740d5904a821f0bc4001805120ba163c0098ed504623f3401c82eb2086180c015819f021e40c40c480ad098e415c09c81590d3e109c4ad905083130bc40098051033e00ac175904304623f340878249098e04e682783ef2062000c82e858f0c06095c82b869f02721fac2df87e88273413c7438ed4821f223c35c405580aa4ecc7d7810f0b3d014617882310056135c0cf801304660a940c48965005b223c282402b805a0144015823101e2004c17880030272082493484e48413295c16a8bb2827303c402f402d80a200ac11880f105e2064402f80610059007600e8138804f009c10440cf804e033a124c01d27b5090600e8250847f007438b4239804e09fa118c01d270108ae00e8550803f007400f4223803a1cda10dc02717ad086600e8d82841b007463e420b803a2cba0f7c01d1345079e00e850c83cb009c32e41db804e35620e7c02712f5073600e83d88393009c55b41c7803a152a057c01d015d071600e964e837f007442e41a9803a39da0d3c027135d069600e92b2833f00748064191803a550a0c2c01d284d00ce0138032830700745114169803a29520b2c0270b05052600e8a34826f0074532412f803a29aa08ec01d14cd044600e8a16821300745054101803a2822076c01d143103ae00e8a1481ab007454440c3803a291a05bc01d151502a600e8a3a80ff0074536407d803a286a03dc01d095101e600e8a5880eb0074538402b805601461dc839c80570074000900d000600ac80b83c907d601441d49341030619d2028c01d053500ae00e82eb201a405c9b98001000602ac1e4828d000a0a7c00e871a804b00ac1e08025005607f427284bf038a009c0fc8c7b00e6044403e87008057009c00e8025005612f417882eb00a201d40e78ced140a116446385f5058101d600e8025005612f426682f12a8600b2028c01d004a00ac25e84cd05e2550c1ce83b9005b0d54194402b803a4e042724025803a000c00084cb05e253d4012900d05d64dcc01680c32c02014480b80ab0055014601394f505820144387873b2ad61b4c368822b0665014616080ab18b20f22016c01d05d64dcca7a900d05e20b7c288869b140a02ac015896b05e900ae00e83a9051a001438d40258996071449b876705d64dcc11784cb09be0094013801d078e00041d482f10d820f0463d807b072e04bc1ed94270582064412887170c260262013c02b003b0074054814901da0354075920d026e04040cf80a9005a009c36986d100fe1cec03a825d0aca05a2013c0eb01aa02dc0cf920d01520b5c01680270006014426b807900fe0f2417586e3027e33b205bc0eb01aa483404c8109016e33046688b7b19d231fa06ac0b700a20474b3b80271cb6026406a8997185a2fa209bc397033d04760cf80a901d60b5c0138165003a4ab41c893912a8204da084c099023a327408e810901d64834025827318d904760258241004e035408e854902fe06a208ec1090152067c075802d0d820b5c00e85210a3a372c20e840f023a327c64b89b50da61b442c184590f9904763c384fe8213067c05480eb05ae009c0b2840f016e014467a802d0d82265c3c384ff034903ae0cf839d003a02a412693bb01d60424013811d003a02a4956824d2526088c1788243030a345a08ec19f004e069c08e83c309ae14c400e80a9255a093408480b7098e136421783cb254e17a49f99445030a00bc0c48938834f007405492ad02120acc01340eb87861b8c0d38519137a009c054801d01d636ac94941a7803a02a412683c32776014405b8e5b0a425362084c109073a067a084c0510152007405b81092525069602880b7194904260848a96833f01fc017802701da0264025817f036e137c1e841918152021c0f38bef0516104452d418fa27643bc570914882df101442380430b160fbc12b8ae10916175c0b740cd80921ca4066418b87de1c920c4c6cd04660d7c0b541838006331c0e4415f87a64adc440866b0bce09e40c194e710020d1c0af87a682fb000ca7e417ba17642f439490b682f346248c58729230505be333815082cb02a400e82f482ab1a8c353832e82a3188c13e4141a0b640c482e904f0cde3a6a096c0b30b22018c2dc40cd825a4b62061c0c3019a0be209cc02f195604e4535413d888e110c1d4413997fe277208ec0530f95046e00182f8822f111c1d4410d85520c12077cf8d2276010c0774105a3064554788803d22c2258c8aa41038862109499c800681df44f48a389632275039e8b28ea3217503261498c42814b03bc17c82dd1cf502860c781910f4d027e90e88971182226446c86c92c4619c439a407580ea0b0203fc2f1004d014600e8162804f02a40a4801d8882027c3b280c900a201fc01381030142039c00e80a4820701fc04f876d0eba03240b88027048e039e01380e70236027c3b680c900a210d41ce813907a24f2c086914b2276450c2729255108e) (ReplayFast.packedGroup 6 0x136405180030c5e0e9c33283d1007200bc0c740c7814618bc0008441003e00bc5e840a38876250203bc4410269007e00f84430752111c00fc025005e007c00e8001155206da00fc02f01e2000c332806902060e9c89d9149228e44f42c888d310921e7c0638d10803b04f400f961705e2007200fc025003b00bc2fb801d00ee000c15e804f003e351c098877b0286078424782930cca10ac0519243019e03cc2f18a83115a22cc0978cad19561e6c2d58dd92b3e548c5e0914c8147078421582bd01460aa406e40a380d200bc09e82bd079a007432b82930006199405182f905b6118405c80d9209e561482940d998863e3c48c914e819f16dc187406b8c06569200ec1e1086a01a400e806b01b209a407c805f0996135c06740d98c5e046a035c01d0bee0c6c0be81e10ca6036441a401d83c210ac001802f003e351c07c806b033e078424786650786013c541812f17ee17dc18d864100d2048c00f8139003a32ac36081d1129e0f7a035c6650bee00bc09e80f902460a4c035805f033e132c1a5810480d7078424786650bee00bc09e80f902460a4c02f819f09be04149d782190266092c0278a8300d504ce07c805f1a4223e41018133055216a41e081ce8267070c001968081b31e4400180d9030103e60f0842b086a00bc06ec5f70526199407740db929a22ea00fc02f00d2007c2fb80030cca462406d82bd22ae035cac1803d1e25036e30180da81af0a4c15a8b7c803f01a42fb801f033200bc0fb85f70006199403480d71f32455c8c48f13006e560c5f280db8c0243ec317916c81af00bc0fb85f7000619943d2915723123c4c5f290fa814b00bc6e7814481370d7c1e8408f81b62f048c4407983ee001a027c09b052601e4047806918c603e463481a502c609144cd899f005e029444a889b0f8e4b2ca1a8037010e0264044843518da035c5f380dd0266013a06ec08f005e267c4cd8c6900f209140d2806918c603e414980a5112a226444d87c7286a4b2c01b8087013202240b1843518da035c5f386570bee0c6c0be881f072e16ec720827b1a4e098c19b836281af21a495b941b0cd630e4059826d02be0dac00340a580f231a40d2953b18d9023e636809918ca06546348079034a31ac3c582450a9a226c3e3889510d2226441388830fa6026c14980dd005e53ec0528c1729aa50ac539879d00ca0b1c314808f02ae50d40b68c86814b026c06e8be700f231a40d2802f0522029204dc09b013201e46348245005e069406b8c6325961f1c44d921d18d9035e6348079174602640348c6b034a026c122802f2922035c44c82110fa6187206ec23f18d601e4634899b133e00bc04c80a18c9203dc1e982452922035c3b987ff01ba22544508089011e4adc97085bd0c0602cc05081b9035611aa050c365068e33740508800835703dc0da81b3060506964f380690415036606c81c8833f13541bd418983fa08c20a1c00310d9008e01181ca81b7000c06d4139800649d209ac003278904cea39813180065042094c00305f9048e0018cc6823f000c56c410f825206f2073c44f00e9026e04d807881c7021c112401f8006007a052c07b005101be17c806f0149037624b945b0265035e24b9462817f11e423f407780061a2a034c4a100d101be0eb830b024501a600180690751014e11d814300dd00b60299516804b00bc01583c1005a00941d484a1005607c40fc813d05e20e741cb811f06ea0734160402581e200ac1e381f1040207f44fc8025085601ec05f84e500ee035cac8818881af145468487670ed612340ed80530a0901de078802b03fa080427281f9180611ec03b80dd02620db406b838103fe062205fc48f00560f1c04c80bf19563984a5940bf8d8202fc64c811d1936398496481f318ca307c1c88bac817f32e430994cd11ba227490e83c118d1009601680f100560f1c10081fd000600a400f81850482026401280bf0d82184c1e0823e817f090436e800309ca12acac894e71d9a038c44092f711aa19bc67f402d81e200ac1e3820103fa1754000802d088200a42728185048202642558cb91c7500b6078800100bd00ae017802b052608c417882eb0322000c01680010bee0ac407883270b3602fc13287f10fee1e6c2d58441085e00a40df846701ce4b648a68ea3215d02fe000800320ba410c7e6905f2062180c09c402d81e200b2028c22d040d00b6017802b04620bc417581910006014417d9373005a0b0405f8e7d05f60bac9b982f100560b0405f802f04620c9c14980030ce604d48218fcd209614bc82992a70ad215e4087871d0daa2f6209ac2f1046200ac149802f058202fc6218672817f08c4178802f064e00ac14982eb032206ac75286850af24a9c31b8c43208614bc829405185e200bc15f8231064e00ac14982eb0322067c0d281ab04120b0409a80bf00a248ac8298d7b20863f3482d904f2062560c1f9852f04ae4d242db8309060205444234209a40e317a0d5c293000602e20d2c02f00560a4c11882f1009619cc6218fcd02fe02620c4c2f10a09043e19380b90ce6310c14c952881730e948ac4051800602fc82e90431d06413a016c2af1729003e59d8b83001e2d12015c02f00a200b411882f101e200ac26b8db680ab02e466e402d80a208c417882eb0322067c001905d20863f34301810f000201540c4802d2061)))) (q (q (ReplayFast.packedGroup 6 0xbcc005404588760124001800b001a417c022918b084a10d421e9167005212e4ab14049a316003421e805b1e2e0a4c1788039086a00a407180030016085c3379477084a459a020c007160e0e0c66a403b889200b6003807a80433fcc7f38591076a100200fc43b0002007c17880570f9600bc1728bd0803f00bc21780030876000400584d9099a00841758081003e3b5482f904f20b2410c394894a8043000c00580290876004417c904f1ec641440d88c0e803f0cec00ac0150eb210f40c484830862000c0058c431f1e455c8a680412ac6063200ac00303120046131800b00221b0400a8eaf09c23e3426e84d91f1e3e5c0668c431f020a5c0b38f74802b137400a801106b6098c186801f000a11140b382f8803f098c0088015061a002c61587f524b21b041318c431ab613646cb8e4b21e2059c160822f048d0056220843b00221b04005859304c600a400a8c2b0fee1efc2d5801f1ace34540e982471ab5007e61587f70b5635147834015800e0a4c21d80110d82098c00a833b17a20eac030846c802b0a4c014839d085e001c12781be8023002c2c982630022137c78b801522b6041c22080290de60f5c05a90ff22e21364266842f0361005678b843b23160d0c11a401189be3e72005c007002a417400884dd22b2012426f918d00163c540098293009a0d348a4846f090613141e391892176110c18480290d92039a00ac00b1e2a1e8c8a4400b80220054271800b002200542d4801f183a452200ac021226e00440058057002a46343509149099a45fc0b084dd011e007c4238c1d05521dbc0a7887707324f8c1b484f1068a0e7c0ee83c307d60fa497181868043002c0089149021a137400fc015000a42ec00582f11f3646248ac8d47003e49ca005c01109be46340108f9b20ba00ec00a80870426462407e80b90fee1efc21a80e5001609d2010c015010e084c07880b8802b110400881890876456401480111f364524094800120ba46341eb87b100be43f2008d14900224624000918d1ffe04a41af905c802301a400a8d4700a217548ac83ef22923ffc78a80392692211c9108011231a0d7c82e8021226e043485d800504aa01941848cdd03b2007ca7c836901ee3e6c0d1807905ce0dc43cc80bb21f900867ff801106ba4632008c0151a8e01448ac8fff2692211c3cd80690baa0fbc8a48f15007200441498b6b0556022c016810d1f36039489b825902ae0082008c6c1002a351c02891591ffe4d2442887b7108e488403483ef1e2a00e46ff807120ba004485d825500ca0c2404e8cdd03b2007c04b878506d21b7c07b8f9b0342068c03c86f505ce1e6446e90fd01760852008d14900e2417400a8d4700a245647ff934900d23c540868559226e3e6c072825902ae01dc00884d7230901de423879b00d200548ac83ef1ffe014478a80390112008605e879921fa10ac0104071802a310c8ac4069802a014478a807120ba01a407e407180e20bc47cd4071802a351c8ac8fff269221443e0807101660b9487e40719ffe014478a803901bd005600a84c922fd00560288f15229201dc0949189084a45941f88cdf217616dc032825509b646342c4805b05263ffc01c8dff02b21a7c19884e700e2104c3cc801504de19343d788ad10b621fc4458d111c5a4f94378870706e501c68a4807709b6463434f80511e2a3ffc03881a3034204a48c4842522ca337c85d80650b12016c14980391bfe02b404687af115a02544458d110de2024405880bb1f360b9c87e409181ea16dc0328255068e0854461880f0cfe374c5b382cd25c1023634f85890f3621dc04688af27ca17ec226846709e211948b7407180a23c548a4807702524624212916507e2337c85d806504aa136c8c6858900b60a4c7ff80391bde1ebc3cd922110ee22bca918cdd08ce0da403c8545015a02448bf869f27ca023403884bb22dd02460288f15084a45948a480770252462402d829319be42ec7ff80391bde1ebc9108cdd06d2136c8c692891d7901e60ac815722fe4a2489b4077a0ba3ffc1af84db231901462238013087a01e403b905d00260a4c7ff88510ff2014203cc2b5229101de8ac8fff008e49548c680012312351c20340698fee16ac5e0915880bf0d340b390ba804302d48b7896922c9007e2db81190242049401b806504aa37fc6a3915907de0d4c4698e9b0ada1e14423922119ba09dc0c994a7118a232c413821529d20574aad401d80420a141714019a96a183a003c13d003200741ce83c30782026402581f7005e0064003801f0cca017c03c80691b0201dc7c980371e1501a600f80691f1d01de0178007003a1994ac28f0b00ee08aa03cc0190002048c0038003033e132c8c2850f0c5901de0178019000e19944a98b3d0a42067c8b5406980be067c26f82ed22a900660fb802f0032001c0018665074e44fc89d8b3d2291006622181f702c60064034811f038e007401781c5015e045c5858079074e17541368099045602443c38137023a19ac40895e080330ea422383a90baa0e9c04c804f005e01a40b1801d038a08ac057809107ce1e3c41e88d92bc20472003c069000e18bc00f811a800f028c00c965b000e01dc0534007803a0e7400340a3800e00749ae951700b6088c1d44007827a028c00e8007082a031c18d80a50b5209ac6908d4e814b028c3178003014a) (q (ReplayFast.packedGroup 6 0x2e1a00fc1a70435006e027809901662a0c3c682ff1931005601784d90036005400184df1b9d005626e801505e2013401b801f000600a40058d47009201e43158147117a16ac05a401f899a0054178804d0006002c00f8f071d5e010ca9486030b8d007e00a8003001610ac00f914d1286180c17290f2803f000c0058037002a0134178801b0856351c02386670cda007c6f18f8d2276450c02c81531782250c22584e7108e21442ff86030f3621dc3e0833521de552c43780d108ce321c48e40478c5622f42d580b52275006e00a804d006e136400f84cd007a10d421580b7122e137c001800b042e0134023801b0b6a027417280b90e521b1c12f90f88173456c5f290fe813b013426f80030016011c10b82f102ee188c04e918722aa3e5c36386c90316182c12c8293000a44cc34192d0816f005426c804d003e00f421a8177013202dc6568cb329ee327a05bc4df00060f1c99183c30ede05d204ec0030016199c33686230006013400580471a8e098c394872122b63e74701918106ce24ec40d817b065e055408685b30316096424e4015809a005401b801f058a5374057809d005210d49ea4015806e136400f81770006137c00a800b044e417c6bd934d009a00f476a84350856413c82882d10802250c2da8067108e214442489530aba17fc30085fd0f361edc3cf866d11a254842ee86ef168e13b42b6832f09d208f4aba4037809a007c05b803720b60054a6e8435018900de05b848f003e3c4c26c91831bf205dc13182f1086a3e648ab80370006137c266800b02f2462c8be92d92a52254c34f8847109a17fc2fe8877116e1da43c283a10d021b74462951f103e0d8205bc01f007a451a05ac40511a63aba04ec0030091025639f8b90810f01341614083809a0e9a039c22901a501563388054809319ec0244055813a560a026c431087a111c026819900260a4c02a8003055e0ad401787d10172035c68988b50ff201cc01f8bc9002a413a039cb2904ca050202ac013052606640268431087a111c0178003038203ba026c44302c6024c05184310886021c0268099005e013c299809517d602c2026c07303ca0f040c8401f888e110400f403d807a01340a68f06809b000c0058029009a19bc2c3803d001e0154149805b05e23e3c06d82e521e101561788003001600a433780af0552053485782d31f1d013601e814d22ad00f6007804d0006002c2c8802905e2015405782a9010600f477490231d5d00f601e8955013b15544ab40839e263e6448990b880ab002c2c880290cde044c7cc82e90eee1bca026c00f05260ffc2248005180a07ac99c4011ab0618ac2aa86c9095d003e001800b0052003c02680111daa413c82d82d125b219bc423884b013a21dc92c903100aa0a4c4bb92c101061b0452b84d9258a4162041c29325821114041828f0ba24024602905f09be3f3426b84cb059e4ce482b8d21073a029418992c30d5621641f4817303d213c4065816507664b8a02ad05b0006002c82792d910921e7c337897500aa173436484df20bd00460088015009a000c0078b29016a310c1498005054a4b0470640b58006002c014866f1e0e0d0c07e8f8f0fea0bac92c926121e10156001800b0cde4b644ba8957108e21242ab85b30b6221dc3cf88730b9a1b243be86f5008a237446a889d09964ce42338417093209142a4819b0e420cbc6aa88591be50046007801522ae35d44b286b301c2004436a404d801e1122008c2d1188601541498682801f136c00180f1009a3b5478b8011001d013600180f1005202d400a8f6320b6049402640b581e202d47b18f9d06be3d4205ac029024a02d482d804d809a01e205ac02900160d0c4b2400f95363b0a003c007001d02ce00382ba8163001c12040af800e2eca056c007047102a60038bde814f001c56440a5800e27e2051c007037d025e00381a8812b001c6164093800e0612048c00702d1023e0038b7a811b001c57f408b800e0442044c00701a9020600380c280ff001c05b407b800e02a203cc00700fd01de0038c0680e3001c596406b800e2dba034c007170501960038b8080c7001c5fc4061800e334a02ac0031652001413287f12442310c1608b7d1e0e0154857405f816601aa02bc35f0089013600180498cde002a023cf170e523c4200dd1670e524582004c5d510aa002417882e50092188499d83cf074e0f4489d8f8d21de018c0a54009800e00243e582b700361dac030810b06aa0fac1df8796801321542ea804510f609c417882e507de16540948457043e101442388511096217c3e09259008e3b0c7f78fe717ca096435086691cbe551ca9580091176190c09081e2808f0d747818ddd025a43b2022c0450006002a022c069066e017c02b804522b601348c5858b001a0bc487f860322b6011c7ce8065016654a4ac185b90e06077ca78921125e101a602f90ff04ae015c022915b009a462c2c5800d008e1274001800b0c060bc47ce8065016654a4ac1833f0b721dfc333818b03be04ea032d15b08123e7202fc2e500af01340228db90eb212e2026c04522b6013482f80c9000e01345c380030016417c282804522b6120c78b8441085e00a48b38051217a1b346a98863092a2eca028c0070125013602480450b42215402680e91f3a3c5c2ea915b1c06003409682e521fd013615b914a8093) (ReplayFast.packedGroup 5 0x3484b2992eb039e007c357808509ae23e41e4402d873a003413382690ede0bc40268293072e000c0058045042e00f4215843505ca115c1b480af07a6003c067802d124a211c42492210f3e0064852930b1eea05bc7ee402d819e3c1c8a690af151e43c41f8825509661ff430186c51145003e8ab8f991ffa3c4c09690fa801b00540268397073a000c005800d0b0e02dc0448293016604fc03d807f0072096400784cb09b6135c215806d011a0204038802d0d562f0403383fb12c605fc42683410c06188c04a8b70816f0c8402682c0805b003403d80711bde1ebc3cd8d9b005902d622a82c910ce191497f40ad85f602b201bc307006d02ce1ba80368047008c01b40af8faa00da054c2fb021d02761898036813751fc01b4097a6e600da048c311006d0036006905a811b00348274089801a3f32040c00d20b101fe006904a80f7003476a4079801a413203bc00d206101c6006905080db003482b4051847a01c2018c08d0bba2c02006c00d002a00c2006c00d00c100c6036800100620a841518076806301b40008051009a098c0188445054a083a036c051009a098c28282a11d89003600a800d005e00c602882630a0a00046ba400d85260034131804d002a014c0cb87f70b5601b4621803080db1634469801500a2098c0178672801b0054001829301e2136c02682632402065c3fa925900a20ae41648505001a19c41ad8f5300da1b24315403180a20134018407780a201340d74075886a00f2028c1f700a101ce07b80fb01bd009e26a84c9081610d420681bb004e06b202bc37700c5014600a805100ae056c000807500e61a0c031407387d201cc1f580e101561acc9f5804d04c60b041c8823704a607d203ac001009a098c09f405780a200040268263058a5374030405180a2009403a405180f201dc03a826318860a4c028807b02d60a8402b407b809a098c1198295040a0eda03cc077005e0134131805704660b2c621407780f6098c03a80770006166c026807f088201e40b18147096901ee03a807b00ff0ddc90483e907d60ee40f6407b80ee098c31b82a1009a0b040304079a1b20d7c7ef4077809a3b241af8f3880eb01d4026826318860f141508b8680eb026c8dc40718af60c52004c0010876049c0044013805e004c01e4063800a018603183c10096018410e8bb680c7013c0578bb1174e060a030c09701810166247812b163501260548060808f0224040807f114e0242021c07501da04044538108806f00dc02783b9008500de01b806280870ff41e0804b17ba010c5fb9495092e0522021c07b00ee0f040389495092e018a01bc149174e2fda014c43b0012))) (q (ReplayFast.packedGroup 4 0xc178803300460014134804d007a10ac00884d7014a3484055804d015a05c423380bf054e00d2008c01b009a000c01e842b00660bc4005800d00460014149809907220aa428b800f019e123c178845707a60ee417283e907d6001c0f380a90c9221ec0fd83ef080e0954184884702a2028407f8020800b01841cc802f002600141bb800b091e09b4018851700220e4a018c0ab2a2e005c429401188ae21ec10f8045080e214442587c124b201cc008864903aa19b42ee880f03de2274028820d0061008e00d80390552026c019804d05ca0244011809d0075001e00380492bf6010201cc01b00660184002804d05ca00de7278097007500ce026802f00e90096034806b00ca186c047401d803a05fc1918042803b012c053401b804a000c0fb800d05f20f0c1e083b907d200e400d804d09ae02ac690805d003a0a4c01f401d80c20e64002824306fa0dfc00e8853044200dc01981150dc5012e0bf8006807f00bc0ce403987d60fa41dc806f0722015a00dc50500361d6405a402d810e018a00fd33903ee00ea00dc03f10ce115402a82c8801b00bc006400f85e201346fc82e5001d003600683c70132013c130804b0036024c67480b0801b000c006807905e20534172814b2676074cae2400d802a0e74006826704d21dbc1788397005a) (q (ReplayFast.packedGroup 3 0x1400683c3058a002c04c82e505e2000c00783d102fe052c00892fb239e022a008c025064607bc075809f00f9003e00680070016026400283b90786053400782830502009a007c01d07a1002e0028007058a0b9404b801e800f001c002800d0786018435a82e500b6545c055801710a600da003c005001a000c1dc8007005e39e40058b87008a09c40a6800f042e0bc4172926901060f447c6913d21de450c22b891700ce16d412b805e800f001403086b505ca025c02d93390075001600683c1001a0f0c019801b05e20134001800d004600141c8809900220ee400e8007205601640234007800e0c8c0f340118036) (ReplayFast.packedGroup 2 0x540178005000600040144003800a0024002800707720f04220842f0056000c17c83f50146058a003c005088e00540034009805e0022003c005073a000c21d800105260adc158842f005e014c2cd808d00ee106420385bf108e48841cb83690031001600a800d07820134002802d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38910 : (runProg 6 (evenMask 217) (s38910,get4 s38910 0) p38910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7094 u88 88),(R u1 Z3 1)⟩,⟨(R u94 Z717 94),(R Z4748 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5495 u107 107) u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6396 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3716,Z7255,(R u65 Z129 65)⟩,⟨Z951,Z4897,Z951,Z951⟩,⟨Z2016,(R (R Z5748 u112 112) u124 124),Z2016,Z2016⟩,⟨Z2884,Z6628,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z320 15),Z3943,(R Z7411 u28 28),(R u15 Z320 15)⟩,⟨Z1142,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1142,Z1142⟩,⟨Z2314,Z5978,Z2314,Z2314⟩,⟨(R u63 Z3127 63),Z6791,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4446 u107 107),(R Z7556 u88 88),(R u26 Z473 26)⟩,⟨Z1377,(R Z5190 u124 124),Z1377,Z1377⟩,⟨(R u113 Z2538 113),Z6182,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z6932 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3569,Z7145,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4773,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u107 107),(R (R Z5620 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2753,Z6448,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z177 100),Z3764,Z7291,(R u100 Z177 100)⟩,⟨Z982,(R (R Z4919 u76 76) u124 124),Z982,Z982⟩,⟨(R u100 Z2062 100),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z364,Z4046,Z7484,Z364⟩,⟨Z1191,Z5090,Z1191,Z1191⟩,⟨Z2364,Z6022,Z2364,Z2364⟩,⟨Z3185,(R Z6819 u28 28),Z3185,Z3185⟩⟩,⟨⟨Z567,(R (R Z4520 u38 38) u102 102),Z7615,Z567⟩,⟨Z1467,Z5255,Z1467,Z1467⟩,⟨(R u113 Z2571 113),Z6226,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3321,Z6970,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7187,(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z4827,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5660,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2806,Z6536,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7325,(R u65 Z221 65)⟩,⟨(R Z1019 u88 88),(R (R Z4964 u76 76) u124 124),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u106 Z2119 106),(R (R Z5857 u107 107) u112 112),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2965,Z6732,Z2965,Z2965⟩⟩,⟨⟨Z394,(R (R Z4114 u76 76) u124 124),(R (R Z7505 u28 28) u88 88),Z394⟩,⟨Z1251,(R (R Z5129 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2468,Z6090,Z2468,Z2468⟩,⟨(R u94 Z3221 94),Z6868,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z7660 u28 28),(R u79 Z645 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5304,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2621 113),Z6288,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7021,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R Z7215 u28 28),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4857 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),Z5706,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z6578,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3866,Z7379,(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),(R Z5009 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2181 106),Z5915,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3030 63),Z6761,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u112 112),(R Z7535 u88 88),(R u1 Z426 1)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R Z5163 u38 38) u102 102) u124 124),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2520 49),Z6130,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3251 127),Z6902,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4706,Z7763,(R Z692 u30 30)⟩,⟨(R (R Z1628 u28 28) u30 30),Z5451,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨Z2669,(R Z6352 u88 88),Z2669,Z2669⟩,⟨Z3455,Z7061,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z7100,(R u1 Z7 1)⟩,⟨(R u15 Z728 15),Z4755,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5504 u112 112) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6402 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z146,Z3724,Z7263,Z146⟩,⟨Z964,(R Z4901 u124 124),Z964,Z964⟩,⟨Z2027,(R Z5752 u124 124),Z2027,Z2027⟩,⟨Z2896,Z6640,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),Z3982,(R Z7426 u28 28),(R u79 Z335 79)⟩,⟨Z1168,(R (R Z5056 u76 76) u124 124),Z1168,Z1168⟩,⟨Z2330,Z5990,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R Z6797 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4462 u124 124),(R Z7564 u88 88),(R u106 Z503 106)⟩,⟨Z1389,Z5210,Z1389,Z1389⟩,⟨(R u49 Z2543 49),Z6194,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z6944,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z7157,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4780 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),(R (R Z5624 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6460 u28 28),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u100 Z186 100),Z3773,Z7304,(R u100 Z186 100)⟩,⟨Z998,(R Z4926 u76 76),Z998,Z998⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2930 49),Z6713,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z369,(R Z4076 u76 76),(R (R Z7489 u28 28) u88 88),Z369⟩,⟨Z1201,Z5097,Z1201,Z1201⟩,⟨(R (R Z2374 u38 38) u42 42),Z6034,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,(R Z6825 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4538 u112 112),Z7630,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1471 u30 30),Z5267,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2576 113),Z6236,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3326,(R Z6978 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7195,(R u1 Z45 1)⟩,⟨(R u79 Z786 79),(R Z4836 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1867 100),(R (R Z5675 u38 38) u102 102),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u63 Z2815 63),Z6544,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7335 u28 28),(R u65 Z232 65)⟩,⟨Z1037,(R Z4988 u76 76),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5864 u112 112) u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u26 Z2978 26),Z6738,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4119 u76 76),(R (R Z7510 u28 28) u88 88),(R Z402 u88 88)⟩,⟨Z1274,(R (R Z5139 u38 38) u102 102),Z1274,Z1274⟩,⟨(R Z2477 u44 44),Z6098,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),Z6881,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z7672 u28 28),(R u79 Z657 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5310 u124 124),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2632 113),Z6310,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7036,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,Z7224,(R u1 Z100 1)⟩,⟨(R u86 Z903 86),(R (R Z4871 u38 38) u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1978,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1978,Z1978⟩,⟨Z2862,Z6590,Z2862,Z2862⟩⟩,⟨⟨(R u86 Z281 86),Z3875,Z7395,(R u86 Z281 86)⟩,⟨(R u86 Z1109 86),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2204,Z5938,Z2204,Z2204⟩,⟨(R u127 Z3057 127),(R Z6765 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R Z7539 u88 88),(R u65 Z441 65)⟩,⟨Z1341,Z5171,Z1341,Z1341⟩,⟨(R u113 Z2526 113),Z6144,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6909,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4718 u112 112),Z7767,(R Z696 u30 30)⟩,⟨(R u94 Z1644 94),(R Z5458 u107 107),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2673 u36 36),(R Z6362 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3463,Z7075,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R Z7111 u28 28),(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R Z4762 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,(R Z5508 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z158,Z3746,Z7272,Z158⟩,⟨Z969,(R Z4906 u76 76),Z969,Z969⟩,⟨Z2038,(R (R Z5793 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2906,Z6664,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4014 u38 38) u102 102),Z7445,(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z5065,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2343,Z5998,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6802 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4480 u38 38) u102 102),(R Z7574 u28 28),(R u15 Z517 15)⟩,⟨Z1425,Z5219,Z1425,Z1425⟩,⟨(R u49 Z2547 49),Z6202,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R Z6950 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7174 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z4800,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5642 u107 107),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2781,(R Z6472 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z199 1),Z3795,(R Z7311 u88 88),(R u1 Z199 1)⟩,⟨Z1005,(R Z4936 u76 76),Z1005,Z1005⟩,⟨Z2099,(R (R Z5815 u38 38) u102 102),Z2099,Z2099⟩,⟨(R u113 Z2946 113),Z6718,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z375,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7494 u88 88),Z375⟩,⟨(R Z1205 u22 22),Z5101,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6048 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3208,Z6841,Z3208,Z3208⟩⟩,⟨⟨Z618,(R (R Z4590 u38 38) u102 102),(R Z7645 u28 28),Z618⟩,⟨(R u94 Z1482 94),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2595 49),(R Z6248 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7206 u88 88),(R u65 Z66 65)⟩,⟨Z811,(R Z4843 u107 107),Z811,Z811⟩,⟨(R Z1892 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),Z6558,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R Z7342 u28 28),(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),(R Z4999 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2170 106),(R (R Z5869 u112 112) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2997 106),Z6747,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4146,(R Z7524 u88 88),Z406⟩,⟨(R Z1283 u90 90),Z5145,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2510 49),Z6108,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R Z6887 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R Z4634 u112 112),(R Z7687 u28 28),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5437 u107 107),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6328,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,Z7043,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7231 u28 28),(R u1 Z104 1)⟩,⟨Z923,(R (R Z4875 u38 38) u102 102),Z923,Z923⟩,⟨Z1990,(R Z5730 u124 124),Z1990,Z1990⟩,⟨Z2872,Z6600,Z2872,Z2872⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R Z7401 u88 88),(R Z295 u102 102)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨Z3082,Z6775,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4218 u38 38) u102 102),(R Z7545 u88 88),(R u65 Z450 65)⟩,⟨(R Z1363 u28 28),(R (R Z5181 u107 107) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2530 113),Z6164,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6914,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4733 u76 76),Z7796,(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2685 100),(R Z6376 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3488,(R (R Z7083 u28 28) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7130,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R Z4766 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),Z5605,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3760,Z7277,(R Z166 u36 36)⟩,⟨Z974,(R (R Z4915 u76 76) u107 107),Z974,Z974⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),Z6696,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z354,Z4030,Z7464,Z354⟩,⟨Z1187,Z5070,Z1187,Z1187⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6808,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4510,Z7595,(R u15 Z531 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5243 u112 112),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2551 49),Z6218,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R Z6956 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7180,(R u1 Z37 1)⟩,⟨(R u15 Z761 15),(R Z4809 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1857 100),(R Z5650 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u86 Z2792 86),(R Z6488 u28 28),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z207 1),Z3810,(R Z7317 u88 88),(R u1 Z207 1)⟩,⟨Z1012,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1012,Z1012⟩,⟨(R Z2107 u42 42),Z5829,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2955 113),Z6728,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z383,(R (R Z4100 u76 76) u107 107),(R Z7500 u88 88),Z383⟩,⟨(R u26 Z1236 26),(R Z5123 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6064,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z6847,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4602 u38 38) u102 102),(R Z7651 u28 28),(R u15 Z630 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5288 u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2606 49),Z6268,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3372,Z6999,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7211 u88 88),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4850 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z5702 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6566,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3860,Z7361,Z258⟩,⟨(R u86 Z1052 86),(R Z5004 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5886,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6752 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4166 u107 107),(R Z7529 u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2516 49),(R Z6116 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3247 63),Z6894,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z680,(R (R Z4678 u107 107) u112 112),Z7751,Z680⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5442,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z6344,Z2656,Z2656⟩,⟨Z3445,Z7051,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,(R Z7237 u28 28),(R u65 Z118 65)⟩,⟨Z941,(R (R Z4890 u107 107) u112 112),Z941,Z941⟩,⟨Z2006,(R Z5742 u107 107),Z2006,Z2006⟩,⟨Z2877,Z6616,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R Z7407 u88 88),(R u15 Z309 15)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z5047 u76 76) u112 112),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2303,Z5968,Z2303,Z2303⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6779 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z460,(R (R Z4334 u38 38) u102 102),(R Z7550 u88 88),Z460⟩,⟨Z1370,Z5186,Z1370,Z1370⟩,⟨(R u113 Z2534 113),Z6176,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6922,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4739 u76 76),Z7849,(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5478 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u124 124),(R Z6389 u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3496,(R Z7088 u88 88),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7095 u28 28),(R u1 Z4 1)⟩,⟨Z719,(R (R Z4749 u76 76) u124 124),Z719,Z719⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5496 u107 107),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6397 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3719,Z7256,(R u65 Z130 65)⟩,⟨Z952,(R Z4898 u112 112),Z952,Z952⟩,⟨Z2019,(R Z5749 u112 112),Z2019,Z2019⟩,⟨Z2886,Z6630,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),(R Z3959 u112 112),Z7416,(R u79 Z328 79)⟩,⟨Z1153,(R (R Z5053 u76 76) u112 112),Z1153,Z1153⟩,⟨Z2318,Z5980,Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z6793 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4454 u112 112),(R Z7561 u88 88),(R u26 Z476 26)⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨(R u113 Z2540 113),Z6184,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R Z6934 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,Z7154,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4775 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1845 100),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2755,(R Z6454 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z179,Z3765,Z7292,Z179⟩,⟨Z983,(R Z4920 u76 76),Z983,Z983⟩,⟨(R u100 Z2063 100),(R (R Z5808 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2926 49),Z6708,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z365,(R Z4050 u76 76),Z7485,Z365⟩,⟨Z1192,Z5091,Z1192,Z1192⟩,⟨(R (R Z2369 u38 38) u42 42),Z6024,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3188,(R Z6820 u28 28),Z3188,Z3188⟩⟩,⟨⟨Z576,Z4522,Z7617,Z576⟩,⟨(R Z1468 u30 30),(R (R Z5259 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2572 113),Z6228,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,(R Z6972 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7188 u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R Z4829 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5661 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2808 63),Z6538,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3826,Z7331,(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),(R Z4965 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2128,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2128,Z2128⟩,⟨Z2966,(R Z6734 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z397,(R (R Z4116 u76 76) u124 124),(R (R Z7506 u28 28) u88 88),Z397⟩,⟨Z1254,(R Z5134 u112 112),Z1254,Z1254⟩,⟨Z2469,Z6092,Z2469,Z2469⟩,⟨(R u94 Z3222 94),Z6878,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4610 u38 38) u102 102),(R Z7669 u28 28),(R u79 Z646 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5307 u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2622 113),Z6292,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7031,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,Z7217,(R u1 Z90 1)⟩,⟨Z864,Z4858,Z864,Z864⟩,⟨(R Z1922 u102 102),(R (R Z5717 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z6580,Z2855,Z2855⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3868,Z7380,(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,(R (R Z5010 u76 76) u124 124),Z1075,Z1075⟩,⟨(R u106 Z2182 106),Z5918,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3031 63),Z6762,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4178,(R Z7536 u88 88),(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R Z5164 u38 38) u102 102),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2522 49),Z6132,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3252 127),(R Z6903 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,(R Z4710 u112 112),Z7764,Z693⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5452 u124 124),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2670 u36 36),(R (R Z6353 u28 28) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,Z7066,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,Z7104,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),Z4756,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5505 u112 112),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2724,(R Z6403 u28 28),Z2724,Z2724⟩⟩,⟨⟨Z147,Z3733,Z7264,Z147⟩,⟨Z965,Z4902,Z965,Z965⟩,⟨Z2028,(R (R (R Z5790 u38 38) u102 102) u107 107),Z2028,Z2028⟩,⟨Z2897,Z6644,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R Z7427 u28 28),(R u79 Z340 79)⟩,⟨Z1171,Z5058,Z1171,Z1171⟩,⟨Z2338,Z5992,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6798 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4464 u124 124),(R Z7565 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨(R u49 Z2544 49),Z6196,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z6946 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7170,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4781,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5639 u107 107) u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6462 u28 28),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z188 u76 76),Z3774,(R Z7307 u88 88),(R Z188 u76 76)⟩,⟨Z999,(R (R (R Z4928 u38 38) u76 76) u102 102),Z999,Z999⟩,⟨Z2083,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6714,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z372,(R Z4078 u76 76),(R Z7491 u88 88),Z372⟩,⟨Z1202,(R Z5098 u112 112),Z1202,Z1202⟩,⟨(R u106 Z2380 106),Z6036,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3199 u30 30),(R Z6826 u28 28),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4542,Z7631,(R (R Z589 u28 28) u44 44)⟩,⟨(R u94 Z1478 94),(R (R Z5277 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2577 113),(R Z6240 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3327,(R Z6979 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7202 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z787 79),Z4837,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6546,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7336 u28 28),(R u65 Z233 65)⟩,⟨Z1038,(R Z4990 u76 76),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5865 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u26 Z2980 26),Z6744,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4120 u76 76),(R (R Z7511 u28 28) u88 88),(R Z403 u88 88)⟩,⟨Z1277,(R Z5142 u107 107),Z1277,Z1277⟩,⟨Z2478,Z6100,Z2478,Z2478⟩,⟨(R u63 Z3233 63),Z6882,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4617 u38 38) u102 102),(R Z7682 u28 28),(R u79 Z658 79)⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6312,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7037,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,Z7225,(R u1 Z101 1)⟩,⟨(R Z914 u90 90),(R (R (R Z4872 u38 38) u102 102) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1980,(R (R Z5722 u38 38) u102 102),Z1980,Z1980⟩,⟨Z2865,Z6592,Z2865,Z2865⟩⟩,⟨⟨(R u86 Z285 86),Z3876,Z7397,(R u86 Z285 86)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2210 u44 44),Z5942,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6767 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R Z7542 u88 88),(R u65 Z446 65)⟩,⟨Z1356,(R Z5178 u107 107),Z1356,Z1356⟩,⟨(R u113 Z2527 113),Z6148,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6910,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4722 u124 124),Z7768,(R Z697 u30 30)⟩,⟨(R u94 Z1645 94),(R Z5460 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u100 Z2679 100),(R Z6364 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3464,Z7080,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R Z7115 u28 28),(R u1 Z15 1)⟩,⟨(R u15 Z737 15),Z4763,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,(R (R Z5589 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3756,Z7274,(R Z163 u36 36)⟩,⟨Z970,(R Z4910 u76 76),Z970,Z970⟩,⟨Z2039,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2039,Z2039⟩,⟨(R Z2907 u88 88),Z6668,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4016 u38 38) u102 102),Z7446,(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R Z5067 u107 107),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z6803 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4498 u112 112),(R Z7577 u28 28),(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5220 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),Z6204,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),(R Z6951 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7175,(R u65 Z34 65)⟩,⟨Z758,Z4802,Z758,Z758⟩,⟨(R u100 Z1854 100),(R Z5647 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2783 86),(R Z6480 u28 28),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R Z7313 u88 88),(R u1 Z200 1)⟩,⟨Z1006,(R Z4953 u76 76),Z1006,Z1006⟩,⟨Z2102,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2102,Z2102⟩,⟨(R u113 Z2947 113),(R Z6719 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z377,(R Z4090 u76 76),(R Z7497 u88 88),Z377⟩,⟨(R Z1206 u22 22),Z5116,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2401,(R Z6054 u28 28),Z2401,Z2401⟩,⟨(R u94 Z3210 94),Z6844,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4592 u38 38) u102 102),(R Z7648 u28 28),(R u15 Z619 15)⟩,⟨(R u94 Z1483 94),(R (R Z5282 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2596 49),Z6256,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3353,Z6993,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7207 u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4845 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5694 u107 107) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),Z6560,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3854,Z7355,Z244⟩,⟨(R Z1046 u22 22),(R (R Z5000 u76 76) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2172 106),(R Z5870 u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3008 106),Z6748,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4154 u38 38) u102 102),(R Z7525 u88 88),(R u1 Z408 1)⟩,⟨(R Z1285 u90 90),(R Z5146 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2511 49),Z6112,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z6888,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4638,Z7737,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5439 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6336,Z2645,Z2645⟩,⟨Z3434,Z7044,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R Z7234 u28 28),(R u65 Z115 65)⟩,⟨Z924,Z4878,Z924,Z924⟩,⟨Z2001,Z5731,Z2001,Z2001⟩,⟨Z2873,Z6602,Z2873,Z2873⟩⟩,⟨⟨Z300,Z3882,(R Z7402 u88 88),Z300⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2300,Z5960,Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z6776,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4232 u107 107),(R Z7546 u88 88),(R u65 Z452 65)⟩,⟨(R Z1364 u28 28),(R Z5183 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6916,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4734 u76 76),Z7802,(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5473 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R Z6377 u88 88),Z2686,Z2686⟩,⟨Z3489,(R Z7085 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7135,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4767,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R Z5606 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6440,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3761,Z7287,(R Z167 u36 36)⟩,⟨Z976,(R Z4916 u76 76),Z976,Z976⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5804 u38 38) u102 102) u107 107),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2911 u88 88),Z6700,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z356,(R Z4034 u112 112),Z7465,Z356⟩,⟨Z1188,(R Z5071 u124 124),Z1188,Z1188⟩,⟨Z2351,Z6016,Z2351,Z2351⟩,⟨Z3175,Z6814,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4517 u38 38) u102 102),Z7596,(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5244,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2568 113),Z6220,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,(R Z6957 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7181,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z4810,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5651,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u86 Z2794 86),(R Z6490 u28 28),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3813,(R Z7318 u88 88),(R u1 Z211 1)⟩,⟨Z1016,(R Z4958 u76 76),Z1016,Z1016⟩,⟨(R Z2108 u42 42),(R Z5830 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2956 113),Z6729,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z386,(R Z4104 u76 76),(R (R Z7502 u28 28) u88 88),Z386⟩,⟨(R u26 Z1239 26),Z5124,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),Z6865,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4605 u38 38) u102 102) u112 112),(R Z7653 u28 28),(R u15 Z633 15)⟩,⟨(R u94 Z1529 94),Z5289,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2608 49),Z6272,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3373,Z7007,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7212 u88 88),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4853 u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,(R (R Z5703 u112 112) u124 124),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6568,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3861,Z7363,(R Z268 u22 22)⟩,⟨(R u86 Z1053 86),(R (R Z5006 u76 76) u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5887,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3023 63),Z6754,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4168 u107 107),(R Z7530 u88 88),(R u1 Z421 1)⟩,⟨(R u26 Z1297 26),(R (R Z5160 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2517 49),Z6120,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3248 127),Z6899,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,(R Z4682 u107 107),Z7752,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5443,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6348,Z2658,Z2658⟩,⟨Z3451,Z7052,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,Z7250,(R u65 Z126 65)⟩,⟨Z948,(R Z4891 u107 107),Z948,Z948⟩,⟨Z2007,(R Z5743 u112 112),Z2007,Z2007⟩,⟨Z2878,Z6618,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z314 15),Z3903,(R Z7408 u88 88),(R u15 Z314 15)⟩,⟨Z1129,(R (R Z5049 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2304,Z5972,Z2304,Z2304⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6781 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4336 u38 38) u102 102),(R Z7551 u88 88),(R u26 Z462 26)⟩,⟨Z1371,(R Z5187 u112 112),Z1371,Z1371⟩,⟨(R u113 Z2535 113),(R Z6177 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z6923,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z713 94),(R Z4740 u76 76),Z7850,(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6390 u88 88),Z2700,Z2700⟩,⟨Z3498,(R Z7091 u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7097,(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R Z4750 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5499 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),(R Z6398 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z139,Z3721,Z7258,Z139⟩,⟨Z960,(R (R Z4899 u112 112) u124 124),Z960,Z960⟩,⟨Z2024,(R Z5750 u124 124),Z2024,Z2024⟩,⟨Z2888,Z6632,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z331 79),(R Z3974 u76 76),Z7422,(R u79 Z331 79)⟩,⟨Z1154,(R (R Z5054 u76 76) u124 124),Z1154,Z1154⟩,⟨Z2319,(R Z5982 u28 28),Z2319,Z2319⟩,⟨(R u63 Z3136 63),(R (R Z6794 u28 28) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4456 u112 112),(R Z7562 u88 88),(R Z481 u42 42)⟩,⟨Z1382,(R Z5192 u124 124),Z1382,Z1382⟩,⟨Z2541,(R Z6186 u28 28),Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6936,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,Z7155,(R u65 Z26 65)⟩,⟨(R u79 Z749 79),Z4776,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5622 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2764,(R Z6456 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u100 Z180 100),Z3767,(R Z7293 u88 88),(R u100 Z180 100)⟩,⟨Z986,(R Z4922 u76 76),Z986,Z986⟩,⟨Z2066,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2066,Z2066⟩,⟨(R u49 Z2927 49),Z6710,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z366,(R Z4052 u76 76),Z7486,Z366⟩,⟨Z1199,(R (R Z5093 u38 38) u102 102),Z1199,Z1199⟩,⟨(R (R Z2370 u38 38) u42 42),Z6028,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,(R Z6821 u28 28),Z3189,Z3189⟩⟩,⟨⟨(R Z586 u28 28),(R Z4530 u107 107),Z7627,(R Z586 u28 28)⟩,⟨(R Z1469 u30 30),(R Z5264 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2573 113),Z6230,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z6973 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7190 u28 28),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),(R Z4834 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1863 100),(R (R Z5672 u38 38) u102 102),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R Z7333 u28 28),(R u65 Z226 65)⟩,⟨(R Z1022 u88 88),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2135 u107 107),(R (R Z5860 u107 107) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u26 Z2969 26),Z6735,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4117 u76 76),(R (R Z7508 u28 28) u88 88),(R Z400 u88 88)⟩,⟨Z1261,Z5135,Z1261,Z1261⟩,⟨(R Z2475 u44 44),Z6094,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u94 Z3223 94),Z6879,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4612 u38 38) u102 102),(R Z7670 u28 28),(R u79 Z648 79)⟩,⟨(R u94 Z1542 94),(R (R Z5308 u112 112) u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2623 113),(R Z6302 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,Z7033,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,Z7218,(R u1 Z91 1)⟩,⟨(R Z887 u22 22),(R (R Z4868 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1923,(R (R (R Z5719 u38 38) u102 102) u107 107),Z1923,Z1923⟩,⟨Z2859,Z6586,Z2859,Z2859⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3873,Z7382,(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5011 u76 76),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u106 Z2187 106),Z5922,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3035 63),Z6763,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4182 u124 124),(R Z7537 u88 88),(R u65 Z437 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5166 u107 107),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z6904,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4714 u112 112) u124 124),Z7765,(R Z694 u30 30)⟩,⟨(R Z1630 u30 30),Z5453,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2671 u36 36),(R (R Z6354 u28 28) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3458,Z7067,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7105,(R u1 Z9 1)⟩,⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5506 u124 124),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u113 Z2727 113),(R Z6404 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z149,Z3735,Z7265,Z149⟩,⟨Z966,(R Z4903 u124 124),Z966,Z966⟩,⟨Z2029,(R (R Z5791 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2899,Z6652,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R Z7431 u28 28),(R u79 Z341 79)⟩,⟨Z1174,Z5062,Z1174,Z1174⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z6799 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4470,(R Z7566 u88 88),Z512⟩,⟨Z1392,(R (R Z5213 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2545 49),Z6198,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R (R Z6947 u28 28) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7171,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),(R Z4782 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1851 100),(R Z5640 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6466 u28 28),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z194,Z3793,(R (R Z7308 u28 28) u88 88),Z194⟩,⟨Z1000,(R (R Z4933 u76 76) u112 112),Z1000,Z1000⟩,⟨Z2095,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6715,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z373,(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7492 u88 88),Z373⟩,⟨(R Z1203 u22 22),Z5099,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2381 106),Z6040,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3200 u30 30),(R Z6827 u28 28),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4546 u124 124),Z7632,(R (R Z590 u28 28) u44 44)⟩,⟨(R u94 Z1479 94),(R (R (R Z5279 u38 38) u102 102) u107 107),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2593,Z6244,Z2593,Z2593⟩,⟨Z3328,(R Z6980 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R (R Z7203 u28 28) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),Z4838,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R (R Z5677 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2821 63),Z6548,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7340 u28 28),(R u65 Z237 65)⟩,⟨Z1039,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1039,Z1039⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5866 u124 124),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u26 Z2983 26),Z6745,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z404 u88 88),Z4122,(R Z7522 u88 88),(R Z404 u88 88)⟩,⟨Z1280,Z5143,Z1280,Z1280⟩,⟨(R Z2479 u44 44),Z6102,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3235 63),Z6883,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4618 u38 38) u102 102),(R Z7684 u28 28),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6316,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7039 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,Z7226,(R u1 Z102 1)⟩,⟨Z917,(R (R Z4873 u38 38) u102 102),Z917,Z917⟩,⟨Z1983,(R (R (R Z5723 u38 38) u102 102) u124 124),Z1983,Z1983⟩,⟨Z2870,Z6596,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z287 86),Z3879,(R Z7398 u88 88),(R u86 Z287 86)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R Z2212 u44 44),Z5946,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6769,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R Z7543 u88 88),(R u65 Z447 65)⟩,⟨Z1361,(R (R Z5179 u107 107) u112 112),Z1361,Z1361⟩,⟨(R u113 Z2528 113),Z6156,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6911,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4726,Z7792,Z702⟩,⟨(R Z1657 u88 88),Z5461,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,(R Z6368 u88 88),Z2680,Z2680⟩,⟨Z3465,Z7081,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7116 u28 28),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R Z4764 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R Z5592 u107 107),Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3758,Z7275,(R Z164 u36 36)⟩,⟨Z971,(R (R (R Z4912 u38 38) u76 76) u102 102),Z971,Z971⟩,⟨Z2040,(R (R Z5795 u38 38) u102 102),Z2040,Z2040⟩,⟨(R Z2908 u88 88),Z6672,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z349,Z4018,Z7451,Z349⟩,⟨(R Z1180 u88 88),Z5068,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,Z6006,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6804 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4506 u124 124),Z7590,(R u15 Z519 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5221,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2549 49),Z6208,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),(R Z6952 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7176 u28 28),Z35⟩,⟨(R u15 Z759 15),(R (R Z4804 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5648 u112 112) u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u86 Z2788 86),(R Z6482 u28 28),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R Z7314 u88 88),(R u1 Z201 1)⟩,⟨Z1010,(R Z4954 u76 76),Z1010,Z1010⟩,⟨(R Z2104 u42 42),(R (R Z5824 u107 107) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2952 113),Z6721,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z378,(R Z4092 u76 76),(R Z7498 u88 88),Z378⟩,⟨(R Z1208 u22 22),(R (R Z5118 u38 38) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6056 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3212 94),Z6845,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4598 u38 38) u102 102) u107 107),(R Z7649 u28 28),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1491,Z1491⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,Z6994,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7208 u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4846,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5699,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),Z6562,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3858,Z7359,Z247⟩,⟨(R Z1048 u22 22),(R Z5001 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5872 u124 124),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6750 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4156 u38 38) u102 102),(R Z7527 u88 88),(R u1 Z411 1)⟩,⟨(R Z1286 u90 90),Z5147,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2514 49),(R Z6113 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),(R Z6889 u28 28),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,(R Z4642 u124 124),Z7739,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5440,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z6338,Z2647,Z2647⟩,⟨Z3437,Z7046,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R Z7235 u28 28),(R u65 Z116 65)⟩,⟨Z938,Z4880,Z938,Z938⟩,⟨Z2002,(R (R Z5739 u107 107) u112 112),Z2002,Z2002⟩,⟨Z2874,Z6604,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z302 15),Z3883,(R Z7403 u88 88),(R u15 Z302 15)⟩,⟨(R u86 Z1121 86),(R (R Z5032 u76 76) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2301,Z5962,Z2301,Z2301⟩,⟨(R (R Z3094 u28 28) u44 44),Z6777,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z455,Z4242,(R Z7548 u88 88),Z455⟩,⟨(R Z1366 u28 28),Z5184,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2532 113),Z6172,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z6918 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4736 u76 76),Z7829,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5475 u38 38) u102 102) u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2689 100),(R Z6380 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3491,(R Z7086 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7136,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4769,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R (R Z5617 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z173,Z3762,Z7288,Z173⟩,⟨Z977,(R (R Z4917 u76 76) u112 112),Z977,Z977⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2912,Z6702,Z2912,Z2912⟩⟩,⟨⟨Z357,Z4038,Z7466,Z357⟩,⟨Z1189,Z5072,Z1189,Z1189⟩,⟨Z2352,Z6018,Z2352,Z2352⟩,⟨Z3177,Z6815,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4518 u38 38) u102 102),Z7601,(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5249 u38 38) u102 102),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2569 113),Z6222,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z6958 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,Z7184,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R Z4811 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5652 u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u86 Z2797 86),(R Z6492 u28 28),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z212 1),Z3816,(R Z7319 u88 88),(R u1 Z212 1)⟩,⟨(R Z1017 u88 88),(R (R Z4962 u76 76) u112 112),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u106 Z2115 106),(R (R Z5833 u112 112) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2958 113),Z6730,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,(R (R Z4106 u76 76) u112 112),(R (R Z7503 u28 28) u88 88),Z390⟩,⟨(R u26 Z1241 26),Z5126,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6080,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3218 94),Z6866,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4606 u38 38) u102 102) u112 112),(R Z7656 u28 28),(R u15 Z634 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5299 u107 107) u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2609 49),Z6280,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,Z7018,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3661,(R Z7213 u88 88),Z87⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4855 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5704 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6572,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3863,Z7366,(R Z269 u38 38)⟩,⟨(R u86 Z1057 86),(R Z5007 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5890,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3024 63),Z6757,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4170,(R Z7532 u88 88),(R u1 Z423 1)⟩,⟨(R u26 Z1298 26),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2518 49),(R Z6122 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6900,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z686,(R (R Z4688 u107 107) u124 124),Z7753,Z686⟩,⟨Z1606,(R (R Z5445 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2665,(R Z6349 u88 88),Z2665,Z2665⟩,⟨Z3452,(R Z7054 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7253,(R u65 Z127 65)⟩,⟨Z949,(R Z4893 u107 107),Z949,Z949⟩,⟨Z2013,(R Z5745 u124 124),Z2013,Z2013⟩,⟨Z2880,Z6620,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),Z3907,(R Z7409 u88 88),(R u15 Z315 15)⟩,⟨Z1130,(R Z5050 u76 76),Z1130,Z1130⟩,⟨Z2312,(R Z5974 u88 88),Z2312,Z2312⟩,⟨Z3124,Z6785,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z465 26),(R Z4364 u124 124),(R Z7554 u88 88),(R u26 Z465 26)⟩,⟨Z1375,(R (R Z5188 u112 112) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2536 113),(R Z6178 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),Z6929,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7852,(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5480 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6391 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z7092 u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z7098,(R u1 Z6 1)⟩,⟨(R u15 Z727 15),Z4751,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5503 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),(R Z6400 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z141,Z3722,Z7261,Z141⟩,⟨Z961,(R Z4900 u112 112),Z961,Z961⟩,⟨Z2025,Z5751,Z2025,Z2025⟩,⟨Z2891,Z6638,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R Z7424 u28 28),(R u79 Z334 79)⟩,⟨Z1167,(R Z5055 u76 76),Z1167,Z1167⟩,⟨Z2329,(R Z5984 u28 28),Z2329,Z2329⟩,⟨(R u63 Z3138 63),(R Z6796 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4458,(R Z7563 u88 88),(R u106 Z492 106)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R Z6188 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z6938,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7156,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4779,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1847 100),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2774 u38 38),(R Z6458 u28 28),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 Z183 100),Z3769,Z7299,(R u100 Z183 100)⟩,⟨Z989,(R Z4925 u76 76),Z989,Z989⟩,⟨(R u100 Z2075 100),(R (R Z5810 u38 38) u102 102),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u49 Z2929 49),Z6712,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z368,(R Z4070 u76 76),Z7488,Z368⟩,⟨Z1200,(R Z5096 u107 107),Z1200,Z1200⟩,⟨(R (R Z2373 u38 38) u42 42),Z6032,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3191,(R Z6822 u28 28),Z3191,Z3191⟩⟩,⟨⟨(R Z587 u44 44),Z4534,Z7628,(R Z587 u44 44)⟩,⟨(R Z1470 u30 30),Z5265,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2574 113),Z6232,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3325,(R Z6975 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7194,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),Z4835,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5674 u38 38) u102 102) u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2814 63),Z6542,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7334 u28 28),(R u65 Z227 65)⟩,⟨Z1023,(R (R Z4987 u76 76) u112 112),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5863 u112 112),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u26 Z2972 26),(R Z6736 u28 28),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z401,(R Z4118 u76 76),(R (R Z7509 u28 28) u88 88),Z401⟩,⟨Z1273,Z5137,Z1273,Z1273⟩,⟨(R Z2476 u44 44),Z6096,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3224,Z6880,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R Z7671 u28 28),(R u79 Z656 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5309 u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2624 113),(R Z6304 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7034,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,Z7220,(R u1 Z92 1)⟩,⟨(R u86 Z902 86),(R (R (R Z4870 u38 38) u102 102) u107 107),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1977,(R (R Z5720 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2860,Z6588,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z276 86),Z3874,Z7393,(R u86 Z276 86)⟩,⟨(R u86 Z1108 86),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2203,Z5930,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6764,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u124 124),(R Z7538 u88 88),(R u65 Z440 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5168 u112 112),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6907,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4716 u112 112) u124 124),Z7766,(R Z695 u30 30)⟩,⟨(R Z1631 u28 28),(R (R Z5455 u38 38) u102 102),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R Z2672 u36 36),(R (R Z6356 u28 28) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3460,(R Z7068 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3542,Z7106,(R u1 Z10 1)⟩,⟨(R u15 Z734 15),(R (R Z4759 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z152,Z3739,Z7269,Z152⟩,⟨Z967,(R Z4904 u76 76),Z967,Z967⟩,⟨Z2030,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2030,Z2030⟩,⟨Z2902,Z6660,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R Z7433 u28 28),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z6800 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4478 u38 38) u102 102),(R Z7571 u28 28),(R u15 Z513 15)⟩,⟨Z1393,(R Z5218 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2546 49),Z6200,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z6949 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7172,(R u65 Z31 65)⟩,⟨(R u79 Z755 79),Z4783,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5641 u107 107) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6470 u28 28),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R Z7310 u88 88),(R u1 Z195 1)⟩,⟨Z1004,(R Z4934 u76 76),Z1004,Z1004⟩,⟨Z2096,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z6717 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z374,(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7493 u88 88),Z374⟩,⟨(R Z1204 u22 22),(R Z5100 u124 124),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u106 Z2393 106),Z6042,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3201 u30 30),(R Z6828 u28 28),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4550,(R Z7643 u28 28),(R (R Z591 u28 28) u44 44)⟩,⟨(R u94 Z1480 94),(R (R Z5280 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,(R Z6246 u28 28),Z2594,Z2594⟩,⟨Z3351,(R Z6981 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R Z7205 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4840 u38 38) u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1886,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1886,Z1886⟩,⟨(R u63 Z2826 63),Z6556,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R Z7341 u28 28),(R u65 Z238 65)⟩,⟨(R Z1044 u22 22),(R (R Z4998 u76 76) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2169 106),(R Z5868 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2986 u42 42),Z6746,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z405 u88 88),Z4142,(R Z7523 u88 88),(R Z405 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5144 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2509 49),Z6104,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6884,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4620 u38 38) u102 102),(R Z7685 u28 28),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5434 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6320,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R Z7041 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R Z7228 u28 28),(R u1 Z103 1)⟩,⟨Z922,(R (R (R Z4874 u38 38) u102 102) u124 124),Z922,Z922⟩,⟨Z1989,(R (R Z5724 u38 38) u102 102),Z1989,Z1989⟩,⟨Z2871,Z6598,Z2871,Z2871⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R (R Z7399 u28 28) u88 88),(R u86 Z290 86)⟩,⟨(R u86 Z1112 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2214 u44 44),Z5954,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,Z6772,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),Z4210,(R Z7544 u88 88),(R u65 Z449 65)⟩,⟨(R Z1362 u28 28),(R Z5180 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2529 113),Z6160,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6913,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4732 u124 124),Z7793,(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6370 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3467,(R Z7082 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z7117 u28 28),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4765,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R (R Z5599 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6436,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3759,Z7276,(R Z165 u36 36)⟩,⟨Z973,(R Z4913 u76 76),Z973,Z973⟩,⟨Z2050,(R (R (R Z5802 u38 38) u102 102) u107 107),Z2050,Z2050⟩,⟨(R Z2909 u88 88),Z6692,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z353,(R Z4026 u107 107),Z7453,Z353⟩,⟨Z1181,(R Z5069 u112 112),Z1181,Z1181⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6805 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4508 u124 124),Z7593,(R u15 Z525 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5238 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2550 49),Z6212,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6955 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7178,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R Z4807 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1856 100),(R Z5649 u112 112),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2790,(R Z6486 u28 28),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z206 1),Z3803,(R Z7316 u88 88),(R u1 Z206 1)⟩,⟨Z1011,(R Z4955 u76 76),Z1011,Z1011⟩,⟨(R Z2105 u42 42),(R Z5828 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2953 113),Z6727,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z380,(R (R Z4098 u76 76) u107 107),(R Z7499 u88 88),Z380⟩,⟨Z1235,(R Z5121 u107 107),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6062,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3213 94),Z6846,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4600 u38 38) u102 102) u107 107),(R Z7650 u28 28),(R u15 Z622 15)⟩,⟨Z1499,(R (R Z5284 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z6997,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7209 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4847 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5700 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),Z6564,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,Z3859,Z7360,Z249⟩,⟨(R u86 Z1051 86),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5882,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3018,Z6751,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4158,(R Z7528 u88 88),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5157 u38 38) u102 102),Z1287,Z1287⟩,⟨(R u49 Z2515 49),(R Z6114 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6891,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z678,Z4646,Z7750,Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5441 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6340,Z2652,Z2652⟩,⟨Z3439,Z7050,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R Z7236 u28 28),(R u65 Z117 65)⟩,⟨Z940,(R Z4881 u124 124),Z940,Z940⟩,⟨Z2003,(R Z5740 u107 107),Z2003,Z2003⟩,⟨Z2875,Z6608,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R Z7404 u88 88),(R u15 Z308 15)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5035 u76 76),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2302,Z5964,Z2302,Z2302⟩,⟨(R (R Z3095 u28 28) u44 44),Z6778,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z459,Z4250,(R Z7549 u88 88),Z459⟩,⟨Z1369,(R Z5185 u124 124),Z1369,Z1369⟩,⟨(R u113 Z2533 113),Z6174,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R Z6920 u28 28),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4738 u76 76),Z7832,(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2692 100),(R Z6388 u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3495,(R Z7087 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7144,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4772,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5619 u38 38) u102 102) u107 107),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,Z6444,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z174 100),Z3763,Z7290,(R u100 Z174 100)⟩,⟨Z980,(R Z4918 u76 76),Z980,Z980⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5806 u38 38) u102 102) u107 107),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z6704,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z359,(R Z4042 u124 124),Z7473,Z359⟩,⟨Z1190,Z5089,Z1190,Z1190⟩,⟨Z2358,Z6020,Z2358,Z2358⟩,⟨Z3183,Z6817,Z3183,Z3183⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4519 u38 38) u102 102),Z7604,(R (R Z562 u76 76) u107 107)⟩,⟨Z1447,(R Z5254 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2570 113),Z6224,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6967,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7185,(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4812,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1860 100),(R (R Z5654 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2800 u102 102),Z6534,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R Z7320 u28 28),(R u1 Z213 1)⟩,⟨(R Z1018 u88 88),(R Z4963 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u106 Z2116 106),(R Z5835 u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2961,Z6731,Z2961,Z2961⟩⟩,⟨⟨Z392,(R (R Z4108 u76 76) u112 112),(R (R Z7504 u28 28) u88 88),Z392⟩,⟨(R u26 Z1242 26),Z5127,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),Z6867,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z643,(R (R (R Z4607 u38 38) u102 102) u112 112),(R Z7657 u28 28),Z643⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5303 u112 112),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2610 49),Z6284,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z7214 u88 88),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4856,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5705 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6576,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3864,Z7374,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),(R (R Z5008 u76 76) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5914,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3025 63),Z6760,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4174 u112 112),(R Z7533 u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1308 26),(R (R Z5162 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2519 49),(R Z6124 u28 28),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3250 127),Z6901,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R Z4704 u124 124),Z7757,Z689⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5450 u112 112),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2668 u36 36),(R Z6350 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,Z7058,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,Z7254,(R u65 Z128 65)⟩,⟨Z950,(R Z4894 u112 112),Z950,Z950⟩,⟨Z2015,(R Z5747 u112 112),Z2015,Z2015⟩,⟨Z2883,Z6624,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z318 15),Z3931,(R Z7410 u88 88),(R u15 Z318 15)⟩,⟨Z1139,(R (R Z5051 u76 76) u112 112),Z1139,Z1139⟩,⟨Z2313,(R Z5976 u88 88),Z2313,Z2313⟩,⟨(R u63 Z3125 63),Z6790,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4438,(R Z7555 u88 88),(R u26 Z471 26)⟩,⟨Z1376,(R Z5189 u112 112),Z1376,Z1376⟩,⟨(R u113 Z2537 113),(R Z6180 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z6930,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4747 u76 76) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1712,(R Z5484 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2705 49),(R Z6393 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3501,(R Z7093 u88 88),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38910 ok38910)
