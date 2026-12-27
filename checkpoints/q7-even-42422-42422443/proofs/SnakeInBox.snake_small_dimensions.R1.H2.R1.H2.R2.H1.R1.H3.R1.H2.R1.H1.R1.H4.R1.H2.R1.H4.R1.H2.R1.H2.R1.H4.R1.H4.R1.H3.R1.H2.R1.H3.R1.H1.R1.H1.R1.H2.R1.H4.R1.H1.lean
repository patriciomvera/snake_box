import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424553) (lf 882795692287361060) (lf 90117)) (node (lf 4362346513) (lf 963875884313002048) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 1134992876326518812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 107758515617860) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 8707836073776157229098) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 7084252365015470014480) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 1080959575597416494) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946257) (lf 7748461248061741924360) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 878301992559493136) (lf 13154091076) (lf 1187857)) (node (lf 12148056213) (lf 900815587817930776) (lf 12148056213) (lf 12148056213)) (node (lf 1089990970954113218) (lf 8043681241621995257920) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259286072) (lf 9002839847275296391180) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107210772) (lf 117658683621420) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 1117012562409111576) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 1117004865827668044) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 7231952420594004721684) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3359031) (lf 7969939285930133831716) (lf 1597579)) (node (lf 3557138469) (lf 1080973874818842696) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 1080962874132037676) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3514795) (lf 882806687403638840) (lf 9597722763)) (node (lf 16174817425) (lf 7527109330774125920272) (lf 16174817425) (lf 16174817425)) (node (lf 59929625468941) (lf 9150503893848021368884) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 945830694042075144) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 100066497314840) (lf 945866977925791818) (lf 1204243)) (node (lf 135801968418983) (lf 981884780365135896) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133264076821) (lf 9298086860234290741312) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615707) (lf 111060070252556) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 900815593925050414) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671697354908) (lf 1134992876326191132) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 68725718491165) (lf 9298122896727891165262) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 7748524305053594992660) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 101166210285606) (lf 10000343173)) (node (lf 127005338427527) (lf 963883583041880142) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502125705) (lf 918844280247222316) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 9002677715489687502856) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 1098979471933440056) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 7896134284241535614992) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 7379562420672666271798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 6789068428839538032652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 89620667007004) (lf 14093533264) (lf 1220629)) (node (lf 4362543157) (lf 1135012667535654936) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 8043699260418551283784) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 1062926485121892364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813397) (lf 107214463991860) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320480) (lf 7527136358968959959068) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 9298140915524447191126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 118757188632596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 6789203553321033809962) (lf 10134560903)) (node (lf 58827831877675) (lf 1117012567442522202) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 117653516222508) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135039063399366860) (lf 7231889363602151653384) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 918820095354028164) (lf 3441021) (lf 7969903274725300846660) (lf 918820095354028164)) (node (lf 64325255864341) (lf 85767544340504) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 1080963973643927606) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130803) (lf 6789167508031340363788) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 1135014318951071772) (lf 134154512400466) (lf 1677910035)) (node (lf 1116998273120780468) (lf 113255335444504) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 48933972287513) (lf 8855401035659521736776) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056887) (lf 7748380189865518874644) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 878307492936286266) (lf 1319067) (lf 1319067)) (node (lf 97926090784102505085681668) (lf 7600977378459460927516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 76972190040076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 93469494558756) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 9002893903664964468772) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1116999922857476160) (lf 12953329809) (lf 12953329809)) (node (lf 118211393167559) (lf 9298122869240100470812) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 13556768842) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3391835) (lf 134151828045866) (lf 900799099506311300)) (node (lf 1433647) (lf 702640712344371216) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 7600923348458071916596) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723024) (lf 9002839845076273135624) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389073414974177288) (lf 918841536031588368) (lf 134153572876356) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 864790088797028376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929206034056095482002) (lf 7600977398250670227520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775325369) (lf 7969876222341210996748) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 131954482479148) (lf 1269787) (lf 1269787)) (node (lf 12953542837) (lf 783712100156801052) (lf 12953542837) (lf 12953542837)) (node (lf 137453652033690) (lf 9298122895628379537484) (lf 137453652033690) (lf 137453652033690)) (node (lf 1153058960071049406) (lf 828743701471100948) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1089541) (lf 3391803) (lf 118758262374436) (lf 1089541)) (node (lf 98967120789636) (lf 1135017065582231619) (lf 98967120789636) (lf 98967120789636)) (node (lf 48933703852103) (lf 900819985864507436) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3342691) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 131954281660560) (lf 9150449830861283524624) (lf 131954281660560) (lf 131954281660560)) (node (lf 130305886822541) (lf 9150512901047276126260) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 1098953083654373384) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 109964249595928) (lf 7969939306820854759498) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 864793387331960856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 1116998268757901376) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 972854491232206860) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888187405) (lf 927837191689322542) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 8855247889082935050268) (lf 532543) (lf 532543)) (node (lf 778331) (lf 981902372551442516) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 8707773011286746021908) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 107763280150566) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1135020368882270286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 1080973869248479276) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091627) (lf 7453223270889304653832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 118759604551736) (lf 81000834017453136398098436)) (node (lf 8929061901273753084066) (lf 1134986279256752144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130855776895174) (lf 8043645207327418089526) (lf 130855776895174) (lf 130855776895174)) (node (lf 1135043461982863588) (lf 81373255860236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801187861) (lf 878301993364799516) (lf 1062968266563715152) (lf 46732801187861)) (node (lf 8120639541) (lf 963880277192015896) (lf 8120639541) (lf 8120639541)) (node (lf 972895731106496662) (lf 927851480038883400) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020102025499227553884) (lf 9003074034455920082956) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270363) (lf 1135014320561684532) (lf 270363) (lf 270363)) (node (lf 12953526433) (lf 8043645193033766928412) (lf 12953526433) (lf 12953526433)) (node (lf 1876163) (lf 9150666044325327929434) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1098959680724238356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 101166478721066) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 1135043458626453624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314800843) (lf 138546787287084) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 93467615510536) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3359103) (lf 972885277557784644) (lf 5301739535)) (node (lf 12416622771) (lf 1134992876326060056) (lf 12416622771) (lf 12416622771)) (node (lf 12396576851988690042896) (lf 9150666024534118629430) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880279) (lf 7969759128750899150860) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 100066497314860) (lf 129756868477016) (lf 5838921751)) (node (lf 1531963) (lf 1117005965339246616) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 9150566955237920948296) (lf 16711885015) (lf 16711885015)) (node (lf 1007727) (lf 6789167512429386874900) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 107214866645050) (lf 1269911) (lf 1269911)) (node (lf 125907840344261) (lf 8855355975473992138780) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 81370236551188) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 801730898994544676) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 111061680865316) (lf 1335429)) (node (lf 319523) (lf 109956800512035) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 9298239962830412316700) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 14093639762) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960827576452) (lf 3539291) (lf 107764085456946) (lf 109960827576452)) (node (lf 11745452175) (lf 819734300642869264) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 900818887158333492) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753663541484) (lf 107761266884616) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724190736521) (lf 1116999919636250640) (lf 13288210502) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 1080962874132037656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 8855355995265201438784) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956054201) (lf 891789698207891468) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361555) (lf 810743601377476654) (lf 10537361555) (lf 10537361555)) (node (lf 16980074677) (lf 900805692213264412) (lf 16980074677) (lf 16980074677)) (node (lf 68725718605909) (lf 963883575726997582) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 882786896194338836) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 1098968476817260580) (lf 4630585349)) (node (lf 1026919682161262724) (lf 963882483530252364) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1080966172666970156) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 6051198663690790535176) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 909828285167910968) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 8855337954478412857360) (lf 32439284441139) (lf 32439284441139)) (node (lf 129756131049612) (lf 1135006070466052148) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727597867061) (lf 972852292477452296) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 113262784528408) (lf 9002983996548232970314) (lf 12013707411)) (node (lf 3825655861) (lf 900825483422728216) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1098955282677628940) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164982626875818004) (lf 981880387217866798) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581247) (lf 819740899725983772) (lf 1581247) (lf 1581247)) (node (lf 2097368) (lf 1080983764853276756) (lf 2097368) (lf 2097368)) (node (lf 3285391) (lf 9932767252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 111061815083046) (lf 13221798021)) (node (lf 3825524745) (lf 131954482479188) (lf 3825524745) (lf 3825524745)) (node (lf 50033081294923) (lf 112155823800364) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057823949) (lf 90169080578056) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321394720901) (lf 3473785) (lf 129754720993336) (lf 86321394720901)) (node (lf 1482805) (lf 9150566924451595370512) (lf 1482805) (lf 1482805)) (node (lf 1071970524325265550) (lf 7896107283534492270646) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135041812513980596) (lf 7231862344203410636812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626117) (lf 918823944650850332) (lf 15838576720) (lf 99516339626117)) (node (lf 66524816023577) (lf 1135017065582231576) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 9150512912042392404040) (lf 1777753) (lf 1777753)) (node (lf 16980599029) (lf 738671708118220820) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 900827140072210486) (lf 221207) (lf 221207)) (node (lf 680003) (lf 7527172387765978988572) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 105015709261880) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 91270471270436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 8707746001783609655338) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 864770297587499024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 1117024657037197356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 801715505831755784) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3506559) (lf 7969939303522319876164) (lf 11745239183)) (node (lf 16443154611) (lf 109955994976280) (lf 16443154611) (lf 16443154611)) (node (lf 50033618231379) (lf 8855337977568157040698) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 97865930522636) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 107215269134380) (lf 1099008059235991644) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 131948912214040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 9298276015816687157320) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 9002776801278559600660) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 1116994973108994106) (lf 1564815) (lf 1564815)) (node (lf 1026932878649893058) (lf 7896134290838605381660) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 11409285162) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 7305739405685070168100) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 90166128148516) (lf 1335431)) (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 918833285130780716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 778332) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3277149) (lf 1098976173398556722) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 1116971880478507024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 7600977391653600460852) (lf 59928820162573) (lf 59928820162573)) (node (lf 7718199347) (lf 909801896888844296) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940489) (lf 13086588952) (lf 13288308806) (lf 9731940489)) (node (lf 135802102669491) (lf 900819985864507416) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 7896134310629814681664) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 909804095912099852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 12550627475) (lf 12550627475)) (node (lf 16980123805) (lf 963856087935975452) (lf 16980123805) (lf 16980123805)) (node (lf 68725718605853) (lf 1135020364117213262) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 107762072190996) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 93469628776486) (lf 2483200005)) (node (lf 3691307015) (lf 1135019269370642508) (lf 3691307015) (lf 3691307015)) (node (lf 12101460469257547055112) (lf 981890277923356716) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129722466349) (lf 666607517010395144) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143965709) (lf 3482023) (lf 972878680488017976) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 918813494458548240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139655) (lf 9298239976024551850036) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676543674628493180980) (lf 129751499767816) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 131954482479128) (lf 129755928952906) (lf 12013756563)) (node (lf 66524816023607) (lf 963875879145439256) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215052822) (lf 9298276011418640646208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 972854491500707852) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 1135014320159031342) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 9297978754052024352796) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1135039055815114836) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 115458653700116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 118758396592166) (lf 4764803079)) (node (lf 162731479318536) (lf 1080981571400237142) (lf 162731479318536) (lf 162731479318536)) (node (lf 99740291179273090748661770) (lf 1117004865827602476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 91268592222216) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3219847) (lf 108864805060676) (lf 702640716170477700)) (node (lf 64324987412517) (lf 864776894657298456) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 9298059833138968330294) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 90169349013516) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966046916740) (lf 107212853379100) (lf 14093615186) (lf 98966046916740)) (node (lf 136902151184567) (lf 981896874993221656) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 1080973869248577608) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249050861) (lf 8707601874500905631764) (lf 17249050861) (lf 17249050861))) (node (node (lf 778263) (lf 963877534855512118) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 8043681221830785957916) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 74772159913992) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 7305676355290286866468) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677860873) (lf 3293523) (lf 93464663031850) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 79170474541072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 7527172397661583638574) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7231952413996934955016) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 972885277826285636) (lf 11745222791)) (node (lf 16443187381) (lf 131948911886360) (lf 16443187381) (lf 16443187381)) (node (lf 102158438020455122562727954) (lf 7527172407557188288576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515480) (lf 7748461250260765179916) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 31337759285257) (lf 112155286855724) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856947) (lf 1080981565829988376) (lf 16845856947) (lf 16845856947)) (node (lf 104576584825608357357961242) (lf 9298086866831360507980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 7748434233061047418900) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 918839888039215168) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878448541828) (lf 963856087936303132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 101160438980664) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 7969822192339821985828) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 7969876235535350530084) (lf 90119)) (node (lf 10805813393) (lf 963877535526600768) (lf 10805813393) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 8043744272225569259548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 13154115652) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 3490135) (lf 11409260586) (lf 110510650499207)) (node (lf 1351104630041640972) (lf 7379400270195359711248) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132458688581) (lf 1116988373153251374) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 7969822176946659196936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 44531361882121) (lf 878304191582781456) (lf 1062957271447470148) (lf 44531361882121)) (node (lf 16443154597) (lf 918829986595848216) (lf 16443154597) (lf 16443154597)) (node (lf 981902380672499858) (lf 8855337980866691924032) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710125068344) (lf 7453367388276404027404) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054252196339615170568) (lf 119857706909740) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 1117024657037197336) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407790235) (lf 1135019264605585484) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 7453313349478921994260) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3424567) (lf 945846087875969060) (lf 1335443)) (node (lf 3557072901) (lf 1117002671837872200) (lf 3557072901) (lf 3557072901)) (node (lf 44535120453701) (lf 1116991671687872556) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 6051162634893771505672) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3162467) (lf 7748515317645549535288) (lf 10403029131)) (node (lf 12886327440) (lf 7379562399781945344016) (lf 12886327440) (lf 12886327440)) (node (lf 130305886871749) (lf 9298077846437966217268) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 74772965359624) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 107214597963800) (lf 111056849076298) (lf 3422724115)) (node (lf 135801968320663) (lf 1080963973643681816) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 963875879145603136) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615675) (lf 8707773006888699510796) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 900827139535339566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351525532) (lf 7527055294175667142684) (lf 138551351525532) (lf 138551351525532)) (node (lf 12839492372788973043788) (lf 9150566958536455831630) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105593) (lf 108861583835156) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 8707691956389057855526) (lf 11074084997)) (node (lf 819750800901554310) (lf 981897981551394894) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 927851479636181036) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623630434348) (lf 6125057697579801018376) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 81000834017446539126980612) (lf 3309941) (lf 945857082992246840) (lf 81000834017446539126980612)) (node (lf 133603213615283) (lf 963849490866536464) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644899552838074382) (lf 7527136373262611120182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028021) (lf 7231790286609372577804) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 1062964968028782672) (lf 29139004497941)) (node (lf 35737953542169) (lf 918844280247222296) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 8855355999663247949896) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 1098955282677727244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805813389) (lf 963877534721294388) (lf 10805813389) (lf 10805813389)) (node (lf 1581241) (lf 7600923335263932383260) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 9150666042126304673878) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 9002983966861419020308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 9002812842170206535722) (lf 11208302727)) (node (lf 58827831894059) (lf 1135026965952036954) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455051) (lf 119852807913516) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 7453250292487068925960) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 3473789) (lf 909834883042984004) (lf 918820095555379332)) (node (lf 64324987297813) (lf 963856087935844376) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 1135007169977679926) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130791) (lf 7231889365801174908940) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 95668450738220) (lf 9003074072938827055186) (lf 3691192343)) (node (lf 136351858475188) (lf 963883575726948376) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426865689) (lf 9150548940839411433544) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056879) (lf 91269397528596) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 900827140340645946) (lf 1319063) (lf 1319063)) (node (lf 97926681079912863791333380) (lf 918820091528314908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 9396019212) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 9002776810074652622884) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 108862657576996) (lf 1106053)) (node (lf 1319057) (lf 1135014321366990912) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 8855419025868775440412) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 1062960569982378058) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3440987) (lf 828760193340211250) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 7895909104260166680592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458688525) (lf 864790090139303988) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706640) (lf 882780299124572168) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10035389081661512728588) (lf 107212048072720) (lf 111063962566726) (lf 10035389081661512728588)) (node (lf 1499191) (lf 900818886352863256) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 918839882737614912) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283609) (lf 882782498953134092) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959660571) (lf 136350381572140) (lf 3959660571) (lf 3959660571)) (node (lf 12953542813) (lf 810733698323677212) (lf 12953542813) (lf 12953542813)) (node (lf 137453651968154) (lf 9150566957436944203852) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105473) (lf 101165002326036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3440955) (lf 8707836070477622345764) (lf 872488965)) (node (lf 125356406513826) (lf 1135017070347386952) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535120453641) (lf 1080963973643681836) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 630578719991365640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3178861) (lf 9002893914660080746552) (lf 11476885643)) (node (lf 131954281660560) (lf 7527172381168909221904) (lf 131954281660560) (lf 131954281660560)) (node (lf 129756131049668) (lf 981883680853753908) (lf 129756131049668) (lf 129756131049668)) (node (lf 16309182643) (lf 945830694713180168) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 112161125400600) (lf 945866978596896842) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 900822184887795736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 1135012667535818816) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 76971988615180) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 95668451049518) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 9150395794262824747036) (lf 516155) (lf 516155)) (node (lf 778327) (lf 1080981565829988436) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 945837291111841812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 9002893904764476096550) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 117658683621460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 1117002666804314156) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057873101) (lf 738665111048454152) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321394720907) (lf 3408249) (lf 12348784696) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 8043744265628499492880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113813011087502) (lf 8855301946572114755638) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298276040563618513076) (lf 8707529812508821061644) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83418980840614172431630340) (lf 878304192388087836) (lf 753744) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 981894675969933336) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270019068054) (lf 7896134315027861192776) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 6272631656766815633428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270359) (lf 837769597188259894) (lf 270359) (lf 270359)) (node (lf 565315) (lf 8855301932278463594524) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9298239996915272777818) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 129752305074196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 8707691958588081111082) (lf 11208417415)) (node (lf 102816082649227) (lf 702640708586242064) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416439435) (lf 1080981565829988396) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 9002776794681489833992) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3383707) (lf 107758314192964) (lf 5301985295)) (node (lf 101716973740181) (lf 98959536521240) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 7379562422871689527354) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577880247) (lf 93467883945996) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 102265520603180) (lf 134154915053656) (lf 12282159251)) (node (lf 67623924949035) (lf 1135020364117164056) (lf 67623924949035) (lf 67623924949035)) (node (lf 136903762043081) (lf 9298140907827865796680) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007711) (lf 7453250299084138692628) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 963877535123947578) (lf 1269903) (lf 1269903)) (node (lf 112713432342661) (lf 9150503880653881835548) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 9932890132) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 97867541135396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 8707773020082839044132) (lf 1597573)) (node (lf 352291) (lf 109962102210632) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 918829986595848236) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1062964968028889170) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3178845) (lf 9002893911361545863218) (lf 1138699)) (node (lf 16040452267) (lf 900799095143497744) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 8043681235024925491252) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 9002893888271801679880) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 1135014318145765392) (lf 115462009143366) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 1116991671687872536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 9150503900445091135552) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284696) (lf 108861046964236) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361547) (lf 878300895061114926) (lf 10537361547) (lf 10537361547)) (node (lf 16980074653) (lf 918820090991181852) (lf 16980074653) (lf 16980074653)) (node (lf 51133398294557) (lf 981897974504915022) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 129753378816036) (lf 1409392645)) (node (lf 1368103) (lf 981896882039767116) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 900825483422728236) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662957) (lf 6567707497755597504520) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1155085) (lf 3408241) (lf 7969903268128231079992) (lf 1155085)) (node (lf 32439150206995) (lf 9150485859658302554128) (lf 32439150206995) (lf 32439150206995)) (node (lf 1062962225558880396) (lf 8043744285419708792884) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528305913909) (lf 118756383326216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161191059) (lf 13086916632) (lf 13556744266) (lf 14161191059)) (node (lf 31339772813337) (lf 918839882200645656) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106587207) (lf 8855419045659984740416) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 945832893736435724) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164982626875817996) (lf 1080959579020197934) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564859) (lf 7896026204447548293148) (lf 1564859) (lf 1564859)) (node (lf 1769632) (lf 1117012562409111636) (lf 1769632) (lf 1769632)) (node (lf 3293443) (lf 1098959680724140052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 11140726822) (lf 7231862348606289805445)) (node (lf 3825508361) (lf 136352529055828) (lf 3825508361) (lf 3825508361)) (node (lf 50032947060747) (lf 963882476215304236) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104396091597) (lf 9002749773083725561864) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787525) (lf 3506553) (lf 134152767569976) (lf 112709673787525)) (node (lf 31339638579237) (lf 9298140877041540218896) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523156041) (lf 8043681236124437119030) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135043461982748852) (lf 7305649320498383061004) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 16375513168) (lf 810733704834072708)) (node (lf 8120639513) (lf 927853678659469336) (lf 8120639513) (lf 8120639513)) (node (lf 48934106603593) (lf 9298086864632337252424) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599021) (lf 7748371182666264117268) (lf 16980599021) (lf 16980599021))) (node (node (lf 221199) (lf 927848737836482614) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 7600959364060951412764) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 107764958093380) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 6567806592340562624548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3162451) (lf 108863060230186) (lf 1122313)) (node (lf 1053944579064422562) (lf 900799095143333904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 1135039055815114796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 801715506637062152) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3539327) (lf 945863680062013508) (lf 13892722831)) (node (lf 134702322573461) (lf 112155286667288) (lf 134702322573461) (lf 134702322573461)) (node (lf 102158438020456222141603906) (lf 7896125300132025040954) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 7231952416195958210572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 109962102112300) (lf 134156257230956) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 136347495596056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398278219) (lf 927853679062138956) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 6789203541226405904404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 855771900466610318) (lf 1135014320964337722) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 918844288368394372) (lf 8043708243428550230044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 11946156082) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 7453313358275015016484) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3326259) (lf 11006509092) (lf 1597575)) (node (lf 1400995) (lf 981894683016511560) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 927840484519739436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 129749620613212) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3293533) (lf 9002956961756329164850) (lf 5033271307)) (node (lf 12953444497) (lf 1134986279256424464) (lf 12953444497) (lf 12953444497)) (node (lf 59929625468997) (lf 918833285667848244) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896691) (lf 7748542312855034740744) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715085) (lf 95668450738200) (lf 1098987168514932806) (lf 10805715085)) (node (lf 101717107859607) (lf 918834384642424856) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 8043708263219759530048) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315055288) (lf 7748542315054057996300) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698111123) (lf 878304193596047406) (lf 14698111123) (lf 14698111123)) (node (lf 16980025501) (lf 981870486713892892) (lf 16980025501) (lf 16980025501)) (node (lf 68725718556749) (lf 8043744299713359953998) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050865) (lf 8707745989688981749780) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 6789203551122010554406) (lf 4630683653)) (node (lf 56628540137479) (lf 113260637093966) (lf 56628540137479) (lf 56628540137479)) (node (lf 12101460473106039095304) (lf 1080969471201902636) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68726792429613) (lf 7748299118475156291592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217707533) (lf 3506545) (lf 101161244426296) (lf 42334217707533)) (node (lf 92487031319405306755432466) (lf 9150503874056812068880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523139599) (lf 9298276004821570879540) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028083) (lf 134149546344456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 136350381572120) (lf 134153975529546) (lf 14161240211)) (node (lf 3825655833) (lf 981890277923356696) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 7600977402648716738632) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 118756651761676) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 819754099167117364) (lf 10537361557) (lf 10537361557)) (node (lf 1441187619047669792) (lf 7527109337371195686940) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 876647) (lf 1135043453861691476) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 8707809040083765051412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 11140825126) (lf 4764852231)) (node (lf 162731479302152) (lf 1117010368419266646) (lf 162731479302152) (lf 162731479302152)) (node (lf 99740291233316286277107722) (lf 1135019264605519916) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1080994218402152652) (lf 9002758780282980319240) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 9002902928456405270596) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 900805692213133336) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523123217) (lf 918834385179476022) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147479) (lf 8707601870102859120652) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 1062964968028864594) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1080976068271767576) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106505241) (lf 1117002666804412488) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549869) (lf 9002749779680795328532) (lf 16980549869) (lf 16980549869))) (node (node (lf 516111) (lf 1080971125167358006) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 8855337961075482624028) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 74772965220360) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 765702101975515172) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 11409162282) (lf 40133852274697)) (node (lf 24741897609229) (lf 963849490866044944) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 7600959373956556062766) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 7305739390291907379208) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 89619861700624) (lf 118760409858116) (lf 13892706439)) (node (lf 101716973625493) (lf 136347495268376) (lf 101716973625493) (lf 101716973625493)) (node (lf 102158438020456222074355730) (lf 7600959383852160712768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 828739303424589836) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 48929945329673) (lf 112163272884268) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550758555) (lf 1117010363385823256) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357895706) (lf 963882476215369804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 97866467393556) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 918841539252813888) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 981870486714220572) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 101161445752888) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 101166076067876) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3522857) (lf 107763145932836) (lf 155655)) (node (lf 12953329821) (lf 981891934036115520) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 8855401011470265925660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1062957271447494724) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 3539287) (lf 1098971775352143914) (lf 110510650499205)) (node (lf 1351139264859291660) (lf 7526974222785304559632) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59928551710789) (lf 7084369478396991160372) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171728) (lf 828737104401334280) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 44532435656717) (lf 878307490117713936) (lf 1098986069003305028) (lf 44532435656717)) (node (lf 16443154581) (lf 1116988373152940056) (lf 16443154581) (lf 16443154581)) (node (lf 1089988771729391762) (lf 9150485886046581620800) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554777) (lf 882782498147827724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210760) (lf 119859854393388) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 1135039055815114776) (lf 138001260109979) (lf 138001260109979)) (node (lf 137453652033738) (lf 8043744298613848326220) (lf 137453652033738) (lf 137453652033738)) (node (lf 2023615) (lf 828743700665794580) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3506487) (lf 115459727441956) (lf 1597587)) (node (lf 6778429477) (lf 1135017065582231587) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 1135006070465789996) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 6272523563778688778248) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3228003) (lf 882806688208945208) (lf 11476770955)) (node (lf 16107700398) (lf 864770298930003984) (lf 16107700398) (lf 16107700398)) (node (lf 112713566560397) (lf 927840484922605620) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 9127460872) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 102265520603160) (lf 13556645962) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1116992771199516696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 981890277923520576) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 9002920912068589207564) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 918829992434565166) (lf 1286173) (lf 1286173)) (node (lf 138550948823196) (lf 7379508363183486566428) (lf 138550948823196) (lf 138550948823196)) (node (lf 12839352759550854397980) (lf 9298140911126400680014) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249018049) (lf 7748542319452104507412) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 9002839861568947552294) (lf 13221568645)) (node (lf 1035927981531652258) (lf 1080977173353726030) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118760746303684) (lf 109956800512044) (lf 118760746303684) (lf 118760746303684)) (node (lf 110016824868412175078228012) (lf 6567779555349635563528) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136398098442) (lf 3342709) (lf 115461069619256) (lf 81000834017453136398098442)) (node (lf 102816619585683) (lf 981863889644453904) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717255) (lf 7600923349557583544374) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641205941) (lf 7748299120674179547148) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 1098993765584617552) (lf 46731190542357)) (node (lf 66524816023605) (lf 927851479636181016) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 9150503904843137646664) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619436) (lf 129751768203276) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312397) (lf 981891933230809140) (lf 10537312397) (lf 10537312397)) (node (lf 1581217) (lf 864776895999770652) (lf 1581217) (lf 1581217)) (node (lf 1925349) (lf 9298239994716249522262) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 9932865556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 7231952432688632627242) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 1117024662070427760) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 129207314784459) (lf 131948912214060) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 765686708812726280) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3506557) (lf 8707773037675025088580) (lf 1171471)) (node (lf 11363716797751741530132) (lf 1080949679992307736) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 62127843385361) (lf 9298122883533751631926) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130775) (lf 7305676342096147333132) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 98966985670700) (lf 14496268376) (lf 5838675991)) (node (lf 136352328261814) (lf 981897974504865816) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 9298122893429356281928) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056863) (lf 9002758786880050085908) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 918841538850160698) (lf 1319055) (lf 1319055)) (node (lf 97926681115941660810297348) (lf 7896125283639350624284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1062926485121916940) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 6789203550022498926628) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 8707755005684329529380) (lf 1138821)) (node (lf 1581217) (lf 918844288233209928) (lf 1581217) (lf 1581217)) (node (lf 113812943986823) (lf 9150566931048665137180) (lf 113812943986823) (lf 113812943986823)) (node (lf 1108016365720617126) (lf 778320) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 109960357789828) (lf 3473755) (lf 101167015591986) (lf 109960357789828)) (node (lf 11142328850567594819598) (lf 8043483056850111528976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710733) (lf 9150449850652492824628) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 7748515291257270468616) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035389081661512728584) (lf 981891930814890000) (lf 945864778902536262) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 918833285130780696) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610195) (lf 7896125303430559924288) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283577) (lf 107761535320076) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 138549404860460) (lf 6107144219) (lf 6107144219)) (node (lf 16980123835) (lf 819740897712635932) (lf 16980123835) (lf 16980123835)) (node (lf 1126020317460381850) (lf 9150666036628746534988) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 11006607396) (lf 1409359877)) (node (lf 125355399856260) (lf 927853686511222860) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 1116992771199516716) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 630578720796672008) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3244397) (lf 7969885253729721565240) (lf 13624369291)) (node (lf 16107700368) (lf 900799095949033488) (lf 16107700368) (lf 16107700368)) (node (lf 112713499443340) (lf 1080962874132299828) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 115457848393736) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 112163272884248) (lf 9002956974950468698186) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 918836583665713176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 8043744292016778559552) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 9395896332) (lf 16980598971) (lf 16980598971))) (node (node (lf 10477894764999764770828) (lf 107214061338670) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 7084369465202851627036) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1117010363385823316) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 972858889278717972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 108862791794726) (lf 11074183301)) (node (lf 3825524773) (lf 117660831105108) (lf 3825524773) (lf 3825524773)) (node (lf 118760746287240) (lf 1135017065582231596) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104127639757) (lf 7969732104954111623176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 3424633) (lf 1062950674377703480) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 9150548910053085855760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130855776895118) (lf 9150449851752004452406) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135043461982863540) (lf 6567779557548658819084) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 83418980840616371454885892) (lf 878307490923020316) (lf 129749620588624) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 1080973869248479256) (lf 4362543129) (lf 4362543129)) (node (lf 1108004270018969750) (lf 8043708267617806041160) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020102025498824900700) (lf 6789140490831622602772) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 270351) (lf 878304194132918326) (lf 270351) (lf 270351)) (node (lf 581699) (lf 9150449837458353291292) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 9298276025712291807322) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 134150351650836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 9002839863767970807850) (lf 13355901063)) (node (lf 129205167055019) (lf 79167790186512) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768011) (lf 1117010363385823276) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 7231925392399170682888) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3408255) (lf 13153992772) (lf 9731956875)) (node (lf 12148170917) (lf 100059182366744) (lf 12148170917) (lf 12148170917)) (node (lf 12396716465226405969936) (lf 9150449853951027707962) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577781975) (lf 6789203536828359393292) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 107214866432044) (lf 15838576732) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 117653516222488) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711885001) (lf 9150666034429723279432) (lf 16711885001) (lf 16711885001)) (node (lf 974959) (lf 765693306687799316) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 981891933633462330) (lf 1564827) (lf 1564827)) (node (lf 125907571875973) (lf 9298077833243826683932) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 11006631972) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 8707664933691781955620) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 945846087204864036) (lf 1138823)) (node (lf 417827) (lf 109956800512067) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 95663149137964) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 118753631895640) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3195229) (lf 108863597101106) (lf 1006739467)) (node (lf 11745419407) (lf 79170474704912) (lf 11745419407) (lf 11745419407)) (node (lf 59929625501773) (lf 8855337974269622157364) (lf 59929625501773) (lf 59929625501773)) (node (lf 7852679251) (lf 891787499184635912) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 107212852920344) (lf 9002956972751445442630) (lf 9731956873)) (node (lf 101717107957927) (lf 837769590141796376) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 9298077853035035983936) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 8707754992490189996044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 12550643867) (lf 12550643867)) (node (lf 12953493661) (lf 927827290380140572) (lf 12953493661) (lf 12953493661)) (node (lf 68725718605901) (lf 1080977167783460942) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 7969876226739257507860) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 134151425392676) (lf 2483134469)) (node (lf 3691372583) (lf 1080976068271767587) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852041) (lf 918839882200645676) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 6789068426640514777096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740152582155) (lf 3441009) (lf 111063023042616) (lf 24740152582155)) (node (lf 63225878454323) (lf 9298059812248247402512) (lf 63225878454323) (lf 63225878454323)) (node (lf 129756131000460) (lf 9150548929844295155764) (lf 129756131000460) (lf 129756131000460)) (node (lf 68727329169461) (lf 9127559176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 117658683621400) (lf 1062960569982353482) (lf 12013723795)) (node (lf 4362543159) (lf 927847081589604376) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 9150566950839874437184) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250171) (lf 115458116829196) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164980977407000588) (lf 1116988376039227438) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564855) (lf 8855256896282189807644) (lf 1564855) (lf 1564855)) (node (lf 2097312) (lf 1135026961187029076) (lf 2097312) (lf 2097312)) (node (lf 3318163) (lf 7969939277134040809492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 115459861659686) (lf 1006706695)) (node (lf 1333096278577676296) (lf 138551552344148) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 99740291233317385855918146) (lf 981896874993221676) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104127590605) (lf 6567788562548890320904) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 3539321) (lf 9003074058645175894072) (lf 112710479126669)) (node (lf 31339638579221) (lf 85764859985944) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 8855337975369133785142) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 738667310071709708) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 927831143905607708) (lf 972892974407680082) (lf 85771907383428)) (node (lf 106115288719541) (lf 112155823800344) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882133) (lf 963880277192114248) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719085) (lf 738671708923527188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 100066497560630) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 900805693018800156) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1564767) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 6789167521225479897124) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677795335) (lf 3227987) (lf 8707755008982864412714) (lf 1677795335)) (node (lf 1053937981793255562) (lf 918813493921251344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 810743596075876398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 97865662087176) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 10939293740) (lf 115461874925636) (lf 11745222795)) (node (lf 12416622757) (lf 5637505048) (lf 12416622757) (lf 12416622757)) (node (lf 102157552558725185994768402) (lf 1080966172667183162) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 7453313345080875483148) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 109964249595948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824107) (lf 138546787287064) (lf 12550824107) (lf 12550824107)) (node (lf 50033349713947) (lf 7896134317226884448332) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 7231925398996240449556) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 900825489529700416) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8855364982673246896156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1062947375842844722) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 828752496758816804) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1062939679261327396) (lf 1204363)) (node (lf 1466531) (lf 1080973869248479267) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 98961684070444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 15838576735) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3342685) (lf 134152364916786) (lf 2885804043)) (node (lf 16174817455) (lf 9150395787665754980368) (lf 16174817455) (lf 16174817455)) (node (lf 51132458639373) (lf 7896125296833490157620) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 111059801817096) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 98966985670680) (lf 129755660517446) (lf 10805715081)) (node (lf 135802102669479) (lf 927841584031383576) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076869) (lf 8855365002464456196160) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410180837560) (lf 7969903243938975268876) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 12550627467) (lf 12550627467)) (node (lf 105565599989916) (lf 1080949679992438812) (lf 105565599989916) (lf 105565599989916)) (node (lf 51132995575837) (lf 8855401038958056620110) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105597) (lf 9002893894868871446548) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 7231925408891845099558) (lf 4630814725)) (node (lf 100617059360903) (lf 113262784577614) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 1116998268757737516) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 666607517815701512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 3539313) (lf 12348686392) (lf 42334217805837)) (node (lf 102816619602099) (lf 9298077826646756917264) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320629) (lf 9003074032256896827400) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 136352529055768) (lf 9003074068540780544074) (lf 14161436819)) (node (lf 8120639543) (lf 1080969471201902616) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 918844280784126024) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 8707836057283482812428) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361549) (lf 878301994975412276) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320504) (lf 7896044218846057807900) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942183) (lf 8855419057754612645974) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9002956945263654748180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 129753513033766) (lf 4765048839)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 113255335444524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416012) (lf 6567806576947399835656) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 918813498284261508) (lf 3391869) (lf 909834882237677636) (lf 918813498284261508)) (node (lf 31339638464533) (lf 918820090991050776) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 9150503894947532996662) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 9002749775282748817420) (lf 8121147447) (lf 8121147447))) (node (node (lf 98966516703364) (lf 1080971123422527516) (lf 1098993765584699474) (lf 98966516703364)) (node (lf 105565532897460) (lf 1117004865827602456) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426882073) (lf 1135017065582329928) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975724) (lf 6789149498030877360148) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778255) (lf 1116999922186387510) (lf 778255) (lf 778255)) (node (lf 46734412161093) (lf 9150485866255372320796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 74773166784520) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 7748398213060121411620) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899086345) (lf 3359063) (lf 1062942977796210730) (lf 4899086345)) (node (lf 59926403964965) (lf 1116971880478343184) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132727140427) (lf 8855337970971087274030) (lf 51132727140427) (lf 51132727140427)) (node (lf 8855513644349823500462) (lf 7453313342881852227592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 8707836088069808390212) (lf 13892968591)) (node (lf 134702591025317) (lf 138546786959384) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361377491) (lf 900825484228100160) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 101164465455116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84626873552489231146975240) (lf 10939433004) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845856939) (lf 1135024762163740696) (lf 16845856939) (lf 16845856939)) (node (lf 138003407855819) (lf 981896874993287244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 8707664924895688933396) (lf 2056439) (lf 2056439))) (node (node (lf 2214797329) (lf 927848738507571264) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 1080949679992766492) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820014244) (lf 12819300408) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 8707691955289546227748) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3162411) (lf 8707745998485074772004) (lf 155659)) (node (lf 1319069) (lf 1080971125838446656) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 9150548916650155622428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 13288333382) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 3359067) (lf 129753781469226) (lf 79174032212100)) (node (lf 1351139264859242508) (lf 7600761199080276983824) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 42336231399437) (lf 7527136372163099492404) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242064) (lf 101164197019656) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035172900632860393480) (lf 900827137522073616) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 134702322458773) (lf 819754091852234776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089990970752647314) (lf 9298059838636526469184) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554745) (lf 7748515293456293724172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107194376) (lf 131952334995500) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1135043453861691416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410617757850) (lf 9150548943038434689100) (lf 120410617757850) (lf 120410617757850)) (node (lf 1958079) (lf 7748461254658811691028) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1135017068199903304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 864791188308672556) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 6567671468958578475016) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3309923) (lf 107764488110136) (lf 13624254603)) (node (lf 16107552912) (lf 8043645186436697161744) (lf 16107552912) (lf 16107552912)) (node (lf 130305886871693) (lf 7896134304032744914996) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 1062924286098538504) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 107215269134360) (lf 1062960569982255178) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 1135007169977434136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 1080969471202066496) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599027) (lf 945832893065330700) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 918841538044854318) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551351476380) (lf 7527082315773431414812) (lf 138551351476380) (lf 138551351476380)) (node (lf 12839492372788972978204) (lf 9298276019115222040654) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105585) (lf 111060607123476) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7748515307749944885286) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1117005970372755534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 981894675969933356) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623227781164) (lf 6789140484234552836104) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 9002956965054864048184) (lf 81000834017453136196747268)) (node (lf 6863008549520194945170) (lf 1116971880478834704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 113813078204559) (lf 864791189650931766) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664461493) (lf 666609716838957068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801155093) (lf 878300893853155356) (lf 14496235600) (lf 46732801155093)) (node (lf 3825639449) (lf 109956800512024) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068102) (lf 9298077857433082495048) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020102025499227619420) (lf 134149814779916) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 720662262378037388) (lf 1080971125033140276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2105537) (lf 7896071240443822080028) (lf 2105537) (lf 2105537)) (node (lf 1990885) (lf 9298276023513268551766) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1062930883168403476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 828755795293700138) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1135039060579942512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221707) (lf 136347495596076) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 765686709618032648) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3539325) (lf 9002920942854914785348) (lf 3154255887)) (node (lf 11363716797751741415444) (lf 1116978477548142616) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12396716465226540220488) (lf 9150566945342316298294) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16712130743) (lf 765688907835981836) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659591) (lf 107214463729708) (lf 1098997064119582808) (lf 5838659591)) (node (lf 136352328261812) (lf 1080977167783411736) (lf 136352328261812) (lf 136352328261812)) (node (lf 14564384969) (lf 8855419050058031251528) (lf 14564384969) (lf 14564384969)) (node (lf 1007735) (lf 6567806583544469602324) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 927848738104918074) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 8043699236229295472668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 972858889748545556) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 7231925407792333471780) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 9002902910864219226148) (lf 1204357)) (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9298140883638609985564) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 115455097012306) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576454) (lf 3490139) (lf 8707691962986127622194) (lf 109960827576454)) (node (lf 11745452199) (lf 9297861653864642740240) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140421) (lf 7527172400960118521908) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248952557) (lf 882780299929878536) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035389081661512712200) (lf 1080971122617221136) (lf 108857825820742) (lf 10035389081661512712200)) (node (lf 65424767508531) (lf 98961684070424) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972369429) (lf 8043699256020504772672) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641107641) (lf 8707745985290935238668) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107389979) (lf 138551552344108) (lf 6107389979) (lf 6107389979)) (node (lf 12550840477) (lf 864776894657429532) (lf 12550840477) (lf 12550840477)) (node (lf 51133398294605) (lf 9298276018015710412876) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 1062939679261425700) (lf 2483101701)) (node (lf 1026919682161262724) (lf 112163272949836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 918836583665713196) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129722712109) (lf 76974940848136) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624500363) (lf 3285391) (lf 108863999754296) (lf 13624500363)) (node (lf 1466419) (lf 7896107262643771342864) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 1116991671688134708) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867093) (lf 9002956938666584981512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 113260637044760) (lf 972888576361168970) (lf 10403094675)) (node (lf 1515577) (lf 1116994970222805016) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9150548936441364922432) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 1062926485121794060) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 963865988708352046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 7527091322972686172188) (lf 516143) (lf 516143)) (node (lf 17248755873) (lf 1135024762163740756) (lf 17248755873) (lf 17248755873)) (node (lf 3219847) (lf 81370035126292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 7748542329347709157414) (lf 13221666949)) (node (lf 2617548809) (lf 119859854393428) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 927853678659469356) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 738665111853760520) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479093899) (lf 3449251) (lf 1098979471933538360) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 9298122862643030704144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130855776862350) (lf 9298023804341949300790) (lf 130855776862350) (lf 130855776862350)) (node (lf 1117027414004498612) (lf 6789140486433576091660) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 134148203970640) (lf 99516339626131)) (node (lf 8120705081) (lf 1117002666804314136) (lf 8120705081) (lf 8120705081)) (node (lf 1108003719927611542) (lf 8855365006862502707272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245805) (lf 7231862348601457147924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 878307492667850806) (lf 778273) (lf 778273)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 105012756471820) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 6789149506826970382372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 107763548586026) (lf 13356032135)) (node (lf 129204361715851) (lf 819734300642705424) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478226456770) (lf 1080983764853276716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 7453286321284087955464) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3441023) (lf 1098986069003206724) (lf 9731956871)) (node (lf 12148170901) (lf 105557411594264) (lf 12148170901) (lf 12148170901)) (node (lf 1728595) (lf 7527172404258653405242) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7231925394598193938444) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 105564055535660) (lf 16375513180) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 119852807913496) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354006221000) (lf 9298239987019668127816) (lf 136354006221000) (lf 136354006221000)) (node (lf 974943) (lf 93468420816916) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 1080971125435793466) (lf 1237135) (lf 1237135)) (node (lf 125907840311429) (lf 927827290783072284) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 828755794152849450) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 7231952429390097743908) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 972867685371740196) (lf 1204359)) (node (lf 1351843) (lf 109964249694280) (lf 1351843) (lf 1351843)) (node (lf 8486466157489772093634) (lf 864790088797028396) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 14496292952) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812045835) (lf 3244381) (lf 11946033202) (lf 1812045835)) (node (lf 16040452263) (lf 1080943082922672144) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140365) (lf 9150485879449511854132) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852679219) (lf 108860778528776) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 10939105304) (lf 118760544075846) (lf 88520417976457)) (node (lf 101717107957911) (lf 864791188308672536) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 927847081992372288) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812229816) (lf 9002902897670079692812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 14698127515) (lf 14698127515)) (node (lf 16980123829) (lf 85767544471580) (lf 16980123829) (lf 16980123829)) (node (lf 51133398229021) (lf 1117005965339295822) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 882786896999645204) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 9003074047650059616292) (lf 4630618117)) (node (lf 6912598055) (lf 1117004870861127756) (lf 6912598055) (lf 6912598055)) (node (lf 99135164195684672269221896) (lf 105558753935404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930605) (lf 7231790284410349322248) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957921293) (lf 3457393) (lf 8707773031077955321912) (lf 24740957921293)) (node (lf 92484965266054652776169490) (lf 7600977371862391160848) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 1098953083654471688) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 117660831105048) (lf 1098989367538188362) (lf 14161207443)) (node (lf 35737953558553) (lf 105558753935384) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 9150666030031676768320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875768844) (lf 1135002774548742190) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564847) (lf 9150404801462079504412) (lf 1564847) (lf 1564847)) (node (lf 17181638816) (lf 1117024657037197396) (lf 17181638816) (lf 17181638816)) (node (lf 3326211) (lf 945837291782946836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 9002956955159259398182) (lf 2617319431)) (node (lf 162731479318564) (lf 981902379597906006) (lf 162731479318564) (lf 162731479318564)) (node (lf 99739700883462732043010058) (lf 1080976068271767596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9298240007368016167116) (lf 6789149491433807593480) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479093893) (lf 3187075) (lf 891820484533469252) (lf 112710479093893)) (node (lf 29140480991253) (lf 819740897712504856) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523155985) (lf 9150485880549023481910) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147507) (lf 7969732107153134878732) (lf 8121147507) (lf 8121147507))) (node (node (lf 98966516703378) (lf 927848736091652124) (lf 9002984000946279481426) (lf 98966516703378)) (node (lf 136901614297269) (lf 963882476215304216) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603545) (lf 981894675970031688) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249050869) (lf 90169885884436) (lf 17249050869) (lf 17249050869))) (node (node (lf 188431) (lf 107214598209590) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 7896107269240841109532) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 129755190755423) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 7231889378995314442276) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677795333) (lf 3277139) (lf 9002920928561263624234) (lf 1677795333)) (node (lf 1053944578863022218) (lf 927820693310210064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 864786791604420654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 9002812823478508863496) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 107212047581200) (lf 9002956971651933814852) (lf 13892706443)) (node (lf 12416622741) (lf 119852807585816) (lf 12416622741) (lf 12416622741)) (node (lf 102158438002440724053245970) (lf 1116994970223018042) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393785) (lf 828739302619283468) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338296188949) (lf 112155286667299) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824091) (lf 981902372551442456) (lf 12550824091) (lf 12550824091)) (node (lf 104575551798932480008470554) (lf 9150512914241415659596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 801722102901522452) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 900827140743299136) (lf 2214830105) (lf 2214830105)) (node (lf 1026930679425286276) (lf 9150512887853136592924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 909832140437930040) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 7748461263454904713252) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 1098968476817162276) (lf 1335435)) (node (lf 1351717) (lf 1080973869248479299) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 981883680853491756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 16375513183) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3318163) (lf 7453367412465659838520) (lf 5033517067)) (node (lf 16174669969) (lf 7084369458605781860368) (lf 16174669969) (lf 16174669969)) (node (lf 59928551661581) (lf 8855355988668131672116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 9002920909869565952008) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 107214463729688) (lf 134153707094086) (lf 720655664502898824)) (node (lf 100617327796375) (lf 100061195714584) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672078421) (lf 9150512907644345892928) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 909804096717406220) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 878307492130979886) (lf 14698111115) (lf 14698111115)) (node (lf 138551351525556) (lf 1116978477548273692) (lf 138551351525556) (lf 138551351525556)) (node (lf 68725718556701) (lf 9150548944137946316878) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 891794095449096212) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 7969822193439333613606) (lf 9463472261)) (node (lf 127005875364007) (lf 963883580894396494) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 1135012667535654956) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 81372987424776) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 80999653353768227677749252) (lf 3178869) (lf 1062950674377605176) (lf 80999653353768227677749252)) (node (lf 100617462112403) (lf 927820693713305616) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 9150422830154240180278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 6051198665889813790732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 138551552344088) (lf 115454895603792) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1116998268757737496) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441748119) (lf 7896125307828606435400) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 9395994636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 900827139937992756) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 7379562406379015110684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 9150566962934502342742) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 972858889547218964) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 134151559610406) (lf 9597689991)) (node (lf 32438747504683) (lf 1080983770423492698) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 1080977167783411756) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135037413930598604) (lf 6789167505832317108232) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918820095555379338) (lf 3416479) (lf 7748542345840383574084) (lf 918820095555379338)) (node (lf 64325255864357) (lf 927827290380009496) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 9298077847537477845046) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 91268860657676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 129756465823826) (lf 1237015)) (node (lf 1116998273120780468) (lf 1135019264605519896) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426865737) (lf 8043744296414825070664) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056891) (lf 7231871355800711905300) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943860034904130) (lf 9298059818845317169180) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1597603) (lf 9127583752) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 7969759141945038684196) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899151881) (lf 3408215) (lf 115460130095146) (lf 4899151881)) (node (lf 59926403964941) (lf 702640709660016656) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162635) (lf 918829987132964910) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 828737103596027912) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 878300893047848976) (lf 9002983993249698086980) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 864786790262095896) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410953375891) (lf 7896107289032050409536) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872496543863466033208) (lf 8707691942095406694412) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84628054144109948558278664) (lf 13086916652) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16845856923) (lf 1080983764853276696) (lf 16845856923) (lf 16845856923)) (node (lf 120410684874907) (lf 1080976068271833164) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431))) (node (node (lf 4362346521) (lf 107215269298240) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768226848834) (lf 1116978477548601372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 909834883244310596) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9002839860469435924516) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p32151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3a164c21d05910b3610e82cc84f3086c13c441f87aa107a20dc3d50835105e1ea841688330f5420c447387ae11ca23ac3d708e9141e1ec8506a2fb0f5c8be527b87aa49ea932c5f523d9491610d92448bbf177c932422f842e08ba8f0c21d23c147061da91c0a50b237c46e8746a507051465747d9919e1f62123c60b048d1fbe3f781dea50300ec1f24801919e2002441c8a11105208e4678822a4ff1adc1f290579096230a7b2c12320ad3d7e7af8f6485230a440548274a4fb067c0ae527b80de182c20f524d81f203d401343e587960f92878c0130b9208b2823c5d1003647d27b0cf610a1a149c2918f929ec33d8428d85171f293d867da852f21e13306660834d24993306598833b198114161ec85049ebf3d7c7b0852f208d3d7e28d85171ebd495610b804324aa170c116527983f649de0c581b0a4eb146c8795273833e03b40f947eb90821faa938c18f0e4a13c42bc43f7808a0fda937c66d0cd61782466c8cf119949b61a9833d069e2c5a935c041010d48962fd9224a4d33e7487f850f21ed499e7e491050a324572930c7770efa1d7282bc3cb0076052c91483e48a0b1aac2824ccd999a4982825c6ed081e15327b2cf6520ae14648254505827a14128f2c79b23ca494c2f04577831a13c42bb52658ba2006c12452638086018c0434ccd869a0cec66643f980a20fe2930cb25066a2cfa92fc1330a0d4976009801b010d496e9299254a4b301040aa9257802e021a92ac0630491494e30486050f110ae610a82b8a4a30f640998504a3cb1e6c8f2524f87b21412926cb19066a2cc2925c5f504594926020808c9e4b0cac0b7808c9e2f3c5c79284b91e61436e86d90e7097243ba923c0e70519491631480af04ed490e91d8268a48319e433a85e087c30f2c1f0426984260264134523f8f4e16da7a0caab17a202dc6204f23a1f6109c88b44899e46122478584851e811226791848909063c3a244c4891e473c8c78f849b1e0548f624b84930902438a91dc8070f7548e63be87750e3548de1d9869d0d420e1a91ac48b090e440a919c037245d48c6109809f04d148be2f383e69097227c425422f8bf60144117522d824a00e4171851b237246ce8d9814a8fa3227c3e84229809208a2915c3cb093a06ac8de91dd245321343e9c8330fa5489e3bf87750bea1a42912c0510459488e7558eb70a2e3a3a910d2210a5a145475752219d56146c75b521f8b9a173c39c521d8b8a171c39c51818c16460290dc149036148663c0877f0efa08fc19681ef0531485e3c0877f04820a6290ac0f30999484e3d485b4a4231e3c39086350b2a1d24343920f91ba237c459520d8f220efa905c5e90c2a084c04c91cb04ce482640387f6a40f038c3cc8788a4031ea4900520582f6149c0a55203813e099a40bc8d7102d480610685b6a3ff03cc08f47b9827a1422188c3ad0621020601883e301021ee442251fd80620f8a123c21900de0a5c12350e9862a4602794d0e9093e3ca28fdc0a708e147e60cb819308e147de3308027032207ca409c8eb102547ae0f381f1023d1f8e46f87e2a3371b748f54729a336218a071c7290e4e178206fc0df001a038a8fac219048d47ce0538472a30308648c051f1831a15ea8cfc0fd233d47be0538474a3db012411651eb875a08d4333828d03ae0c4a8f4c725031e0dc28f3c3b30e6a47963358788a3c70ecc39b8788a3c31aac09e82caa3bf1a6c2f086e30d9d473e2e091cf0c89477616d852f024605328edc34d0676330a202c60100ba10123dcc8d90f71476608c8086a17312e485c471d8e5a1e2238cc71d0eee1c628ebc10101b94756395875ca3a721f447587d4a3a300ac24c81030185473e45588d7114547363a0852d0d71472e10780350502089a8e4c37b03e5471e42388ad918e22b28e2c1c3037a07ca8e1c5cb0b8a09d23d8c7b111821ae28e0c6f102e60ca28dfc015001a022a8dec5eb007614bc1f351bb8a3604940a651b98bda0b8c11351b78de205cc2a551b5829a46ce3fd87cf915e1f3a42cc85911ae1eea8d8c04b07e946be0b286db235b06148d5c70123531f7445088d2a3470eb40b186dd06261c0441088eb11910576395858882af057400781568123029406c408f8122002c047464787ae468a321c6470b72190a8d3c12f02a5469630984890c89468e31480af08e54686052828f04e904be097812d03e5467e33d84cc87e70f4c1f9517f80da009a179c21d05e645fa429c89f10a546763b9868911d2466e47588b0a333235c42c484f87a60fe23d6c7ad109d463e1e9918e900f235c40347af8f5e216a8cbc3c306cd214610b885090ef1ec443b4851860208a23d7c7af10a1465610b82fb0451464e1e983f68f6b1ed440451918c8a216446b88aaa31f17dc1fc4861842e08a23dac7b510c108b610b822ca317462c76c4231842e08c28c6c13302b5462e2fd8f0c8f8f22e43e3466182da05c4013465d8cc2171432e518982de05ac01351878e5646160cb8588a307039c086518180de09220edc1db03a61c8c1b98749104e23ac46d43c187520f02369c0b7020d1b3636985c70d9945fe09886a1059545f60c9819708e945ee2948511218d45e62788a30a2ef019c03581f2a2eb012c8ba4e23808e056a710ce231c4200ac0178ebe9c43388c71880351c41388e01680330072388a8bac4a507f1) (ReplayFast.packedGroup 6 0xdca978c61f04e54bbe1ee90dca5db17dc8c952eb8f224ba61e092e78e924b964608836a5c7097c1b952e180960fca96fc79d252d4b763ff884c8af71c94228857aa5b70efc96cd29503094b5e8c4832aa5ab03ac26052d38e6e1632968c14503014b3e02380da82170f04956810aa59b18d43c785a1031a1c842288749256215ea965c8870fc14b263f187eea58f1d24962c7eb11cd3b9e1408ee6a587063c39283729dd33ba41409080a5134a2408552bf831e15ea94fc40b0bc14a0e03191f4a45f1e9c94b4cbb8f4e16d265bc34d077932362f983f097574ab41e04b1382ca061254ec791078105060a087a724da2eac94b85b10b6a2a742a881f5041a3234589834d253201e441c87d92506061a65ac7a7245d32be94d817e995317d41154ca1832e162a611c07d0219050694f8cb70f3a1ea465d8c8d028232bc6114c978c161072611cc230d09050665092bf040e4a7c3d48c8d0f3a32ec3bc8cb70282325c26c84e519522a7407984cf01aa47fc0329249038e06541cf4141840e16cc2a88567162632d41a681ff02ca237441c87d9030a0604039807902822a7406a81c7258307ac08f52bfa53e1ea43ce83a6a57b06342cc92bb8e4215ea657c8bd107e4acc0ff8b12994332dc94f8ca10f3a1ea465d8635191a2c4c1b38caf069a166c32e90cca56320cc472529fa4da4a5c54e8cb7245e32345d581fb256a20e43ec92bb107a1f2494f92b0a57716d42d8820b0aa22c4c54e834d00f213940c28c9702ca159c65a52b988c602c2949c8b11026209c949828a83b71c8c3a481db11b6204c1454c238c6e308a95bc1a10e6e162a3efc14503611a2e0bf87df11211a1634587630d094ad60fd92b38f2e0f02958c10f00f22c4a957c6710d214ab63e4883ca5570f04143880f10754aa645b8688a54f062c0d952a5814e0382951c66507fa1302950c83f11794a7e05b8c22a53b06c494dc7e30fad4a661a683baa52f082c2da52958fba20f2949c1d306e54a460c68721251f13c42bc47cb8f960432946c66905194a2e40288bca5131f1c3f3527f90ee2122938c7210af149b610385b4a4d3081c2db47f390961fca92dc1650301017e02f806103e5491e3d987f2a46b077c454523382161a1c3e5c7cb117948be1e285b4a45b19bc267522b807e0364906c015010d482e2f5927ea40b19bc3485203881215328fec721113d47c6074810ca3cb010c43051dd827a1aac16651cd84324792792c3b51e4946e610c925a81030f2c040519b867a466a8d7c55d235d468e7b092688aef16a42bb51a1805a4812666c33f234523ce2f291cc8da707e436948f18b5249c2477c48d246923b624f923291d70ebc92348dfa4da333246ec3a924192366107922c91af0f2c91748cf8502482a463c3cb23f922e601d922a9143185c901489f8b5247c2447c0392371210601d91dc88bb086c8d042b7842a0ada145c3af05150996109826484cf084c13343cf879e11721ffc3cd07fd0c4e1d68312851b0ebc1464459879e11621b7c3ab06dd089e10782268577085415d43bf87520efa1dec3a907790eee1d483ba87c70f2c1f143df87960f7a1f3c3cb07cd13de1e884f688030f342004403879a100a203c3cd080d13ce1e884f289f70f4427d44f587a213d22bdc5a90af512fe2d684be8fe321043f8483f908220fa418c8411061201642088048fbf21043ef47cb90821f2a0efc8a103bd1fa645087e890d3228443448339142223a3e4c8a10f911f7645087dc801320cc00447ff90661ffa3e0c8330f81206e419881a8f67227c3d9489b913e226a438c89f10e11efe44f87be90f3227c43c48b7917222da433c8b910cd215e45c8856901f22e440748039172200a40fc8cf103d2206467888090ab233c42a48c191be2372444c8df111120a646f8828903b237c40e480d91be2032452c8eb11491ede47587b6910f23ac443487d91d621f2431c8eb10c5209e4758826904323ac41048af915e230244cc8af1131225e463889690df231c437485d918e21723dec8c70f7921b646c886c9147235c45147ab91ae1eaa439c8d710e51dce479877291d323b43b948a991e21dca453c8ef0ee5229647487728b8322942e048a3914617023fac8a90b811fce45385c083bf1fcc0ef47f18fea077a3f6c7f103bd1ede3f681de80131edc00447b38f6600223d5c7ab00114a1e25a8474a4bf013c427436d87560db21b8c3ab06e10dce1d583728af316a42bc45378b5614da29ac5ab0a6914e62d58538898716b426144c18b5a130222bc3cf08ad116e1e7845a88ab0f3c22a44f987a213e2148c21b05210fde1e983f687f30f4c1fc523187b2497a874c60b21d108a610b8228a42f185c91840f981f2485a8fcc3d723f147ee1eb91fa8f731aac3dc51ef87ae47ba8dec3cb2379472e2f491caa3d30eac8f451f387ae47ca202c3cd080946c61e991b0a32b01348ca4299876e0a62115c217045509c610d827084eb086c13a4273843609ca8bac3d722e90fd61e983f487e30f4c1f8447787ae11da238c3d708e111be1eb846e864f0ed4193432b876a0caa196c3b5065914061ec8500870f0ecc1c3424984320922122c2190489092e10c824a84ef086c13b42c7843a0b1a165c21d059514261ec85088a070f6428142438432090a20ec3d508390c961da832486530ed419442cf843a)) (q (ReplayFast.packedGroup 6 0x326a216c41d223e10b48a940598d2a01648b490291e76083c14082e3111e1fec45788f322c9016609285c50bc6170c014800f001a002c22990331d723d1410782e300b221ec3e987ff029646ec44780bd2875016634a81250052003400584f709f214c42b8841d08ea447489c805901363a72229c695024a171c2e285e30b8647448c58e2f05c650e474e943d09ee13e42988571083a11d47898f2108a634f42158f2ca87b0b8c107887b10e61f4c3ff88bf0296223c35c863d287701fc69e5439824a0164789841d0a6213dc43d87d300ea052a74ec2e3041e1a5409283d10f56002445f887b1d39474609283d11f4e39448e882d105b60b847f58ffb05960b3418a836906ea3f447f0821100ae185413f80990f6609a28e8cfa71ca21a5409291d109ee21cc45f88f3205947467d38531083a402c216901aa3671f4c0a54fa78d2a0494107828105c6223c3fb87fb10e622bc74ec4f70d6e14c437a856e87ff3f2c7e68f571c7e3b240bd83ff0a6210747d18fb1085b12642158d3c82f70b6416f817b1ef63e2c18a824f1ec50ffe140869523961fdc3fe88730f7e13dc00391d11f6105ee16882d905963dea002c55109de001420e8531236e10b41ff8eb902f645ca216cf471c5e05ee0bd842c87ff049474e817b1d760ffc7284e9d824a10b481a85bd10a746cc8e545bd85a20b5c165909c885b049434a84f710f61f4c0a582d105b60b8c1658fea800b0014789900b223a447c74b828102f62362002c1250a6600142168eb91d76394471783ff8d2a083c14084f727e2223a002c5330aa213bc5088d3d1aaa2d1c0bd8eb91d763944717848d050200143fe888e800b14cc2a385490f0607bc0028473168e3e9c0bd8e9c800b21e442984b709a210041ff8475000a16f42b884faa86f127c1f1537f8de24dfaa1ac03d044d464604d8613091a464422c5433803a03829dac3b307620be49da531183f64c42a18d3f3115150be2f886d0a85b187432f542b907e23523fac81b0fe950a63ca94278dfa2354a12c83f077d508e3ca83be826704cc0aa54218b8a507e2ea86c8a83b003c00e80dca837005406e54198b8e175432f53eb894e4faaa0bc57308b522163f88885270d50563bd941383ce16d23d7c7af08b1504634f924ea81f0cfc1a88c26a81b173432f540b8be21b242ea8656a813170c2e6865aa80f05949be9405a3520602a01c8af0d6d3d962978f64a803175436553ff8132030a9fec3b3076e4fee31480af04f14fe61da83b111bd4fde30b8458a7eb002c42753f38b5a03ac0ef53f190f21ff29f7c3b5076e4fb6305806f04954fae30e91eea7d317cc42753e780ca0232320c7f70ffa1fe48cc87bf115a116406184dd0c814f9698781b0a7c7019420e53e1813e185c22d53df8952213a9eec69f0d914f6e09e86ab059d4f6630e8656a7af01141fa53d58096213a9e9c7bd01854f4625483f4a79f34dc19f8ccaa79b17e411653cb84e609c42e2800d04594f2661e833d184d4f1e61e833718594f161d983b725e14f0e35082c8a783026406347bd8f7a1fe29dfc70f06c1494629d9250a77b1a6409584f682b304cc0ac53bb8bee4ee622183f6a76f1a5c35b53b58eb60e7a9d9c0430bf208c29d8c3b5076e4ebe0318242a70f15749c353ad87561c8c45253ab904220d2085c20102154ea62788451274f163c89546a58d521a929d2c7230e914e8e7c290c105c63fd29d0c20b247d4a7e234929ea2ff07cc9bc917ea73f0fec224539d83421cdc2c4539b81da03bc01353998f4649a29cbc79d0b694e563699393a55a0efa9c8c18b0e460dc29c7c20d24254e3610585b6a7171b7c0b48312a713097c979538782ca1b6c29b5385a312009c15f8328a7070cfc0b186dd06254e0631b874ca6ff05cc2a7537d8db61bf29bdc48911de438c24f9134a6f304ec09b81f2a6ef2bf431a8af8a6eb18e45c25373876606540f9531781f619bc98b537180f64c1a991c2750ce64c8a9b7c67b01fa133a95cc19301ee4ae29b6c1c1025d4dae0ba81f2a6d320a441b5367814a4d9630f8274a6c71a84367521b831a164c90d5301914a4c029b0c03f01b14d7e3f687d902f94d4e9a9819b058d4d762f886caa6b701ec0c25353a3c24d4c16453598c4e09da9abc14303ee06c29aac7210e9120963ee8824a67b4cf40d853538d5216229a8c04101114d3e0b58324a69b05cc2a641db84be076a9a5c3d907ae161a9a4c45f26854d1e94d81aca68b066c0f953438eea1de42c5934183d6133299fd2c503654cf63f4882ea58f062c39192c703654cee3ec87ec913f1c8444f92b10e914ce69628746a66f011c06c533583d6162a999c03707c64cc6061932f8f8221323d9c7b310114cb60978158a657010402f8026a653017c0435327808a0fca992c7d910720efa991c62909994c86303841ca63f194c348531d8082056298dc5c50baa1b3a98cc5f90455470e430822b001a470a98bc40d099d4c560a281aea627081c65d5311878206cc987c7e910794c3696e83e4a46718d4919530b8f3a49b2984c073089147de06891f6832306440c98026a60f058c0c253058d3e4942981c1f3063e0a62394c729097d4c064588686a5ff1ba43c452fd88a219a425f46a58d4a1e2297dc66905154be60268230a5ef45f4268523381ce199c91952f58f060a62979c18b0e46) (ReplayFast.packedGroup 6 0x182c0714935926a24dc2f04a6b83f608040ff8a6a912f225c43a54778ce617829a4c45f269216d40f081e50b161dfc26654758c6e1e3c343547381d2137433284c0a8e31a843644f3b807a3ceaa37c0a504ed51b63bc877f0eb951ae3cc8712a8d3080c06a91fe87f317ec1fc54678d2e0ae2a32c8cd0df9518e2fc8303045551862f8861f28b1517e43e88c8a8bb0be48cb5209841e223c90488a0a8b7007423b53b386064ecaa2cc75b0cb14cde0e29336a8af010c1164459862a0b2c00b8458a8ab01148dd545387860d72a28c0a504e9513e30f845ca89b071497d544b838a055a8ecc063007e47629e8c5f300964f42a24c04b2325510e0249442a88f0c041145445a64a0602a21c2f510c1510602493cca87f00740068154809b0134430543b909a1f049ff543587860ab432983a6a82f04ac15d540d8972100a9efd32f018d4cee17b815690a3013442852fb87860bdc1d352f98c3e09da974c3c305594aa699d817ea4bf01048ddc0630119229e30f86588df317bca1a46018df22334453440380ba180420151b5809617cc9ef51b386a646ba8c5c5c504ed1ec63d88848a30f170ca0651658be6497a7d3c48707cd3cee1f392dd28693af68d9884c9d6f02bc31484769d631a841664e9f802a036274ad2e50e8939ce24e83e69cdf03ac97d4e4f9c9e0efa731c7970779393e954883a9c93111404647b987b21ee2722c5f51c670bd41154e318086492a64bc5f506024be2237c61d08dd23ce032841891b3197432c861d095923163ce926890e71b6c429c7950ff70d443e7c3bf1072233438047cd8f221c84974471d80de325a320c7a10e3513e63cd871c885b4de492743d18f464a5a134c09b0916505a0bdc281111d052e0a582d905b638c20a5ce3305c6391202dc04509de3a54910805a824b026c309864080b70144022814b1ca63a54092805b08f200a4007800d07a21a4c34c8e7702f610b474f84a31d7a3adc0d587cf0f9a1eec1688807059a0da41ba826882f70a0413d8ebd1cd6187c0bd442d8296011474a842d0136052c022802907a216fc02d8479018e1eec8cc845b0ae63ada134c2691cd50f46022814b09f239ac1e88e9f00a2394c74a81250052003c00687fb1d6e06ac2b98e4902991fee16882d71cee0dd416685ff8baa09da27cc04502960f4474f80511ca63a5402d8479005209ec75b8125035615cc9e084f910e61eea1e8c051008a052c729820f1d2a049402d84790052002c1e884a31d7a3adc14085e903561f3416b8e770f9e1eec40387fb1cd6185404c826711460a2411b85ff1e751fee006862902f51f3e0d593c11cd60dd492247cda36a472a0a5ce95024a016c1f58479008a0144014800d0d2a146c42984a311e6083c171814b0356393c8dd87cd0f9e205c3fd888f04f6398c30f827706d20dd415d8e6e829717b4171851b0d2a04947d3887b118a13dc35b8eb1029623643e6827b102e39ca758c6f50a6215742b78eb09f4f0b8c1078695024a206c3ff888f04f639ce733861f04ee0da41ba82bb1ce5393e28d8695024a06ac2b991bb1c9313e443987cc91e704947248e4f035615cc27c8875112e1692429c0451d723a5428d8695024a016c1f58045005217948b282e31f4e472c42987f70ff621cc45784f711e61adc2ae8eb09d2b01140278e3e9bbb4e7423b487990f2206202dc045009e016c71f48c38f421c4c0d4c7830d2105ee1ba827680b705ec02d918a82cf15b491f405b808a014402d851b000a00342778e4f035606a44618ddd08ea461c0b38be29bbb393c2778e490ae6122c6be8ddb8e561612461ce4f09de186c30e8e490b0a15cc2458d7c8353393c27781670cbe186c30e8e490b0a15cc6be4167892e392a02dc51b0d2a049400280450052083c17185ed00b646ec3e687cf0fa221cc3fd88c309f2223c35c827b0e76197c30f861d1cce15cc731405b8bda0b8c107851b0d2a18b4092800507e20114014800d07a206a40d381ab1bba376ca1d943d1cce09ec04c88d9111e1fdc3fd88730f5622bc27b84f902ce1ae435b87210f1a15743a48eb111ca10f40ef805b1d2950f630f865ea87706ac2f682e3041e1cec35c88c50ffe223c13d80bd1cce326ca1cc61f072209da9f8c61f0cb54b0610592c0a3a30a3c9b2518b808a13bc910804500a2394c0bd8005001a3aa48c58ea90c3e18747358e9f04f61204628518ba316314424b8eb6a31709ec32f8e6b1d6e09dc0d5849707262f8a89cc61d08e505ee022817b2272459602880451ca144e634a82e31d72472c3fd88af11e63ad288ec5cd23e9114e314847482f7011475d400580960114028804f001e002c1ed85f70be60fbc1f6800502f6146c2294f3ba3ea396a74ec49902060322229c5c70b8645cc81a8f471d76114c74e4f21813612340614e9d8016093c82f91f505120a3c467908882f7171c2e18fcb1f9a3d5c71f8ec902f6093c7b191f505120a3c4678f6e8b7b065c2c644f585b23dda1ffc09b0c260ffa134c61504fe09a222cc315049110b60d58eb687ff123422c40598c6a3562002c5c70b8a170c014800f001a002c1ff800500b245cc81a8f471d76114c8e593f10859114e00782d705ba16f484e90d3062a093c82f442d824a00a4006800b23961ff43e8814b02f2434c216853109ee13d434c8571213a11d4174913b091a))) (q (q (ReplayFast.packedGroup 6 0x7caad1c13906ee0b1aad0c62304e9567e05581f2ab3b0bb41c3559b80160054070559983d60e1a161c2c329a9561e19f9586ab1f158c3ca83512b1d565e1a8958aab2b0d442b19578ab270f649ce8a62ab23188c139558f828a16740c0558d910620f2ac5c1450b260602a02d4050e01449e26a8451224d562667e8145177d561e3c69586aa9f158caa74ca38c6e18e4651558783ee158c0a286af2aed561627e8588ab07249c19f89ce90cb134cab6443789b607f403d84368a6b08d49c5443787fa05942b092d510ca1f6442a888102fe10dc28c8534ab03006420d557f83f60efaabec1fb11ba50acaab555f8f1a1abcaaf4c1f89a64bba0c0c1f703020efa60dcc1b08a2307aabdc1e30b6955e60a281ff0b3e23740c0c839107a1f643f48180aaef058c36e9530aaeb0d0c0a0557383c6152aab8c65328d947363c3877f0f0649bc8e6821b043a5592ab7c329064e05bc8fa5565aaca0cb2a9dc59f2a7555b60a283dd1f2155ae2b4934caad3175c33e55678ada4e32ab2c1e9070d558e0a29530aac3186432c54eb843208741934181a9d60602aafd3ad0e46236c3a3555d8b564a44390955b911223a2aacc6190cb54a8e07592a2a8ef19dca3b55578f1a1abc37e554d82e655349bf5555802600840705553825e0552a22c343288946a68d49478aaa355446258afb0ac2319aaa8d5510aca158c622555195e2157c57a544583fe5112aa7c1470d6654c2aa6c6ab065951160a19444aa97011c0aa540f87b20f542a353c7a81e4f1a48cc91712321782aa4c2c10651032619c80c8aa8f402c213900495d730745758af502922b52381c69f0d9d1bfe38187610dfd551639195438d5e1d1aaa0c2351ebd54662a695190a8d54fe0548274aa7b363c3598ca2aa771d1c962d2c5036154e60b292daaa6f1ad40a0539f80e64e7aa94c8cd11821ac4a945099a1324422a9ac0d5096954be05e81452a5d54ce0a28186a5374a6c0be5531a80a1bf2a97c63d0b42061c962874caa5b02e45c8523f8ace48faa95c2bd238154260b9832ca96708349cb548382d214da5d4d4b329062ea2a59c143028a32b2a41c14717f9307660e94b3171530760a1814518393fae1ac87149ca7520ca848feb206913d627a901f1ea20b6c7f441b7836e394aa94c7450ece1bf27f5c2db05c63faaa93c423200954961c683970599548e2da81e10b1154862788536aa3f547c6b685611b6d547e2b285631ab133a61a8833719d15476101947aa3a7474c0c2551b8ace4d32a8cc16d0a0d545e1ee859d1e15543e2b281652a1d524e0b19492aa2b162c2c2819b249d544e0a19346aa234a54a3c550f87fa543636d8538aa17058c0c05509a9063d5a9a3c1f7268e0602791cf231d65541e46e92e526a9541601e83e6aa071b7419f8700aa0304e40f954fd81e653f2a7fc6dd02c646b2a7ec0a3014e51eca6684caa9f706840cc8506a9f306148d486fca9ef05cc19554f58ad21c6aa79c4311d7153c62af86af0e0553be0f1854ca9db078c2db4ccd8aca3332a65c13929954cfe0fd88dc9cef222441b41cb831a4cfc9aa41b7843e052c72082d71ced06d61ba8308830f06d40e481b68307061c0e58182a9d707440d84f3b85c614bc79d54e9968633e41a88d44a9cf0dd41d154e59a06335419b8b4ca9c71e5496d54e186a62cf2a6fc5590abe2db296dc1ff25b5537616d8f4aa987028ca61406180c2153aa57d4af200e124c76d54db85ea4792a6ccd7f0c6e360aa6bc6370c72351aa6ac1a1070d534e03791f4a9a30be43878366a98301aca6051ab8dba46ac9b84e538296394a9c1c79503fe4e0aa67c1ff0f9d533603685430839532e1bb82cca9933e647e28fcca98f003400a808ca98b018c030832c9d3f002c74f54c3837a0362a5bc047296d530618d8248a97f157458953ab814606f407046f78dee22929c1d38327560efaa5ec33915d952ee1bd8276984b309431a8c18a9731b7c778c3fd0a713b267a38ec905b63bc2a5bc1c502a652d600e80d8a967051c5cb40c98dba1c02062c0c9000203123f9c7f3237952c646688b4a95f124424c8ed0a95b029406e54ab826a0b2aa54c0650835529e34b8123057552960a68007018d52060919466a8b3005413a412588fe04929cac2012729501e2ae94069d3b188494348738ab221ca015c02b1d394e063c79380a6e307f49b851b9a76246e274bd4811d2d3cee2f78f3a9f4f17c4a2c44f9806e3e9a107c3b309f105ee107817a9ce700dc73953f3875e4fca97ec0eb25f915ee0c7857aa547136495152918b264a4294cc1fd253115de2c98576a93f17bca4f549784fe525aa51c1fb153923b61e588ec8413082490948a184262282447c20f111d5286079922ca93f00f41f1549d873e0e9c0ca8386a9370044009926ea54b012c25292a4a93317bc2958f3aa92f026430a8266a92b01942209248a69b1bc49a654938dba0c42a48c2070b65523e889842b1d5952360368418a917188423b54898c06106aa43c06903e53f16294852f1f8951fea3f8e971d2151fea40947ea90b406c215900aa8ff51fc87654818862520284cd11f0846454a27ac4f505ae0b8c84c44f589ea3ecaa41d483213a0b8c7bd548385b20b5c7e65481884e4442a3fc42b21b13a5e75284231d2d51f635282cca8f703cc0f9547983fe060249bc21907aa) (ReplayFast.packedGroup 6 0x1a22766cebf05b63b327e9d4dd1fa559f610181c6a8d71aeca35567b8046493ab3cc221050d59de3cd8690aceb1b942a656738f4659c62b685b0acdf187423b566d882e569cb35c6070f1159a68c984b498f719943338c7aaccf12c425696658be6464ab31c5fb23255986288852922c1597e10c8298acbb4bd4196406980d21062b2dc201078144ee89d916f0ae64582b2cc7930d112eae1008bab020d507e2f8941f0cb1595e1eb83d30bae172432c84aaab03174cac05655a49a0aa24b9c97312ea009ab29c5c30b9a1962b28c3c31ff5593e9c782acac9b019404555d1869e5742b25c1f9016e072ab24c04f07e5591e30d8658ac8b199426c8688ac871dfc3ba8690ac830d9c8e0563f8f4616dab1ed0bd214e108c857560d8bde5832540c1fd150158ee395858aaa931bacaa45493867e524aaa6c6f12a990b0e39882c2a5ab19a496a55678f46559ab1cc72b194153de37894f6a9a7182ca69517f87aa45fa981c3b7260548ce271923280c3019403056378cf619bc15256358ef24a5a661d6351986344ab1ac335069e3372661c33d198558ce3ad8308ac630d341a78b72ac5f126423f8ef49faf58bc7eb8d12ac5f0d3c1a98b329dff3bfcb17849109323bcab17cef7093e4282aacc27f20cd3bfe85f90a909263bfa8e3c2811fa918fe31f91c707bd44be23f909e9e7343e479c8487225d50eea1d83e2a6d73bdc833827b1fe941f62e39558a0a7414c126901a9faf0d345ae4f2f80be4daa773c00f002e0232771cee720fa3cbc13d901c9da33b44140827f1fad3b46771827d1da158b612c88011071444652c8a5f09e22942843d033210e3d12212d0ed084a4442b15c01100320232a44c065291158a6212842f2221589e204934c8a17468c7b085250a163ef2b12d2450959588e0c29295077548260319608834702b42bf81a2a05709ec9044ed79dae40aab10c3f307e2003c2e38005249e587ea479140ac3b082c08f507d9dce41f2b0cc20b23fd5856b0a8eb4a84b18141225081ac3256e27fecccb06762cf27efc79703fe509445e4ee79fbe09f47734fdf9daa09fc7ed4181828a0602774cffd1dfe09ec8354ed79dd23f7c13f8ed6a057420479e827b2055586e82e9033049e3ae2b0cd2a12bbd56fe078811ea56756fc959561780fe0612439c1ff10e556fe95095e6a7ef027c9fb450f8a1e14848ae450d8a4e147c2868fb6901356fc404527da4fa44e2757c5290a223abab0ad02d049e416ab09ced9049e3b7a923c5f32ab140c602e9246a047408c7aa851b20614c361ea83d308911be637c85ef007a4c32b08c5eb20693e067c08f8f0a2e3e1a96ec6f925ba527a72cd60f1ca23a1c1268e58ac1f583c12882531fa1583e7fd824f208158362f39032ac1717a42f79106ac1318148fa56078c0a0a5c8fa56058a5e1ae2b01d6030a5e14648635603a156146c8515601808e554a720d6011c6e38ec28b8e40ac03580429785191d5d5806749851b1d1950ce0079432abff1a5435c503f89e205147d54e839d063fe4127903e8d7f1b1c35f926eabfb42f41289052abf733e41a68b42ab1734f46a08d4517a233e45a187952b1557e61b282e92a1157de33991ef2b6957d69058ea4abe71de42da4e3f9f3210c471f55f19fc2093c81c520ba036093c829506f9cd241bc83d508784f6421a774c27d1dd11aae01d852f241504f6355813cabdf414c25c9050abdb34f45a185631a89537e36385fc9ac7537c6b155d98f2a062c98854bd8f2e18e4aec8686a78f4f1ca5e8afaabd73bfc24090b6a80f0514a034d11a1a20a047fd4bb79a26342c5e08b331a22330c3c9814503ee0cfcabb4ad795ae2edaae8c7952ba20efaaf4d3790a052b5e1a88ad6ab5f004400f80e0ab5b097c7374d63ab5a56bc6ad85571ac5560e0ff81fb15b523beac188eeab7b3edc28b8f96ab0756f41a89582abcf1e5c34355e583fe05faaf1c13102a941be218906ea62b07dc98a54b1a9621a0aaf0c8b70d05577e3cb8682abbb1b0c38a55db8f2e1a0caecd2a12565575e06680d3231157560f181ef023d574e5788145188956ae1ea83d3088d1d26391818b0e914b16390818d0b3215e23a4d2c50e912ede5db833715cd43960ff81fb15cd32fe2cc935493bb2cbc19b8cbe91df277449e4623890e42c213cc7870c4609e4ad580a903e51226244937b11de128424e90e4aba350ac37f53718aca4dc2ae6c5652b99573e2288f18ab9b01ec0c147df8b3e1f7aae5c635274957262d085970b3a36d2540c1ff03ee2a02ae3c6190cad04f609e8506a9df53bc2db55c58dba0ce4ad955c3807e0222ae0c1e10b69505e34b9416ab7f1efc0614ad795b20ce456b4b1596520ce458a55bdab060ce449149dd94120cdc4ee55bb82e615baa80c1352a0156e63cb83beab5702acad5511987aa4462adbc63522e13fb6301841e9eb33d6416d8feca2330f5c88c95b581e6132a7bec2d91ef956ce3ca87cea79f2c8c19c8b3c99d333a49e754cf8f2a533aad8d1471d6610ac88b55af8ac615746aa55ad968e2d242aa8b4ea9bf537c2ad85650ac236b2a6fd4df16e6154c5bd55ab8c4609e2ad4c01d0599569e30184168cfb170c33e481d903a20da668c16502c63342269c9f713fa134c4fd556986a20d14585467d8b8a19f288cc5d12ad1109e75a9119084e4402ad2c0a30142)) (q (ReplayFast.packedGroup 6 0x300c1fd85b503ce2ddc6da8dbf0ada357c6d4807b028a05fc3ed88570872145c2948e0f1bab1a8c2804db58aa236d43224da58b5616a49c78d2d0aa2387c6d28dbf1b5236d62d485ab0ede07643b286af1b824c2c5bb8c03028a0d448d487009b4b16a42d5856d07a2357c2728aca995f0d4c44e4c5b83aa073c0ec85ab180e2dec0a280b9035e01e465748c79b22367c3578da0915b2b3c3578acc915735542708ac2913b1dbc0e781d90eca46b244dc783098a153a44bcd571ad61abc6b448958a86131c0f948938862377a447c01100460552438c2ed0461217e6d186af1b49216e14794d28ff3011422546458b5216ac6d446438f4616c2309cde90a4e38522f1c51f0a5a379a2ddc61d0bc1169e34687888b4748bc06e43cf8b5a16a404f8617079d101e32e83ef8f3a4e320eec65b0cbe4c2c91780de816b19bc90a402b80864f9a001ce1f016a17cc0158e1d084217cc2fd85c70b8a178c2e185a91bda000c70b84350852377c70394a903ba168c22f8e190e82147c0ac8db483bb385c21a8ddf08424c9a0acc79d0b61000e21085c700060564708800507e5056621083f3264e003c6ef924f085614ec70340038bf637b42f985c70b8a178c2d685ab08f20fbc2d184a51bc638641408035112e1d0470881590fee1ff43fc87ad0f7e226c45681dd0c8a190c29685bb09ca37ac06192510006101c703415982f6472c6f582d102b1168e23c8e0908aa217c8cc88991156168c7088e1909621d040ee91a50a5a09f46f58df124624adca3745a39c32116e24a8896887f21b442d44018dca1c4a1f6c065087d0fa600b8154818f040433f82ac805702d470f845b1bc600ac70c85e30be617ec6f680c71c3a12641f4804f07da37ac2968d3c87d3126444b8e110e8216b42d483f307d21ff4438889b09d2168c081851f1bbe110c70b43e9a39605ec168918d1bd5031e70e84991c32069401a82810b5a16a43a091910b4e382444e87c1278237c4922839318b500ae2fd8ded1bc600d42f98e1d050212642d685a90b560fa41f78613034a38643a085a7112622743d687c1018e00ac06280031bbe0404200964d1c0d184e6f18e1d0932378c70e85ad0b52386425888971c22184c5e9845f17b1184e0d581331bd5116e05a85fb1bda17cc70e85e31c3e16b42d4804b08b611e42528e191c121d0422a885f10b6466444c886d1156169c27491a5034a040413e80911be1116e05a804b0be6387470f85a90c2606944478e190e8222542d38093014e224c704919908b522562d685a90e82169c44a886d23ae13a2447c4951c31184e05a804b0be638742d685a901c2024c0538e090c2611fc1e7885b10da223c27448bb801a021a05ac0b51c05223e08080de908f1dc42b38d3c8fff029c06e47718b5635ea22bc53b0a010f7e2b39200822f16b42d496bc816b387c05a81170bc61dc42d685a903aa073c3b28ddf1c32123c29488c7108e210c4268849108a040408191990ffe22644368de303ba169427395c31c3a1a0c0d288bb1166037c3f4880d094e06b4704888f08ae027c14240b59c3e045c2f180b524fe12441ef8849113238640eec5a92d8502d6ae196c92d5e5a74ae1949f108621343ff87d3233201cc05a8deb0bc600f46ea8e110082527c42488990b52386429485a5034a04ca05ac7710b5a16a40e781dd0eca223c34188bb0f92041c369827b016a21046f884571be60dd49228e089bab145c6ea55c39c3a17d46f6527f8a5238626eac3e524fe13ce2d485ab0d2a13ca423c5ad09d2211c1ef41178b9617242f185c30b5216ac2108e03086210bc2118ddf1baa385c70394a9299a01949f1853b1c22145c34a84f310ee2124ae180f32d920f9c8de8029006e37ac6f181172d815b262478e18ab87570c0448de30052124c1f348978b5216ac34a85132d92225c27956cb9dce0552b64c5a90e82144c2d156c7814e009a08bd5a5022e570ab62c017249d5b0e3a085a2ad83009c08b812ead7f028405384cc88ab16b42d4861308a910fe21f808cad7b026c22b56bb80860232b5cc3512a615ade3d385b0ad6b1e9c90256b3809e17ccb58c4a3109d5abe2d6949f108e13a2b4ec5ad2d39564634c82b888b7184c22d53fbab224fec26656ad8d761b04a3b56ab876a1b9c3c451ab8aca46aa8d9c1fd00f246cab54c5652a05114e0578452ad4b01bcb5256a78f4e19bc2da81e5099d3d3e7a782e305b23dd2a96c0bb2a59551eaa38e50ad4b182c20d535986fa4d627a7cf4f05b63f9ab51c07915b54cf60c5933d25e55a86b508a5514d21acc4e456a1aa6e294c35889c0aa6f1abca9b46a38d4e1a8c3c4569f9b06326c3588d80ad3b527c42384e6ad3707dc0fc8a74ad332d0c03c8aaaad2f13b4423c86f108d5a5634e869b0f115a4e0fc80b7036513de34b812b28ce21e427b56918e5a0e1a611c20109b6308a946c0eb25195a3e3f1883707755a1e37186e10bc133ce1df81d710721f649ad4aa1965a1544550834d0ada15a46778cf302ca5a1ab46c61f28dd5a2e1fd8538a72708049c956898db6157438052038812480c790c1ef099d2166790885907fd4e4e9c9810cad0f4d6c3ec883904020eeab42c1650db61e541df88390fb222044669479270e146c37e550d82ca1574a86535b83fa4d6ab41c761077d5a063cc875cacff10249b754dd8eda) (q (ReplayFast.packedGroup 6 0x102408b43cfaa6205149368bd883bb0cbc19f91c119a5045e001869f0d42171c349811708f2077208bc5a90b5638246f98e11025613ec43a885d08aa0f3c08b8e1d1be24d9c6f145e387ae17dc8c983f10022383a2ddc3d70be216ea2c6c4911c0511b600185f10bee11fc05ace0b08f63812001c0b5000616c202cc7330f12133437484690bc1000e456885f016a000c70f85ad0eee1dd43d3940f00b21634a4885b303c2078c105858b0b12412c2a684fd082237fc6ef846d111e178a6ffca3b1b2a2afc2f084e308ca35ca23fc47f092237fa2c6c58d016a01643d38e1f0b5a16cc1058ddf1a9236542728abe8b1b02d402c80031c3e16b48c9804f0b1a178c6a44059915a217c05a80032692184c1f880b5115a0164309c7790eee480a02cc0030f4e217c9a4879d1c2a4f6470f80b5115a1de430991751c3a357402c8d3c9c2b387c00180b510be22b43bc93490c26132420483f122ea385469e46138c26132420483f11bbd22b642f80b50b5a16ac4568e170f461e9c6cf8dc326922b366c384e31b962b3270bc0b50b6122b605a85b11c3e39cc3578e1710be02d400185ad0b561e9c3ce8da12692362445692150c27184c6ef4e738b5a16ac6c8885f2692385c05a80030b5635ec2d887a70f3a36ac6d784e30c6a2b0c90a93d91c39385e05a87790b6122b637a86af115a138c6e2461388be184c42747f98ff2213a0cdc19b004d11b627f84fd0bc211b40138613809e178e2f186129bbf39cc70b458d816a000c8ba83f71bbe10d470b44c783d6131c2c65191840647fa8c6c33f23553c86b1f86e52ae52fce97383be912f152c0f185b290bf02d42d485ab10be225c0ac8dc0912f02d42d585a910be387c43b87a31b7e1abc6d44877a40216ac2d48d2d24d2300c43b87e3106e528a43bc5a90b562ddc0ea81cf0fbe36a242fc0b5112e387c43b840917e6190c42f4bf3816a056243bd2010b5a16a479081e303ca081c2a696750f06133c6c98d1b1b462d945f981450ac621da790d63f0b6e1ddc3bc879d0a9a3c8442f5175816a36b244bc0b5112e372e10585b29b5b385c2178e02912f02d470f85a90b621e8c3d3879d112e45d46d684e51b9536b66d68d569b9737243578dca90bf16b42d4885f1b2545d65628ad10d5e2b4a739c5231c05383e23085e09c0f132426587831aab07bc2a74c5b8992132c3bf933490af16142c3877f26811fee06a84ac824b04948e5464583424b4a0eec3f11c2902d60ee85ad0b561fec322856d10ae316c6c88d55269235ec26f88ab016a36aa6dacde10b5a16ac6b28da12692362426f84e11b8a02d45674c5b8c8a15b462d48c78f4616d242bc7fb10ad19163fd85511c3e16a42d588c71b7e19145bb86af0d663704659930b180605147038351072e34b2463c7fb03ba387c2d58de1118e4d247078db4918f16b42d588c69bc31e746f04e0f83ba383c70ace0908f6380a707c1dd0006213c0258de3090238226dacd871b121abc6bd47fb8006387c2b38db50ff5217e2d685a910bd3786ae0963a9b5b2b142728db08e671cbc39985e0913b1dbc0e78b5510a6342a3fdc5690ace000c2d6938f1bda1fec6cb934907e236b46c047fb8aa215a49c78ded0ede16b40e787fb2692345c4298b608ff715442b38569271e1fec00183f11b5a2d5470a8d0a88b719bc26641dd8aa2116c0ee8567271e15a444e47fb9ab61dbc0e78765168e1fec67e489d80060fc470f8de11b6a380c6858d3d1b022d541a8889c9bc3000c70c848f092e380c8ba8de29b5b38642478e0283bb16ac0ee8dad1aaa116c6d6877103ba16ac26f8de1252e22aa6f0c5ab0f4e36aa6d6c1dd18b7000c6da8e1e955f16a42d5856f0f4616d494b820716fa357c5578bd708d602e42ce8de1259e37a25bec5ab09c20f745458a7b8b3a38020eed38f08b6154470f85ab0ada077468687711b0e2d5c1a88e731c0d07762b6938f1c1e116c2a880031c3e16a42d581dd0f4e1e7453d8e7316fa36fc6e18dc708d2166c31a86571c352df62d586af16fa21dc6984a7b8ede073c2d58dad1a46214c5b641dd8ada4e3c2a8876f039e1d942d581dd1b5a348c3fd8b6c83bb16d410392970ada383c22d85510006387c2d58e7303ba2b34603859d18b507762da8207252e16a42d586af231a2ddc53d8b7d15c611a405c872b0eba16740ee8de0a31b0d4c7034e738a5a3862707c45b0aa21dbc2d681cf0b5635d49c78d191bce367c4298b629bcf16ac2d687a30ada4a5c6a584e11581116e0018e1f0b5a16ac6f3845f08b6383c6cf856d1b6a3642707ce191bce117c2d5845b0b5a4e3c68c85511c1e387a70ac3511c062276218889c9c1f36442d585ad0a5a2d8c43bc3511c0d116e22d8de708be000c70f85ad0ace15a46da8d9688b7379c22f85510006387c2d68e190ace4e3c6da8d1716c2352422d88769c0f1dbc0e781d90eca50126f6c5510ede16a40e787651b662dbc3fd8d249bcf215c9c785671bce15440018e1f0b5238646da8db308b62dbc6ab8d2510ef38441a8853b113a10ac70344f39c0e108c701445b9c3e116c2798e1d10ee128c25388491c06378c2f58e72995f01fc6574deb81e6133a6f3c56910ad36d670c85290a5a380c6f58da5809e464a42bc5511c3e16b42d481cf03b216ac6cd938f1a5a36946de922f26265a9c33787a71596) (ReplayFast.packedGroup 6 0x232a02cc0b500061ab43b785a9039e07643b285b1252e4e3c2a881170ace15a402c8ac514f22b1c5568aa526920d440ee81e7a9f201cc44940598b6a079408b885f0b6215a42b381e703c215449c780b500061ab43b785a9039e07643b2874326924d2c0ee840b108e284c271846d1ab217c433780588817000c356876f039e07643b284e116aa342c2058d808e8734945b78d571b66102e03d8742822f02d42d485ab1b524a5c05a93490816045c3b8474386a253e2205c5ab1585045e2da81e1269602d494b81e703ca000c2d584e3149636ac455866f2d4e2accb4a929f099902d600185ab022e1f5c05a930b08162abc9c79297178e2a2c57184e306a230143378ab30e85102e08b87d7016a13ec00186ad08161dfc2da938f03c2206c9a585890d3e493c01194770bee21da40dc76f0b52073c0ec87650b5621ecab18b768817206c08b87d7016a13ec37a80030b6216d49c781e103ca079c26684cf2d2a15bc1eb840b087a21dc43d872b08d21624b3d85e090f716a42d58d2d06a22dda43bd38f000616a40ec87650b5617e42f894df08da21dc9a48cb31a5a51145bb487783b21d942d58c9d1a1a51145ab481b8fae045c001876f039e1d942d5881b0bee17c443b9349271e11b40f88d0c90ef02d400185f90bee17c4a6f87d7022e1dbc2d481cf03b21d942d58cb32a9e2dda40dd38f0e8702d408b80030b5216ac3a18d2d140628046f08d5f08d216d434d85e103ca181c26747438ede1f5c3b280030d5a13ec37e88d5107e073c1df44fb8aa216c20f8c6ad284616c441c855128c902d63eb86f5022e000c2d586cd18061b2434e869b016a07c43c483b1076a34c4672833910ed07c62d580b5022e16a46e093491b1219bc6e284e3252e2b3a05ac0030fae1bd460186c90d361a7c34e869328e21b3416881170d5a1dbc3b585a90eca16ac05a934924da07c4557859b159619bcae38c050c6a138c3a18e131bea2a2c470812b271a233427d855115c61bf443d833f10365642565d26d0ede1d942d5878923c60ec41da81e7177a2f1c5d985b72a8a0ce42a888e1119a555a0f8c0030fae1bd460186c90d361a740f88bd690ef0be46e8458d867255f20f8c1f1016a4d243378c032b8e000c08b86ad0ed607540e78765113616ac5bc86351c3907c605a9349022e000c356876b03aa073c3b285ab11362d5a05ac7d7022e16a42d580b508f249b45578c09180e484c69640b580061f5c37a8c030d92175408b85a90b56361405a81dd109e21dc006804b008a10f423a961909922b2c33784e31b7902d62d481170b56361400187d70dea300c364869b0d3a1754636866f0f1207c42c68dd3016a4fac2498dce98db16a42d58d85000636f4a0586351c0a124c23d8de523de382a604c5a90b5608346968c07ab2a2dda601c0030be217dc3eb81170b5216ac2da938f08da081c5578b7d26922ddc69695951b812df66868d892b2a2d5a557c5a90b56300c9a48be495431a7434f918494f7239c41f83c08faf045c00187d70b6216a42d5856d1b7e2dec9a4926d1b0e301c2ce814514f616d46f481e1260a057253dc5ab180e2dec35687651b8e54bc63647d7822e000c669934924da07742d88aaf0fae045c2d58b5715c60f7453d47d7822e000c9a481dd0b6249b42d5856f0e0a13cc44993e30cee357c3eb8c0917ca166c1ee8e008faf000c3828d5f23c649b40ec8551039e224c039814502fe1f5c3f185ab252e4e3c5be8d0d154236242cf92789abf1cac5ebd4130f112abe001934903ba1ab43b581d5039e1d942d58d3f17ae2d240a2889b155e36d2669c1170b5216ac6af85a9022e16ac5bb8cd3252e2b2a669c11700061ab43b585a903aa073c3b285ab09c213946c28dbd24da19bc3488c030ca6226c6e047f98ff21112559c5f10d21224e4498e02822f045c456c1e50b69178e1df942b0df513161a994f888ff172c2ee86c8822f045c2d880032692159c2b481dd098a178c23f887508d916366e984911bad11fe00181dd0cde502c236c8ad0b1a386a05ac4cd08fe11b433795c70169178e2d885690006131436685e3022e4d249368551271e2acc5af8add0b3e3862559c0030ede1dac0ea81cf03b21d945598bc119270d44a674ab38d5a0514a98832f067e226c66f8a7385e2470244dc59f26721f7a262c5e30006045c9a485b10ace07742b4926d0aa21ab43b781cf03b21d949c78de10b6a4a5c0f0815d0a76133cb5384c514e6226c27194e917a2558c5a1489b97b62d3444d8d0294e72a0c5398aa311370514b5c45e38006045c9a485b10ace07742b485e3113616d494b81e102ba14ec26796a7098a35146b684e31565226e2d881170bc6000c9a4856703ba15a470c85b5252e079c44d84c52d2a1b242f88691115a36342728aba915b123c24a8e04913735142cd8d7090eb17c442bc85d0d91178e265853b10ad07762fb83f0822f217c2d88003022e077426684cb0ce60f5429d840908aa0f3e2fb9193002217820eec5b10ace045c42f85b10aa2000c2d485e3079e14ec279856903b90f3e001811710be178c22a41dd9ad22d2c1e781dd06960bc464943cf8b5235a400186ad0ede073c0ec8765079d217e33b8413099d131626284f288ab380c70885111c31045e22a811690bb5054b4a445580061a7ca0a96952af6226a08bd19f0996))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c0f0815d0a7a357c6f083d725be016400185ad08ca131c1e78bd312aa2a1c35f84e517e9131e02c80030b5a28ec6a48abf0d7e13946ca446580b2000c2d68b45125e29dc35f84e516cd0f3e22a846d0ad21e74234939703c2057429e8d5f00061b1c39595851bc211941eb92df271e0164356876f0b5a073c0ec8765079e16bc2638d508b5f11549cb81e102ba14ec27943cfa3260f3ca4d8679055111b6234938f08aa154402c80030d5a1dac2d681d5039e07643b285ab148228fc6a58d911a3215bc3d183d124da2d8c5608bf109ca511444d8d9d194e368435f931e88d316bc02c800308d2081c985926d032e2a8436687750b161b242e291f3060a071a234c5af271e115402c80030d5a1dbc2d681cf03b21d94234879d0e5616d40f085890bc61d0c3ad846c8e871a7c2fb884f03ba003c2b3924e8bc72f845a98d731a12131c6bb44698b5e115402c80030d5a1dac2d681d5039e1d942d5846903ba178c23687d68bc717c4a0586c90f4e1a7434f95228b5f115402c85ad0b5615a46f38d748a9b36646d38d21098f0d4420544698ace11a222ac00308aa131c0cfc1590bee16cc2d881e10f464f740cf445588aa131e2d680590b52480468d85b116ca1e8c2f18da288ab36b4900805900061ab43b585ad03aa073c3b281590b5e17242e585f10ee216cc0f081e30b62067c23687770eea1e8c2c5874309fe131c2a684b508aa35246a98cfb1aa256545a24455889a104422a47718b66000c02c85ad292236b45e9844d00e648045e185ab17e21ab43b781cf03b21d940f08adf0ee246dc7908ad717ee53e42b18bee8ee316aca4880590b5a2fc427f80030b5e01642d694911b5a2f4c222844d00ca17c42e585c90b6211b43ba8be10b16115425a474382b2016400186ad0ed616b40ea81cf0eca16ac3a145afa922056402c80030ed616b40ea81cf0eca16ac3b8884717e236846c886ad0b5d211e001869b0d3e1a742a581e90b111f5e2638be08ee3056400186430d911d0e6c88da10b5f226c5b144c79af22d4c44d8d7288d336446d08b6311362fc20cfc5890eea16c20cdc19f0335115601f96c6881705142b1953083cf1d6c32f411794f61d1202cc117098e016400187a30f4e1e749a4934308d2102c0f3846d0bee1b220f3c11700b21d0c9a1846b0b5e15449a487a90f3a1e8c263877b0eea000c356876b03aa073c3b286c90bee1dc42b387d703ce13cc29d84551b1e2d746c0889b17d5115622a889c8faf1d0c00180590eea1dec26381170f461e743d485af268611ac3b885670d9217dc2a893490d5a1dbc0e78765032e22542798d4519f253a4a134771a69216ac6c38d7b0ee22abc0cb9185260a493c21681c7001e03cc06e47718b562df23a1c117269201643d485ab0e861dc43eb8d0d0b562d5c2f1c3510bc51f5e08b934900b21e743d387a3098e000c364940b0bee11b23b8c743022e4d2402c87a70f4616ac5668dc28e87000c26380590f3a1e8c08b86c90e861e9c9a4940b0c260774356876b03aa073c3b2949108da079e5e88d471686226c69e411780b21ea43ce81e7065e045c37a80030b521b3443d8a7310bd079e08b85ab00b216a40f387a90bc634b20f3c0590f521e7408b86f5098e000c356876f0b52073c0ec87650ee215442b386fd0d9223542fb883f0fae2cec0f38d008faf073c3b283be8ee301643d481170b52184c3b88d010bc7000c356876f039e1d942f1477180b21e7408b86f5098e1dc4001411780b21ea408b85a90f4634d41a68b80822f016408b85a90b561e8c6df411780b216a43d18b811a6a131c02c80030b521e8c3ce81170c2635a43b8c7430d91045e02c87a30b521e9c6e4879d1b9a131c00185510ace35a408b86c909be1394abc85f70be2362c56895351819131e02c877b0ef21ddc00186ad0b5217542e385db0bba1a7c26387a30f4e1e743d487d70aa216bc42987710812105408b88471ad237346e48b811a6a137c272834d1b162b44abc80f3242a3034231946923ee4ee47d39286908f1f5c00186ad00b21a8426387a30f52154442985a9108e0cbc8e0885f90be0d4419c8b2090bf2cec19f8cc8908f01643d180030fae1ab426387a90aa2214c08b87a70eee1de434f877108121dbc2d481cf03b21d9437e88d30fba211c59d8d331a0254c4a7c935b09be05140398aa71a1e51a45e448538ede16a40e787650b5634b46df887b284d1f5e02c87a90f46131c3eb85ab0b5236fc6968b7710f616ac2d488530ac636a2429c003108f1ab43b781cf0eca509a3ebc05900061a7c3bb8896898f01643ba877900061a7c263845f230a16240f081eb099e171c3b781cf0f461e9c3ce87a90b664f642a8881b08da1f5c204884715ba2f044298bea908f000c2a887d70d42217c8e0832f10ee211c6c08b5d2af2344a423c55100061ab43b781cf0eca1bf446a883f108e2d6cadc8b32908f154400186ad0ede073c0ec876529f254c403981451126211a43bcb5f1b1e32bc6a3485f8aa2000c35681cf0eca2edc42f8d8316be363c66f814506a255da42fc0030d5a1dac0ea81cf0eca217c43b8d8111362d7243bc5510ede163444e485f99b63374aca8b1a903710f40ee47d78b5635ec6c38b7d17c9131e26484c709991dc66aa84ce8e87000c2fb8dac881717c432b41178ad237b205ac6fd250a) (ReplayFast.packedGroup 6 0x12cc4fd8639224d35de2e485d707a60f5c3fd865a89670f4c1eb80d5096535d618e824893c70f5c1ec89e30c8a286a6afd20f28e9355631b93a489bb4e3c26e49c7a4ba56aa4c4d0f107a60f544c489c714420884aa34cc98f2646ca4a7c9591992253a698c8910fd61f7c4934d218042004c06e44dd920a13444fe8d3113f6135c26e8d211415137648284d113fa34c44fd84d709ba00840099313129a036c05c85a11e55354648289fb09ae34826a5d28901724a9a69bc3d507b21b7436d89cf26fe280a698c4dd1a5b4c4c01083d300260f5c06c84ac9a4327ec482802100260f5c9858de1129a036c50280b92b9d346e2b6815899cb1b942b4940e89bb49744828ce5140e13444fe84dd07a60f647458ea11d4614444ff4d1987ae0f646ed44d18cf61342687c9e10e42191450244d187aa0f5c07e84d099cb241403c892699bf146c7cb4cdb87aa0f5c33784d099932454210801b07a6004c47c808900f633246698e8f0a3238f2669c5150a2238da666d5c1269533261e983d91c763aac2958e8c998b0d44b424cb3832e4d2a657c59b0b1e298a653c3d507ae198c33284d11479327633784c899274c4cb2b4c8987aa0f640b18165181931b615e84fe881717ac2054c0d93ae4dfc5264c099d62477409c815c980f1a9c2804c0586a60d3c5a04c0386ae54aa5fbc7890afa2b425facf8b214e14648624bf1978e0caa5e9c2bd06cd2f1e30386f127c52f0e3a99186977b3ecc28c91448ee33d3c3b84bb7841658fa30cc6190c361e22588cba915ca05245884bb38b8a50022a5c16d26f2152c2db4b7d890a42c25bcc7830ef21c6a5bbd60b2c1a40125b7c6bb0d8217822a5c7770a95147e7ce851f1f2d21de249803707c50bf643b8f4510ee0bf47964b6791da0c1e01b933085fb21dc2488f0c85f70bec5b3830705fa43242928f8a96cf148c2978fc0860f3f34292916a85f70bec1838b6696d703cc076847296cf432429190d296cb1a5c15d4b63a17a124c77e4b37a71e2cda2dcc0370132030c3dd87c1100e213413385b907c52c862ae816523a6543258ed567010d00161f9800507e12b8e3d1856927192a4e549807d00fe29b2549ca9300f22bc256fc6f12a111dc63b89008940343545008f0095af54b45494629815e18a413a4ad18d46141a2acc6db0ab21c02567c59903952b3613880f727f52b2e2e285d50da1228e19b93068477205c10886970246228c3d5823b28cd2b1e35282ce958713749594ac1817a4c421b7c25d06dd0db60c5836c957f0a548fa4aaf86ee0b3a553c20b014e48543bc87870cee53f49c64aa18c72579a545cce91705043e147911d08b9042608481cd021d2a1e3c988391076233445b94dd0e0129ee1d681630fe129de3c8818d0b324c42160c6eb06560cb41608366949715b49004a3f8ece0dc251dc78f2b95284e12282430b9a5162500c27f20d927e613880a98152567a4aac35529ed04962f48124925f580c7c0492d846a333245dc34706a60502455d69f2a6e54f244ec443264d225e4fd89f9004d2256496892b004d224e449957516b9224e1a2835116192226278938690ff060c43dc1ff264904ae095959090ef21dc249849f22a121de883849921d9217e30e847490a717642e5865e8c47188c7798ef708f63bd2311c6232142120484f46238926188a423c493006e0f8c99780c08faf05d40dd81f28f7b17242ed8a37145e28e451986af0d9244ea3bdc4ad2cde12d223fc47f27911dc610f8f4f21260b5c7ce476f8bde429a3b5c493093e407205fc035044e1ef405f47659e5212642488f088e870d3ca7046c797060d3469b4125806a0a040924657869a2e1a2f1c6390c7a36e22d7c5af0bc6361c2ab8b5c8bc715542b18b568b5f2d546bd855d1b0116362eb85c90cad15e610d965e8a9b0a046204537876e1e9c338878889ff1b9c19442bf857e0c9227cced120e2401c13d8f0e89e70144263c5fb07e911fe1dc93c688db38c408f4213842602643d5446980a2598a232c2112061115600a88ba8817145c27c90572bfd0f3e3c8834511ba20e4a94883683e307c47bf85171ef107c62978519213507663a287690d0507562c888f0839f1d843af84f10a6e15e4444887e80b30edc33c8788800716b400180590b5211542d58d9b0ace35342a885691b4632bc5b2400388aa154402c80030d5a1dbc2d681cf03b21d942d5938f03aa159c2b68d911a32367c5b1835108161bf45f888d5262620fcadc8d9c83ab4e3c22a805900061ab43b785ad039e07643b2846d0ad2075459a8d1f1a2e07c45e1840b065e0d2c19f8c8914e633120f8c5ad00b24e3c0ea8cfb08aa11b42b48003261649b40cb8aa10eea1624364853b0bee13ca0eac45508da15a4234938f000607541039313261649b40cb8aa108fe1dd43bd934b0b121b2427f853f0bee17c40f984b501ae0354b2a41d588aa11b42b4938f00b2000c356876f0ed616b40ea81cf03b21d940f884651b2e2fdc1e78b6888cb11542a880590ede16b42328c9315bd119622a8569271e154402c80030ede16b42328c9316c1119636686ad0ede1dac2d681d5039e07643b283cf16d655f42c6832f14e62c721e7c89b0a9907c622a846d0ad20164001876f0b5a073c3b2879d0e564e5c0f0958502ba14ec1e786cf0bee13cc6a8956903e10f3e3ce845508da)) (q (ReplayFast.packedGroup 6 0x4c1eb930b121a28cc0e480e1091107260e4890d130b17242eb865a921b0f4c1eb8a690959072652784e3130a137452183d307aa0f5c985895b0316072451995550b3a02f4244875b1e2e1acc4e2839702ce48bc3ca89711219288e278948292bf1b6c36e8c0c91133ecc28b8f9089c7138c4448d2d146d24461ea83d707b23e947d584b91f412226271922f09c61374523891109ae11e4010801307ae0f644af8a23224211442438a6111123c9a4afc4e309ba291c48884d708f200841e9801307ae43742288a611966257c06d80b91e09288e2718a530bb600942e4801307ba145c28c8a23088e159c52d84f114c2346498986c91aef05547d94d518a2e3cc26a5c63725d5138e1e983d709c612b4b2b8a698042004c9858a65a5be0362271ca6514a600840098a3714d21e7468c930b252e29844af80db1222163c05c84e31e5529a62ed85c90d9229a269bc3d707b24ea2534ca3714ca294c1e983d914d216342cd86351a63456c881851722e1266e1d583af1335343e0fb81fd11f128161ea83d90db62812666cf4b1ece0b647b84ac3811a51fa491c5db0b92175c2e883d507b21b6c36e893526fe248a49ec8bb127a0d2448f4a578542059a520c5ab0b52295a505d22f2cad28261a8933e938311e42e485d707a60f5c32f89c08013026c00449d387aa0f644e9937f1481134e1ea83d902ca058c2694a058dba134a501c669286127f63328ac2938f0ff496a46898f2e1a222a9c9fd138e280c49485531265280e2ab855b142d271e5028a030aa2271a223c3d307aa4e8422349fd93fa29342a885db0b92175c2e889350ac6158452d8a19138f559c4e34a078aa24e62502c55d0aaa24ca501ca530aae24f24ffd3e52cb5111e92e844693fb1544a07877707aa0f644fdd4ed0a9127de7ff906d04f63c024f0c7910779273e39087910e8d267e1d483af0396264a4b8c0b72621253601085d704ea43c41738ed702324972493c2e700360f4c00983d51c91241618283a6912f1b9c193481f839626b22efd1470846445a24ec49d08420b9c00d801301190bee79c82fb21c2122c784449d8042009400d801312e6120e1e983d508890bee241849d1e390b9e1e983d51e46207c17395ab112e177c759905904a2093c17d9028912f3accad583d507b24dfc50c82e721e2225c482835506ae059c4948a2303fe5a1450b4905ab56225c1ea83d7216642b4741904709a242e4507489784a640a217dc2fb142d207e1e990fa85cf56ac1e989bf112e0b9c482900285cf56ac44b8927129a26fc17395ab068e24a2173c3d9112e40841738517142d0b9e44b8ff907b240844df83c302ce25c4173881f133e20e44838e63274228824cfc079125125c628c8a16929b3934493d5ab137e24161108974912f17240098230911b0f4c1eb83d921c2145c89448899966036a433c77d0eea1c5a3fdc2ad054e0ee40e547f187720ab2285cfc30a32455a269c9df26fe2972255c3d507ae56d20b3c16714164b7c0e582ab02ce282c00d8013004a008425588970393194c0e444b38aa2142a255c47902ce282c26e8d5113f9059e259894d0e76324c0b341c987a60f5c2554167839212cc4a68cb3140a1cec4fd8167140e163431a84d3140e1e3c0e5899f07a60f541eb84892b6a02cc919890489a7163450389fb07ae449c4fe4167896625344ff89fb19662814103873b0bb617241eb83d909ba27f42288d77247e059c5018a090d9213c4357912c839312cc4a68cb3140a081c0e484d313f616544ff87f109ba27f422892bb1aee222c91f81671102249c501888914111fc6259894d09a627fc4fd8cb3140a1cec1ea83d707b2281c2c68635224e27f470395b51406241427884e32285134e1e983d7124e07f43fd8904896727dc0e5899f075e134c4338a091a6e1e3444684b30fe223a4414938912e11fc62d485ad140a4d244fe44b39b0a27dc1ec83d713c21914502818d10ce28243c68d370396267c1d7888d0b521dcc25987f1139e280caae89fe939f0f541ec937f139e058c49349f787ae0f643918d0e911b072c4cf83d507ae198c33484c913f912ce0e5899f07aa0f5c07380eb09662412433c1cb133e0f541eb8d4b140e339450189ff199a28146989291120a2234ab3886713ee56d495189fc999b1e8c6664d31831a07e469892909a97134c696d22f1a59134e39d89fb1af2163426e8d4b120a361c504956709a636226c3c73b1af2163426e89fd1b0e27fc1ec83d70c8a27840e5899f0cd216b44fd85a11a6e557a6c4c9ff034a00941e980132ace27dc49381552ad9352e1ec83d70e7635e42c684dd13fa361c32289e10396267c07589fb0b4207e405c84d71a95361e50289fb0b42072c4cf845123fa223443392fd09ae1354482922f140d35e64fd81a507a60f5c4e0d555091113761ea83d7193912ceada89fc839735e426e84b305360e8c6bc84dd09660a6c50589c1140e1e3c26889fd129a009400d85c90042175c1e9801307ae0f643228a050b324b3444b89710cb218dc25780b3039636160fb892693830a7c26e489b83ee2724b50889b138135e696f84dc9aef27ec1e983d713ee134c97744b389ba0a7c26e829b1aee13444fe8a0b140e199425989fb09aa48446598a048967175c2e48659096535de26e829b07ae58e4502897109a227f414f8a071aee) (q (ReplayFast.packedGroup 6 0x17241e9801307ae0f6422886451a3232cc36489f30d5e43bc8a285191aed114617d84dd09a611e427185db0b92121436484510d5e163401080130b4516361e988830b7911465318451149112160e482fb09ba12144f6845113cd121617d922f093a134c23c802500420f4c00983d72626036c473937b07221d6c0ad84850a2e337a24ec4d30392163c2ce88311a3227b41c9895a890b44142438f4286731b7419c86fc85f70bec1ec83d7039212144f7864509a611e427185db0b920f4c24e911126161b24533858d0d5e458c8a2849121ed1276242849d1152291224ec2fb090a0f641eb81c913de191452f84d30aa6176c2e48451093a444443288c5111a1b24898486588a20f4c1eb8567183e288224ec4d3090a0f641eb81c913de19149d38a5e85f711e4010801301c212141ec83d7039227bc3228a5f11e22914228895d09a6154c1e982fb017a1274432911121be124c890486592ba00941e980130ace055449c886514410bee24283d907ae07244f7864512ba0bec26948f1890a0f641eb81c913de1914255895d08f200841e9801307ae0f6406d890f017222a48888f071e3611ec79348a987aa0f5c1ec8e0685f7297c2c7855307a60f5c17d88e72a2e44442b38a209107121c87745bd87a60f6451b448589a611e427185db0b921214364858d106216f44418639131d20c623c897b0b3620c44b0448588f217242eb865b090a11e41e983d709120e4caaa44859a32134c0e489ed0b1e23c445483d307ae0f6489590f3090a456a454c4d3039234644f6858f09e227ac454863912d922a61eb88a9226923c623c898491cf0f4c1eb83d9225643cc2438f3291530f541eb83d908a2381c4f3488387a60f6469845bd8d5e56da269c4d314aa07244f4839309c616f4528879309a629540e489e912b20f641eb8645149e0e340b387bd12fd16f64bf84e30b7a1e542698a5507b20f5c0e489e90c8a293c3de839312b11ef60c68597158116f62698a55039227a41ec83d70c8a293c23c81670542242c690839312b202e426e8a3d08a2135c78c44d389a61cec4e044d38bb6172439d86c907b20f5c0e489e90c8a293c2ca89590f7a0e861c796a0839316f41d0888311520e842de888309a6257c271878d039225646598a4f0b2a11e447385c90bae0f4c32f910291cf25646598a4f0b2a1c8c47392bf110e236c9aa48e792b232cc52785a90e460eac23d8451147a134426e89ad14a2199c98048a98c7a25fa3dec4790b921ef2445c15524cd220e1d085bd0b36138c35784790bb617240e486c90f7b175c1e983d7226e4414242865f22e10e8644183a1196607241eb83d90f79220e0e48c9307430e840e4836907450e86012801302aa134c1dc81cb128a25642ed85c903921b2400d83d30ba20f641d08949049655021d0c4d3122a176c2e481c90d9225641d084e307a60f641aa8353125d0e860e48369271e0e822dec4d3039225843a381c907aa0f642de937f14ba134c4b084e314aa20c44418a6311e213c44458881270e24fa441c1c909a632cc4b04831996632ba2dec1c909a6258465981c913be134c4b08a550b7a138a3a3cc93147116f653185bd0f26239a2dec91313721d1c0c785a90b7a28141d585530ee622a4418888306e6288c12f8a5d093a159c49f892d1455244e50284d10396292419c8913106a0efc0ff893e922716a42de83ab114a1994473d31314cd16f61eb83d90e3e1c942de8a628e8f19a43338a4909ba299a269c4e30392239c3a3893d09a61e4c489493d87ae0f6438f87250b0a298a269c4e307560724473874714aa24f450283d507ae0f642698a4909a213749a489b914ce381c5208a630cce294c52e44d38392239c3a384d3122734b453344d38392239c3a384d31416244a269c5ad09c607243a38a05075619940c581f901d248d4269893e927b0f5c1ec8593127a298a3a3c3d707b21d1c2cc859f149e24f69a589238b0a078444dc7750b691d1e3a3889b1265247e1ea83d707b24d2470384c91482198c91a489b8e8e257c271878d0e46062c1d5897f113626b426881cb147a28244b885ad106a242c45280f1194e0a7c528489b991207dc0c59389105e1fa49f99693147a12ac485474789c61e3439181a50bb617240e486c906d2009400986af0e8e236c4139391055e055444d83a30786298244dc4e30d5e07243c687230e8e23943f488e1119a062c2a9889b26ae24f449186fc9137226c48f4a61a1e20c2252dce071491239e0e488e70e46296c51c48e7839225ec47349c1834a27024bdc97b0b42167452a497b9472167c51748e78392138c52d8a39145e1e34357874711b6239c413883f2946072c4d3938912f5296e0d289c1039334640e44a53aab623c2523c4e3121629444eb88f98f264632477c3d307aa0f642138e910a223ab22bdc1ff2b7107260e4879d0042004c1ea83d7261624349c785b5252e059c0f280db099623bc2bd895912ae23e42c7845109ae448a2bdd38f0b2e15ec4858a3d0172135c795457b82ce165c27185530bb617242eb85d10af6060449a8d37126106063ca818091df138c3ca8553004a006c0108013145e254cacb889483030d440c0457b82ce07ec2718795031e0f541ec937f11de0efc41e87e9106606c42bd81451261257e27183d507b2257a51bcf051aa23c9a0e4c02107a6) (ReplayFast.packedGroup 6 0x23dc498892900fa163226ec1ff09ba16a603f8079120d1376044855307a60f541eb8e791cf639f40c287db0f8e137450784b923e2241a2d1c4bd01b615b4009801b011a43c414f90471cb116361fe8e7a89c739ec26ec4231cfd134e06d81670f4a072c37385db004a17242e8956f2a4a1c5417886d0897b154c49340898112121621081c980360f4c00983d5158502260e48089125211461e983d524ba11220e4c08901b6559c4944089865e036c0449567039211441a6833b02ce12144e8445188a20bee1e983d528fd07260e4832f0bb6009416682fb069a036c37385d1039655ba24ed0f11cb112161dc80db0dce17440e581670f4a1c54178956e88a3006c009808d0112109eab380da8113497404443a189724042044c55301120b9a186c7992bb902260e4832f01120c341a68166861b036c37385db004a17441dc87a5039655bc16682f10e29022617d834d0396059c1ca81c91336022406d856b0aa6343c19d89cd13b224044eb8997129216ac0b2807901ce062c0a292a885f70d1c19d89bc81130bec87890470036004c044832f1cb10bee1a681ca83930d340e441f18dce0caa0e4c167071607c44ac8167065e0e2c0f882fb068e07dc1ec83d70c8a0f549bf8a4101b61b9c0b3838903921e940e585d1139227144c9899f12ce270c2cc818d02ca0c3447f82a12ade0de488c96aa861b039c964969285f70cec4eb41f182ce0e240e483d907ae19141ea81f126fe0d1c4e48947138a270c0fb818d252222443f587de83e3176c0e485c90da2009400981550396006c1e985d107b20b2c1258f5f05f60ccc186894703e205147ba42fb8bb6009416581c90b921b44009815513be25244de86b5028a3dfc16982311eb507261c6816681b70bec06d80250036008400981c9121a22520e4c3d507b20e8417d879d084e07242b389fa884f4b7c17d41c985f6036c0e4890d1419072600d80130112114417d80db039200941e984271a5a27945178909072601ec0aa848519a6051471e44278742006c009808908a20f541ec937f05f60094523849d07260554242814507a60f5421385111f3112760e4849d1205114617d890d08a1127603d88ee890b00940098155129d11461d082fb01b60f541eb83d92616381c24243a185f6036c486930b07421144242ca2d01b6254c517802500360084009889502aa0514488445185f6243424280db2616254c0c683a11462346452084e3004a006c010801307aa0f5c26895b50996269c48480e5075e07e444a816511090e8606d8a2f22f2121217dc49d097a258422883a105f6176c2e486c9004a0f4c009893f02aa05144448910897b127406d8746893b0e840e4849d0b3e12f42698485093a0e842cf8c9312b5134e27185db0b921b2417d83a10d5e16448a744bd87ae0f643228cb3129512762ed85c90d920bec1d084e30d5e453a242c0db03920f5c1ec89e50c8a28ca228c3a109c60f541eb83d9090a381c2289313093912161d082fb01b60724271802500260f5c1ec84850d5e27cc51c8a5d127e19146498a6302aa40fc4b0448587420bec2ed85c90d920f4c1ec90ef228a14448a743a185f6072427183d707b2257c4f48a550c8a1e3452785a90e42134c1d08a3d09a213744d68a510cce46721d0ca5507b20f5c0e489e90c8a293c2d480db145e12f450b83a1090912f617d83d7224a0bec2718a550f1a0f641eb81c913d21914527872107aa12f48868573221d12f626983d907ae07244f48645149e16a44af84e30aa60f5425e83fd114a2934464937f0e02275c19f893289a70ea41d7881e890b324c4ac42fb85f6295406d8a2f00060f541eb8c9312b20e8450b8485147a1374ada8a5109ca242a242c0030742285c1ec83d7039227a43228a4f0e42138c3c6895f09b2136c528890b053e26b41d78669114a20d4a518a5687430f641eb81c913d21914527818d0e42138c3c6895f01b628bc2a983d307aa24cc64481f7074228f424289ad03960d4498494e2890b0ebc50143a183ee32241ea83d709a2132c4d680e5075e247a17dc2fb090a176c2e486c9004a0f4c00983d90742134c288888a89a7009400983d922ba14ac0aa8fbc8743009400983d90a52145c29781551f6d0bee24282fb0bb6172436483d507ae0f641d08207262616d43bc84c9093a12e488a85112235127606d965714590e860e484e30d5e0e844f94485890a0bec2ed85c90d92036c1e983d507ae0f64659849d0742441486d90f70ae628cc52184dd2cad121617d85db0b921b2427183d307aa0f5c1ec8485093a134c35789612b26164c87990d709e212e452d8a5c89a70f4c1ec910521ee15cc4ad859f2b2512762ed85c90d92072427183d313e627b43578591220912162ed85c90d92072427183d307aa0f5c1ec864518b627cc4f386af21b511461ea83d707b214c470389d31492255cac3893085f7176c2e486c907a60f5c1ec82fb21be439c289848485f7176c2e486c907ae0f6417d912d0a22121217dc5db0b921b24294848481b7134c17d84510bb6172424e86c9106211e401083d300260f5c91e8485245e4c4c23d80db1e15127624e845105f611e401083d300260f5c91e930b245e036c78f847b1e1512161e983d707b2438c8958517226d114622884d307a60f5c1ec90dd22421444891445189a6072427185db004a)))) (q (q (ReplayFast.packedGroup 6 0x120e4db84830b2226aa241c9b702b62674262831112c61f3431b931313650c464db815b12860e8c044896302b626743c889b1031a16644b888fd098a17740118217043626ac28394a309061f3441e883704fe0a043f488c11fba06c428d8310893b13140ad849d09a612ac04483a289a7004400f8a65093b035424e44d1898a258c0ad899d26264d244d989a90c6e27f2262c15b133a07fc48d44ab936e26c40ad899d0166258c255863713664c4c53b89428957056c4ce879101662b3c4a180d526260aa224ec15b0545120e0ad899d0f2229dc4d8808909062662242c07903050c462cc89ce82b7258c48d8311132a056c24289990046085c10d833b093a0f0c2688991072a250c25584d32a9627da255c311132a246c19d84c5072a250c1cb89b702c612144cc8219060a26ac0a2859f1eba093c25544c5872a250c48d815b042e3ffc18284e31e99127624e8311132a12144cc899106c6134224ec9b50622265448d8397072a26dc24e894286230f0c48d821d04322b7c4d78165090a266401182170436004444b8327064a26d436a878303de157418889b707320e5c4a181531322258c0c5814306963d34a89827b1ed10c4648d89b50aba05940ad848513321c8c3c684c513660c4428589628623246c2d5848513320eac47088db11022294a86866507f60c42262c91b02b60a8447e81fd00f21312285c78f0c6e1d12268c2b109a1138e0a289aa896707f403c817c82b70f0c259899102b626dc35889b5090a266410e8219112e2654158896309a3087410b833104423f920adc15b0732250a259c15b072a250a188c4cf1351056e25989b702b60e5c4c8415b9236056c4da81a500460044168834b0286054c1e1821d042e3dcc16c8f4c82b712cc4db83971322056c0a1891a82b726ac00881a500461ab425989b7072e056c4c884851332062c10e82170b96246c18881f7036214a43b88d1b23250c463f088270fca208c4c884851332062c0d280230022246c0a984d3065e0d644ca8163056228fc18844b3834a12cc26889aa89bb01e471444d3843a085c10c8897061226544c883330562050c7b944d18d5a087410b86b5111e26441ad8308897b1e3c6aa44b3936a1abc4d544ab83ee4a6c93b44858712121224ed587135512164c8838b128602244d8818d004600441c689b712c61664390891b02a64d5c0a187e911ca26dc4c885dd043a085c2e5821b13561b4435a8ccd1eb609f43a5408983420222241c47903f60f0441a8827107a1fa40c5810125be26dc39192f309064c44975927904fe525c04c80331011120e96f89b70b3e26aa228c6750531111e3ca9392884f07c438c86e706b90f663a6875f0e950f5e12f866725261a0a1eac3fd10c621f4260876d1de10f4e960807304b10bee142880f10590b9e29d871c853f5a24a2f950c84630a3c15241cb8e0a1c2c3c441c98f061de438941678dc6183206dcf61234612cc2854089843a086c39b8386804329ac1dd401b8f2e393a009c483002612144ba40138042036c2b681c90042036c50b80130036023404483d307b2059c7438ead1d221c3c28b8eba82cf036c3d18167252e16a20b3c02101b6006c1e9801307aa15b404684d081173f7c34440258bd60f92010c0210cfe1fec2e480210cfe175c012865b0aa60b9c1e983d7023212b2012c02503960ee4010867f0aa60b9c06d82ad023a58fa012c55312990086045802101b615b422340218116009401081c90112036c1ea89d1120e528414f8a0f134603ac3348235051a2054411938b19ca2862045c08b14420094487802113b612f404480db0aa6006c009808d127211440b1823102ce07fc0c28ce509561f5452c8a4510fa52e2118c0db06b62622045c025084e243a012c10124ba4c34080801b0042004c045802505f62742012c0130036040404584bd0042174412484d3093a154c009801b0202022c17385d10492036c2ed80250b921c3c26e81cb02ce268c1ad8235059608c44df8e5b1c860b6472a44dd8aa6004c00d81010116022406d802507a60f641008ce51252286450b8cd1030a1b7c72087d502aa21f46598a231435134e009801b0202022c17d44bd80e64c3425e801b0042174412483d509a628844e8829f134608d4826802113a2288414f89a3046a0f54a508a0f07ae57ba269c07305f512f62d48645125107c63d087128043036c0f8801306ae0d640b383d507b24dfc04485530036120c04682e70e1e134c0ff802114b228840b2807f2c450086009801b011a0f4c1ea802128fe26fa010c5c9002608c40b383d307aa12f4a50829f09ba51fc01085d704ea411c0ff8089004a006c00983d707b228644b989a3141e57c40b2822104be0eec4f1883d27e640942ba901089bb07fc044855305f628640b29622897b059c0ff85c9002608c4044855307a60f5425e88390fb216a40c2818302ca2864aa382e31d7512f60b381ff0979134e009801b090602341e983d509a351fc494448381b615b424144bd81120eea0f8c0db097a07c42b684519272022400d83d300260f54510808d00fe138a0f8c4d30b46036c2c681f1208e134492e83d507b24dfc22884dd0b7a01fc322c07d11ed16f604483d307aa138e2718e7889bb24a450c816509b9163692e83d507b24dfc04485db0b92175c2e8815f03de336c22884dd126a) (ReplayFast.packedGroup 6 0x1ea493648db80da521a462c5992c95042e05b810a915b06440e348a98cca52f244ac0fb004d223e11e965c90cb1e4431e95068dd3534c8cf96a48a8f151c9a686e9059521663c187790e2920260a383430aae0594a8883ba8f97033408f473383fa01ec3e596588c07180cb35401380262dba365c0130e65066e009819a8d7f004c8fb419180260642330c0132d0d178600992d68bbb004cb5645d380261afa2e4c0132bad163600994768aeb004c9cd449d80264e1216cc01324810ad6009932a8563004c93742a18026481a11ac01323bd038e00980e2841f004c8c441b780261982013c013004d06c600985e082a74cfc97283d881133b3476e4023813209ec05f401182a620240ad828900320864008802301120a8c47d83c3122e021c19d849c8113008c40485dd0b9617642e9808906762462044c089054206da044c80902a6083c080808902b60a2415292df115902260ad838f072202241c48941131a260c4b781fb2946166453b87cd031a20f441a87e91066204c0d892bd251a00cc42c420f804620240ad828912ca0cc410782a512de4c4c1ce8941011207ec4c183bb056a20f2107c0231012259419881530bba08742e582190786225481d82b105b225ac822838d0da1008e404821d043225a411a8965041e225c48b8347004606da11ac809043208744b48adf1302054c0ad8289003200442ba822313160d4c0db8235054623ec04383c3093b01e472b423590120d4c2ae9313054225044b781f72d0a25f20dbc15302b60a2410c82a5078641020a9c80902b608d40a981b712d222a443241b78d96054c0db815b046a202410e82190aea12741508969115225bc111888f064a262c0af95d500e6172224ec80902b6054c24e828905460e5c4c6449d8d961cec456801900221274365873b0b1a22b698982a107451b2e0a9815b046a2024144821d042e08644b488a9130e0a9456f8223072a260448b898b128207dc1a987932c1e46ba131d4851ca1088e10e821906ae225a0a9c1b702b608d4404821d043225a44b2820f112e245c45d815300474c4c011415382b608d44b4886512d6086410e88971316245c56f898111ea08dc10b821b130e1e4c834908d1dfa3fec14f82630132088a011c809122e22ec4b280230022054c4a081431f150ad63f485a912f906de0ad8235101225a4462820f1012259410c821d02b60a242ee8019042e172c00f8011112e245c456808711f60a9c06c94b700f20ad436581b6918b056c144801f002222a445682a3072a0362456c2170432046472c48a99012086410e815b046a25a456f8981122e0a2419783c306ae0a94151896f1316223c0ff8578912b056c10b8219046a0cc47e7489184be3f52447c551274121960ad8289043a08642e9821b10c9083e0ad82890786083c98982a49013056c1448809111b0f0c445c22505492226af88e68841f004c0ad828907860a942ee85cb28a60d9c1ce83a70dce473410748858b321f32441c1ff2c45202600c82170432004472c8087023220244418ffb0022006410c82171cb202340ad888504be22244458389163a237a445c9cb06762492444c15b0512087410c85d30436225c192956f03d21df41c389f106a62492442c21704363f82441c219042e39640088019010e046410e8883112e221445d893b06922472442c809042e3fea441c219042e39640088019010e04644048023263a220c49089bb13aa0d1c0a38f4c9107056c10b8219046a3f42432c3252ade07a43be838690a72b7c1b248318b121dea416c03707c1207ea0a81f29013086410d8809102b093476f827b2071202610d8efd0ff709ec83447df83da1e223b8c201077d15663c985588e9b03a4611474b86ae31b23a3c139155d1bf62f79610857f05ac15f46f78dc251aa001c0031c191a7e0018dfa8d13004c144815b24991916a74958a8bb757dc6f545d783ee1f7a2e8c78d29e117261a894e28b7b1a7c216450f8a4e143a2d6c33f26e116a60fd921a88cb0cdc9c140c98f2a032215ac39902b60a24112d22f0545088e1128223056a0acc23245a38b6a078c196458d82b60a2415145798db656ca24ec087093915d62ee85cb0bb2174c48c449d842e086424e4553a29a406413e90788a175a441ce44e38f22596a269d2ad020d13463cd931e898b3fa47fa82d51ea10f76aef92a11cc5056e0ad83dd01e258d42bc44ab83fe0d3400d4483840256e21eec3dd042e0864241849d87863962241c15b055a086410d86710f4e22b414c43dd803200440434311ac2638ba0adc15b054a258c18889a5245e23f405d848307ba3cb2241c31109050f7618883dd09074c4cad743dd87ba0c44429879b134a056c4ce930b0b6248bc4a188fd09c2246c4d0856d1356563c4da43dd862226944b182170b96086c008848313420fd427c83dd1355120e0ad891b090615449d082a28907056c4ce81ff12c6085c10d8ed70ace15b44d589af198a26d2188c31102b64b7c1548311090612742e580110ca659a2241c483062213140ad899d0f3a346c2d889ab136a246c2b383512d0a26ba241c3110aa20562188c9b7090626c404489990e46056c1cf8311032e26743c884c5078220dc4608835093a258c1d482170b96176410d9313040e13449a489b30cb2071c47e89a90c6e142c17b83d10b5a199477486f71369)) (q (ReplayFast.packedGroup 6 0x109421485df21f510a6b14842921b1336e77c812b1dd9329e45d8ca706820d2459f4cd3808a12b21f6c04507d9331698983a2996710bc86446ed8dda1832207c1b10dda103a657c24d20bd329e0a08353069e2c22649d0651de609ec7f74c8982ca220a636c5f327ad27a61da868f0d1a19244f44c5b876607ca611cf6f211214b48414c1fa17a30367438431214d2f4e17a836697870bb48f241a98eee06a25d9c5cd083d2ea61d183a7057a0e1a5bcc32b17a60cb25b7c87709265a5a588c27d05023baa565d07b04fa406a561c0d114c92b060de837707452af617b836694c746ec5314abb92b60e8a557d1bb1e49246611588610b862462545c5c30b9e1b22539c5c5232513aeafc8366887f12e4275843f27ed29a61a9834d1799299e83b82e31ed5299610783648f5f0d4c1a68d04813f185c04f4741874e0e8c1748a0e8c7f179c29487410c7d027e04f84b90f5e5032531d4c7041e276a530d4f70add297e21184f894bb42a4779827f20c9296eb1795ea94b33b6413f8fe094af0bb45074a559dd2295413f91c694ab3b3c13e8ee094a75054929824494a305cc37882bd0659293e11e802681c7192432780e313cd29363a9861b0cbd260e5a88b3115b629dc5a549679306259c16f8fb2949350fc99b4a4793660ca2522c04f2cc9290e1d1959d074d290630d8738947f02aca5d4a3d83fe571251cc9b30659244e2978912946f02ac13b4a338f261c0239ac3870e621cd2518c5211f9128be15e83a2929f18dc4a74a2d8f061de438b4a2b87661e244e1d1e7138521e643c93bc942f1df450b4a23a39227e2510c6610e25286e23d8f1e94331d6c2f886190cb11afe06586be93f7189c4fd4a178c5626ca507c73729a9283630c87389417406ca93900a8d8b00fca6186c4941356940704a05833207cc09a83868bb317642e5865894070c5c16549a7802a269a4fec8db083d27ee1be827293ef1a8c92744cd88c613324dbc9b71786106a4f9cba916222dc249cc7a5127127c646d841c93df45dc12149edaa2a14024f5c6490f3627a6327875313cf26cc3c449e58efa0de419449e386ae152438a49df81a226222b5c56b0891276e195832d05d20d9a4ecc1c916f215241ae456b889a15ac7f649d78dce0d5c18649d58f325aaa4e9c6710512056c1db87a10cc21e224e8d2530491273e3c49253136609224e6c31d0f1105b68f0816c939714ac28849c98a2214bc93349c58c36270e39881b093834bfc37681b0918b1e34462440f881e183239ac735036126ae2e689aa937f1a8c21649bd8c7a4dd24ddc37b037a0e8a4dcc52f0a5a43e2290c5250a4e148488249b78c06106a4dacf89219e146c86149b38dde1bac0d8458b8336162a4d8c54124f518963128788935f0be41d349ad8ac6555a4d5c5d50de51c36383870d0f1126a630f81b0934f00740ba49a58ac6051c0c149a38512056c1db8277036e47223ebd36d03821f5a4d0c7530eb21e224cfc7090e221e222a2c06d0a891c9e32f8727036126763d085491337198438a4999817a02ec5414997816e2efa4cac4cd2d4a51fa4c9c6470911036605180d893231b9c38a498f8bea229a4c6c6091ae90a8615086589317505435283210c3206c24c4c2490322083c0f949878efa1dd438a4985a03640142188e509307259c7a8498195762ae43578abc85431984150497f8eaa5a524bed5a501b9190632087190be219824bdc11b022607ca4bad24327fd25ce0f581ef027d25be071875c8d971b2c23b496d874e539c184403380661ff2284c0170a111f4636585848f731ee49ed403380661f443df94a492d7161c90f4969826a05d24b3c2dd05c2407a4b2cce9279e2a2a48ec2811239084e9ff82130f7524064808f4892c71a94165495d92ba258c78a827b20e9258e13e82811dc911de31284768b0316043ef4961ac5a0efa3dcd2b70f71257e0cd846701610b4e4af82dd05a63dda4afcf8505ae422a4aeced3201a09fc7ec495b833a066401345458a8a4c82212c425228d25660b5813e8aeb15d408f495784064dca4a9c07903fa0d3496c8482929f06343c78599129b4d54958927092971abc2cf83d8929317bca8249478d120a624a2c28f0c51250e2f59280927f0b6ca4048418a5e210491480248a2324fc2888fbd0a523e4a288c5110a263e7249fd5bd1f9124f607e922c9277158c96849398dce3faa49ac3530dfd24ce4998c49188218d46264933a9ae350c31e8d6e926311cc23886250b1124b62f8942f15961a6c34e85a70cb124a63c695428b5307ecb4785a8920b1d6c4824927872a08aa492d19f264510063d185690801248601a80331e99247e01f8119241a037248ed1cb006a4f4a48bc5eb122d246e5d98fa69233002c8fa491785b63d9248ad1bd1086205c0918697290217ac8de891310920cfca0145338a661012489d1bd00763af2488d4411cb1243e14c82a29127224c6898b330696321a486c5d50b8e196a485c00b283524261a783dc920f0be453946df8dbe520a2d3c68f0b4d240e7ac82e31ef9240676582e31db523fe32586510361193632686550cc1235e1ca82a48d8b00fc99445498d8a1af40d845478bd614a424d87410f62235a0b6c54702da152247ec28b0ed24b8a47dc41d28fd23de372871691eb09fc81b48f18aba54e2477c7a324d9239e0a2887e91cb) (q (ReplayFast.packedGroup 6 0x7c60f883671ce615b421341f19c9e0b040f8951b06c9235e01f91d9128d1b2e3578dcc88a336ec5ff92bd1b6509b615e8a2b0efa26cc136959908a10b0646b82a31ce60b040d4d643035214da160ce7311ae328c22a868d05460b0401f91d926c21a2414c838f2d190b0646b8e4f03e239cc151868d1946115416086cb008a17cc043868900c60a6430f82770722197a365ce4f11ae07c473982c108aa4dbc89c890f090e1b2a487d31324b11b2e72784451ce6154446b81f105820d946518011065e01cc4f49419249e144464444879436121a160c68f0d1a0d9422a80110ca2192c11289b313ce4dbc9ac82c100c608fc04386cb19a50b0614c860d0581230e16c829883e3235c72783570ada58fc3d181e5055a00440f888c313b2382c22286e10dc617cc8dc81b10c3e243a73cc653055939ce46b82ac9cb7110c25a4c899af62d546448d0a91af235cab3836691af0214041811d023248bc17b8e5b11ae0a240ad88ac9cb7559c1b282e9010a020c08e8115245e0a9496f8e5a9cc7406c796828122a1396e144815b1cb60e8c55d826b14ca07ca468c259100623445194d2f9a5e398c2aa855d166d398e59f85571a5134be6978b390ac6348a72dc28902b60e8c55d838703e61dfc18d82989caf48bc32e4e0f8292051c56e47fd85464abc15647bf9c1e395c96e87f70ffa205c3df80c31e0e04ac777476ba95e1daa72bce0f044d393e72782ad1cab11046e54e5188a6467a727c4412d6d393697c82989c931a3c32885de9c87467c93d4e37a5f2597250bc783142d316e62d8140985b0d4c19d8c2c9c3f54040134df39be619724e5d1b708824dfa4e4c8ff0cda1832288c9c90a2214b44e54e1386ce0d743d18d878dce1c4a643cfd31fc5316e1a98e12964b3e2c7fd82d7211918962f886190e9e196209cc625027116062c08d8682732c341a68c86826b04e409a8c5b05912c5e1988b2486830d1c1a08331162d1dae800876b1da938463cc87149bff53247088dfe99232d1c648814317a918961a3834116651886310862488ef11dca4596aa9c3b48246f549758c2a25d2243d0ed090e4492183c30710ed386e4ea835c9c335aac4e84279899613249b781e503de09e270bd4c506b938561a38af29c270cf458346478c8e18a2707c03d1c1d3846a648fc50a5645ba4f3c3b513cd24561a68335164d148e9b78522890f121c79647438a5e2452363c7430d8d195e32b8d388c8f4dbc3234dc19b82309c19d8aee945f28bc1844e0f806a00e47614e0da56e0e8a705c77d0eea1c4a663cc5915e6157462948f18f1a23c24d5c9ab0f112c7e58f8cc706762cda6dec011010e36f40d84e09861a594a703c5c70cb138162dd84ac9c0716342674e018efe133a6ffd1090a5a44026fdc1f7028a167c3a44df583fe57426f9c5f10eaa186432d4df1a43e36826f6cd0b1b022d546bd8d158f2a23c2651c00f24ad3096b1a89a0858307bc16088fe922b0b6c48a48a989aa22a2478c35111e121962ca8864886f19a421b49b983fe34524d2cca31849149e29389b890830d2c4d247cb8076210219cc795067103b607687ca9bd31e5cb2248ff802223fa6bac6a91ae9375e17683750b8e1714ad482769ba7193c3248011036127fe0fc89fe9a2b1554b4241818ac6060224ed4eb09392df6158860c9553344c68a86af1a15264e5b190a68ecb0d4c554452388f2264a290c76521fa3cf4249914888f711ec2488b7c88f742dc23d90be8a3b1474291451f9ba6148428f4dd3a1f243fc2968f949463375c6e945238a4628c24b3c96727451d1e3a383089ba3476c6e84d51a98a35426f3c1450d5e54ea66fc32929d6083a523ca4704320c9250dccdf1435272e28a89cb21ed375e6eb848f092a42a26f2c5cd002a47d26f1c34f069a2da22f0d4eb0bc1377e1a58d289bb70d141a18b729baf42fc850849b2175374e86690a5092242ea6e8cb33066a2c6a58fc34d066a2c7a667cccf1681373e0fd8bf38f222fca6e6c7911d2a23724e4d267139249d42884d87a6f22b4250dcd87247a286a4e0c9c10f110f3e0ff83ce9b9350543308a210e9e1e22238c0ad08e1371e8bb91f49b8b032c06880269b870de4174947c941b065c5064957874e255c1cf4dc1869a0cd45764dbfa9a6112249dc1191d0d14d629a8b8c82a307dc49d414f829e05440134dbd80c6059a506c1ed0fbe06545064db58406035408f4dad8f2a0ef24ecc66b0cda2762285c50b074d36a698983a697e3534c5f84da79366183261ecda7187a0d3457d4da7869e0d4c5774abb83222aea6d1c0412d951526335866d0a9221626d0d41524a5367e0de897a9b3b180c4f84d9baaf231126cacc4d18662e4453b8c469b1f1a44902948a9b1b461c3484d8b849e41426c4c4a3285920260ff88088f5f1ebc598834f169d361e875923d1e1536160cd85869af307a4058820e9aef5afc20f4d75870a04e416745a78c9e1924347866113361d3c2d34d558be21b226a8c3b5041e009c0f98139065934de22081669a6317c42ef4d2d803a44e2030c06124913486373861913c5333e19d8cce9a330be49da892c99cb17c49da8ce49a1f57d4674d615092e123c7864429a58247ac2144ce5949a1c3266fc49708fa123c781437f86fe0e8c0cb921c93fb50542d345c98b9257522efd6950d9110a6b0c89fc884b) (ReplayFast.packedGroup 6 0x378e107832c980f1cac6034dd3950e15ea6e0c6fd0bda4422690cdf123e9347e2b68569083132f66ae8bd50b32355a64bd58d2a19321eb3090f50a264422607c59b0b3a163c6074b358b3616745ef4b21a2de440428b915895af50fc23a4a9f9d5e3a342898e9290ff2d1c03c8aac834701e443f413b8276068a3c2c77d0f061e144e04135826a0b2a52bd36f23022f1a4cec3550051266e30181b093330d3c573490f9bc6347c1a98b349133094c8164765801e00748c5822c8c4f194c3fe45a786020e9a128c3a305de283a0b3c00f296904c6098947c820b4c4c6e98251245e00440b385a7230e04143d3938f07460e9c1d98d2101be37043138dd08b4f1e9c00894130b4d177e4cc8f408a931b94a7a416784a216946e987a700224c4c32986510c9619843208569271e0e9c1d18549133a0ecc3c4816706fa222c58380f9083116962b6844c868b2dcc59b8345161d0f8619f8cbc84a348bc0828cb5187a0f8412887651fad09466e9825102090f866e98105245e381c128c7a70022194432585b5271e078c6434105820a374c52b90a714c6124c85e4105983e374c56b868d217a0f843d3922f14c604149368f40820b374c72c85f5045a003c64b8cd715ae298ca0a83e10f4e48bc2b68567089227dc1fd8105261625fc1288a9e820b177c869825113022d546c08d7b020a040c59043e19ba6192c32887a7002239641f0946313350f8633f8ad71ba6194c60f90bd0d1a505472c8c972496003453190a721960f8429585291c923e3a1f0c90f07c22124422889910da13b42738103096e38d43bd81ab0ae21692703d31301bd37965e28d250b3234aa544ca89158a16645644ad794ae374a4ccc99915ad374e0d48dc7a71e222a2afc5610abe2d72551c53d17ed09464978e4104a23d7a537d24f125d189e53180bb0c4e0d345374997932e2a8a54fc73918a129be19d8a9e822f1e4408b462794e20cd453743838706189a6bcc1ef1af136f67348251207125fe4bf874f0c06374a52bd2651cb12926396839c9177295c1d3434991762c341a48b5c8ecb29243b24c5b8c1a28aa524c0bb14910aae1558c5a9aef3fc47ea8ff51f9e027c7f94a7dac622cdc1a98d288ecb29f41a6876494fb29c41a78a7c966b378c59a4d518016107223dc47b215244bc85040ff81fe04ba667d181047e05cc6bb820e891b12348584915922a333a39cc739017a02ec544473997c602dc55c433d867a2c6a313c6270e7134fe6d08dc69a23344477e4cdd841656fa66bd2011b96335a642d6a51909335eb5b82ac99a708f44454ccd882201c2137c26f053130b67fd92dd214d16062c081f295db30b457d833d15d9321e46f89b306553216a7b8417291a181c1954bc78cf62c1a58bd1471d6610c487d4b0986760d4c66b4b0781fa0a62531cefd149338bc1288ede94270cec66e4273851e222c1c482731bca09c24f4c28f1425276658c833d169d1bce3c486030de50fa600583e893ab222c15680f1053123d676e88f51fc5253e2f390d0921f00c401d8e3491cf2d6c31b8b5e91870de439c46458c6e2e1a290d415091114765a6863716a1081610282ac89f354041674489808e29240aa8113023604ba052c0a501c111c614e94d2884f0a4cad043f7a0ce42fc13e8ff486830d041fb8b09066a2c1a1fbc34d06763212153c2d9054d0f4e45d8b4f06922c2a175c6370d090b06a8082cc855722ec1a48b16854b16342644029a9b600a2151d36f055500a601483b7111507c66668c8705ae0b8c83141258a3a147a014c1f1011e047477394c72c5600a402283f7004e171402f88e706ca46ec047922f054a0454b158a63147e4bd206dc4f1129d00a6473945d03e2023c96f81f1011e372c0f8802900ca023402088e706ca2f1c047811d022a0cbc2a8856f0a8614ec0f9812509d6023c08c8115023a07cc91784b50aa24a5c17e85110f1631446c18d7f0c6e036a092c065011a01044878bc7011e48bc1528115298e18b494b85110f16036c5bc8e4c81b7023c08c8073046648bc06d8d27077a20e440083d281b70f4c4018801107622d41de86831a521db4468402991ce0d940f8808f023201cc06d8029269a10946b18521096a0b02014c8e706ce0d940f8808f023a0454a63962b0ade1bc4014804105d6497c6a8402983e2023c91788e706ca15bc3788029046213aa014c1f1298e3b9c047922f0232045408e88e706ce0a949b780db06ca15bc0b9937f03e612d415185510bfa0b44b15832f00e612248dd802907461d0417e94fb0c8a11c421386932132049427c8547210d1226aa688c2854707cc1c7819723f2141c24485d504ee37fc6288d831afe18dc84340db811e48bc152936f06ca047408a81191dce18b432e86bd13aa15bc06d8425054527560b9937f03e6141c2bfc57f0959036e1b38365011e48bc15281151dce531cb1586bd249e036c02082eb24be368c532838f1c6d243eb1b948891e31cb44ea48e783e20f4404746bd8baa381a160cd471a8a2d0c67c88f11a7d04968b6902d1e7e44cc092914a854735246ad8d5919fa199448441f183e2393c739922f05460b04a2e46898ce2004432588ff136608fc306442798ae30d45798b9318a21e5c47342c18e1e1c1c22280450bee021c16086bd0d42385a160c08700c6328c344801105b21c3414c86271b79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4438d86790cee2e245ca85610117022c1378b99172e10dc3c3c3d114fd158638d8677172a1de43c3877f0c062b5437b8b910ac215a45cc8c1d02ae0ff47cf456195aa1bdc2b08b908e372b543bc87831282218c38d87132402022c00983a681170cbc2608b9d0cc60d6c0458b8e90c71de456a8569173205942a884c1173a4a5c9c78a7f12a62e3a2b0cc1d02ae2e5c2b08fac89831bdc5c88663245e19bc3388a7f172a2e240748ad500f607f48f887c310c6271c2608b9907f615a4b3a81e32c7d1bde5cb86f715aa1de49c785b1171e159c4dc8b988def2e7c3bc9670854f1bdc36082a69d674a5c53f4e9388123a4a74ac8eb17113a4e3bc87830ace53ba73acb9d245e29fa739d3591d291be61848a2f12d116e637c8fd50b723b3a734d22f095a12d430e8fa694bf0d0c441495d9dc6297c4ae4e4d85b6529a71ac28f04e6470a716c9e706c9092e9f68e4d049520962d6882529251bb629d86ec9b8301949a84da797be33445e84d699d56016c7164d31863a0912692ca93153d345631a8b869a1f1714239448981aa1222668c5a10b2a2f62644c4c5212d31566c0856516a92fee2ca95c917f5312e7d8915305c6406a1d0c3a1201530a620d8567083d2ece88f842b1d752dae5ee8d051ad229dc6b84b499a062f6c6b38a771add26f66e08e689357319426a8c5c87032b7c0b9838103e5239e91789bd245e239a4d3cb9d0b3a3192213cb9318a2164c62a4275934e109c4d5827482db05b44b44465989630a4619846515e103be07780f317662daa58cc2c1065914fe29f842c87071a941c187888a13142420f416999a22d240b48b18962332b4658863519352a961cc888a946f1d9c37d4a0b946e0a623efc6030839160e05685830fbd2736b1e824d1415226610c806f004d1e1644c90ca8b07160c23a45ff852e27321c0c0ab070217fc160454f8f0a153a262ce7508624242169c2d309892a6e1269048949f1c7414c8bc72b4d1ec62f587b080e301c455d437b873a0dec0cc819d06ee293cb2e46258efa1dd43124a9985360e8a4b1c9632195240613d827d12012826a0a8a0894b3047c078888a9337421c4cd8a58952317cc9f8499b9622421a4bfd01b22a209f483d4963a05a093482d48c58fb22204589939f2a19207640e83ba90ef075c083416da69a05b2071c64f0c92369c07145a59b762dd4a868dae8b4734a46958aa51a4a23145e242c7858e258a29bc9310b0d1146a0a8619133504fe21a85a525d21a343479415027e11444bf84350891114609f94150d1e34c209fc68d08a204fc0089415078627ac1af44d3a82a2702228c68d282a04fc008845113d60d92228c397027f04fc21ac3c300510ade10084d2827f465c98982f707860d9418582d10cfe0cbc2108e4505d20e8c2c0836908a22b7c3d385b50b4607840f1877d0dde1bac1c388ff01be04fc21a924f096e0484afa8d0f0622139c435886d102e211415b88771c6904fe029844d0aa20044288813f1d26121c6448ab92bea040c188445187860e8c1b2844d0aa21124197862d00220c74a69860b0ce21e9c2b385b50a6e28ac8f1889503ea1c7c39886510a02113c9f5851118c61ce479f8de51512008441e883308a22a44ae48e7300f23222548cae117f201e468a4a6d952a29fc5488a9b1532561c5364eaf8d461bca02cc6ef00b129ae5358ad88e9316843a444cb887a132a546c59115193a0e18f81f28b47168c1b24c8790ee124c7414b21990e2c824f1c7a30ada1c6a4b9d0bd1d4a094c80d489991323ad20aac29912e6251a07fd43f01fe0552071c3b501c5088e11189e29b871e546e141258aa2049231fc7750c7d26e61a889b88a93033c95c426f8f46152207ac0f504dd26a610d89a893bf080c4ef4dc98f3237224c4c219131108ee16d823a9347268c13a499588422652071c79b01c5278e37389e2931708744c5473389ca1cca6e1c5632b2d18fe3bf8dc28937126c31f4e898cf6103620684cc98d33a242898e8098c731a45cb8c63186e16646e7440d881a03da242c35309093a867638f430a363cca74dc099278248ec1334e95884e1e22749d245015e18a49ce966f004e10349b74e91a2f642aa42fcff525ba4282229c45310bd3a3e05c8a949cdb39b42244e519ca22f1a746d64106c12c1e927851090bf11bc42f867b160e005412447858eee1e12741c03727bd36fe6df8e58953f2a7c9114e0b808a016c7564d8b808a40447058d8b00b539f62b693989cf738ac02d8ea09ce72ccc5af888516b126764ce83648327064c0584319876a0c6430c4dc19b8214b42898faa9cdb4604afa44c9a33e534c2644e699b8244fc28d8fae9b833ecc8a28515229d1bf67df91670a3645520e0c1c10376017a2c0cdc10dfa401229ec53f0a7a160207bc0f7099d0b1e1d982c6899b009c07b84cc9c9f07942db4e4391b6347a709d153221210c475d458f8b1e2f4469e85931a81163e2c78d570b2e2f522c7c58f0b3a2f6258bc3670ada384a44ace430891132626584c901f65822219cb17070b10bc87684331d490c5e18b8319070a1f7c0f940f781ee2252726c067099d392626780f710bd34b693e846e886b14049278d2d2a2910be21a842f1d2138de2b483669c6b39b481e824f1fcd385e3c994b11465382e74d824f209d37c68c0824713cd0e160f983850581) (ReplayFast.packedGroup 6 0x756042832f138e237c65382bf0106004401392df29ee48bc36383ab03aa1e4c1a9834f180a000c59c87230db6103453e8d2f0d5e1802206c34f06a6198c3328667121e2bfc8cf840d08d639420ead2df138e195c4e388df194e021419782bf010600440138a1725be48bc53f8b19069a271c08e8119111648bc363878f010a0cbc46f8ca7057e020c0088027022a3a24487866514fa075454e8ad521c92c664e38b3f023a046461e922f0d8e18dc3c78011194e237c1978083010a29f46fd8bcd15ab4a5c456877705de0c9a53fcfd70cba0e8c08c949108860bf251dc59b14750dbe2d08a3a83ab53dc5bd85ab0e4620f441a8833104e4eb40ea86d517020c9c4af82af06dd285e445894304d60af43c1877f2ac9282e3c993ad11621a0a4e3c08501062c7207ac1b105b203d24e0c77f1a6e48e24b7d22f12a73f5c36384d5121d1f3e3be87771b4234c2384c7090add1a2e3ca834f0f9d043603f81ff0f2e58b4086410f82ca07dc2c98447028a1a2a035c28f021e222c033806b078a288a21bc4370849251e724846e86c70d941cb83628e4f186c3934943803a00341358946928317dca2449359af2285c195491b8a5e250a386c5f12c8e5584386891a91d717cc9dc48d1911a0c22431c6e71c210d661ac888a9083489408247df8512222a3edc9c10fbd0d161a287db1bb6377a3edc14106a2322a3e2cf4d1fde14647fb47c387220d9a3c3c3f107e6170c6a847718a8236722e6c5cd0b8a4c6c4b74761a8de28fc0e3473385b20aa238dc53f03e51c4e3d086788def0f240f946e39d1e3142370c3671b0e0d722b0c1eb032a282a22cc5c70b86116229ad1e1273a4d4a1d8ce93076113069b98b18890702dcb3c4447831a4a3a21bd4a908650ed6917808e8037006c56a410d869a0efa045d1872409006e9c7810d0d5a006c5cc816501162e3c21b8b9f076a29fc1a684c10ac2111c5c8935b0faa1f6443e88390a723bc43b883fb172a1e442678ba103ca4e5a223cb8f069a006c5cc810d0d5a10dc5cf83b514fe15b422384832d6e2e72223c01b173204343568b8f086e2e7c2b0834d076a29fc0ff88390fb2111a260c34d00362e6408686ad086e2e7c1da8a7f0ec21dc441c87d9098207fc223c079162510de0ff855d0db60d44a1443b5a45e2e743cb81ff00362e64ab38b91069a0efc94a8408821b006c5cc8b97021a2e7c4dc938f171d04363c3810d065e0ed45c481fd00362e645cb855700f22c4c3ea8821111624e429a410d821a15b438c410d876a2e2407381fd02021e8c00d8b99172e155c0b2808b172201ec21b8b95088e4d6c3ed87c7021a13845c99349173613c404794151baa3a0233cc7150d221b8437188fe888f1e8c04589872d560cec5c643b5888e29fc1da8b8f03fe006c5cc8165069a19e45c8855b26b61f543ed87d910fa1f1c41c874d077e2e543b0968b26dd19e62238a7f00f20ed45c7834d03fe006c5cc81650ac2254c0c28b9d0fb220e41df8795173e19d62b696b68ac3006c5cc84c18aae2e5a223c3b5171e07fc00d8b99245e2e743cb834d0af620e43ec88cd08122e44ab39689173d10260b2855b2c2d0ed61da829d173a10245cf801b19922e62204c29d173a0a6c53f8079240215b45c8808f09ca3a921dac29b14fd006e00d8b9f070315a4321401b87022e743d3801b1722159c2d843b18ace10243098e4f099d0e061d88b8d0dba0e045c783510af620e4466801b1722159c0ac8ba1135a2e5a1d8c381171e0d442bd883d10d2006c5c885672a36589c1fd8b9528e6372c53f438180360f7c5c8401b80360ec45d08381172d0ec61d88b9d09ca4b7c53f43b1811648bc53f84e109a22e4a1c0d38f171e1e540ff8351077e20e446685d0816b1e3405a401b8842006c1da8a7f00f607f41ea8b8f041a0e045ce829d1712039c08687c50fb216b45cb8b8d10822e2c047835506a639fa1c0c3b114fe01ec3b68565084223e43338665171a2e245ca80fd011e0d4c4688e8704660d541c08bc6876b15949178b9d0cce2e2418b829b171d0c5e1a88dd280370c5c53f922f173a596445a87d91002233400d922f173a1e4cb548b8d0aca01fc1a9825904b624d40c182330ac10c5e03d81fd07aa2e3c18b8b8d11f216b45ce87db053a1f1c8c18b88862f0f545c787a9041a07f403d808b076a111c11994f715be25543528b8b062e039408687c50fb221045cb444787aa2e3c03d844701ce2e2414e8b9d2cb20d4c9458258888f0f545c781fd00f61ccc0868b9d0f860a744098e9487ab07f403d85650f2a0d4467993928117198c37b8b9101162e7c1ea84c1173a48bc337867114fe2e545c480e915aa01ec0fe91f10f8a1f0c3ec8881102616b4a8788eb171a2e6411994f7065e57342238c1d12aa2e3a260c08b173e0f543318ad50982006e5c781ff06a2006a260c4c107aa022c5cf86630dee2e44b2c88b5119a1e4c56a96a9171a159440087d900fe0d4c12d82590ab2060c1198b990ac30b8c4aa8b8a89830f540458b9f0cc61bdc5c89659116a233456a856512690f5637b8b910ef20f52045c6f717221de404583d587aa2e543378b9d09ca3aca1eac4db09b239d2153c0e923e20f543e1408b8ef21e0c431871315aa158433a8b890ce62e5404585d50b8a13044a086d1271a0a9a045c6f701162e422b0cad50dee)) (q (ReplayFast.packedGroup 6 0x48bc08084211c625054a808027012602bc054816d088642f477e90a7006e3fec3b7949f108e21342568963034a1f049f8890d0cba06acaa980c30be214fc39d8f8f1f063e1c110840a82db064c22240ad807a02c40418085084202b40b6819b217a410404fc5f320d242bc04f96b12169066e8538115023a38c408c8101282a540410e80271dfa024c7fd818f806e527c42687c10ff6030a0b6c0ad08f202c408c808502d74fa44c940ad8162046405690d1217a126477e40ad978602140418115023a046401e816b05a20874a0a9501004e02b40f9818f1e5e159c0b6418f823a04540589415010a046401e816b05a2020c10e9501004e02b40f9815f14aa1a7c039922f29ee066c5798c5712ee25e462981d50aa2110c0c78a5f16ee3ac41668c2f186a1a4c14d89391826316433387932d121b6c834904121a223249d68615046e473a0eac0b12192559c663419b823a16cc08c8e5a831f0da4a0a82d114aa04045798efd14be30d41c5801b234e050c4908f6912ea3e32056c21d2b4602b4a6585c7126905ae08081190162021410e8083022a0474a0a9501004e024c8688efd123a3fea05fca5b217e123477b403d807a05ac9c78085022a04749d8932d0232020c10c922f111608c40c781e9063e02fa0c7c1f303220dea0b5c03d2762086408e811501060214121829b02d607cc0c8895b073905ae4f4803d02324ec404182430492047408a85cf026a0a6c042932d043207a405fc8ad0a1500f696f80850106271c0c7888b051209cc1688119023a4ec410c80b1022a48bc0808421157607cc01e93b305e20c14a0f8a8b04920c2c107817302d6024ca0880bf0327110c6e540bf94aa3bfc5bb87bf1fde1f142dc403d823a04549d880850106271c0c78219157607cc058811900e600f4718822d0bf60bb442892551dfe171c8e0816b14de12d46f6403d823a04549d880850106271c0c78219157607cc445827305a20464b0380b1020210840c9824906164c0c10781730612024caa981a52922110c2c08993007a217c0cd80bf25ba3bca0cdcfef190e3b3a01ed22f0202295464986bd085a00f47fa88471d9d00f601e949f1086213440b87c10182336a0c9c11d022a4ec40428083138e063c44585cf047e064c1c784f906121f5c2b394908327182c0428083138e063c30485cf0b86047408a93b104322aec0f982730232554c37c81b70ace1fe44af9518831f4ec410c811d022a0a6c1e3839707120e549d792831a42554c2e18a8b033608b474188d081d71e3c07540b1841202c209ec6670c6e076a075c7230c6e0f5a058c9c7187a271c05880850106045408e811903aa10341b492df074502c64e388df03aa222c11f922f04621b1c09e890f0cca02c41a980eb010a020c08a811d0232103400893f9032226240c981f302e64c2ca488d3914fa110c0c78fd712de357c51d418f803a046423385031cd22c8209ec0b1010a020c08a89c703aa581c26784c90882524461e844f194e48bc36388df065e4e341f78777031e1802058c0eb010a020c08a89c703aa581c653922f0d8e237c19780b1111630f409e84cf233e1104227938d07de1ddc15f818f88d6127209ec1d5138e30f40758003010a020c08a811d0232103400888df27f20cbc0c78b390ace152c4e591c102e6009c939813c831f48bc363890f0cca2cfc36d92df180a18dc50540b1823a04644e38ca703aa004404180850322237c08a93f903e609cc191820f245e581c61e80b1099e15241f68fd705fa309432e40b1810a020c08a811d0232271c0ea840d01d648bc3638011167e237c9fc819103e6083c18f8ca704e602c40b98b390db6063c59d872500061e4c1d5890f0cca2294458930b0d0618dc602418f80061e4c1d5895f08d63f5c48784d50c72199484b907b06d64c02075c0850106045408e8119138e07540088ca7245e1b1c46f93f9069e0d340758ae7032207cc10782730162113c0c78b8112be11ac7eb896f121e199461e88a915420734394418f938e237c0088085023a04549fc8083069e0d340758ae7065e48bc3638ca702320754206865716f6063c3cb8c3d26162e1c53e863709e216444a640eb869e271c1a680850106045408e832f27f2237c91786c7194e004408c81d5081a195c5bd85ab0f2e0eac95a883501d6009c107849d268a1b543bb86ef17024a0c39288a50cca2da49b784410b6d03ae91789c70d8e02140418115023a04640ea840d256a20ec45b883d106620d40fd818b069e0d3419793f911be329c008865716f616ac3cb8369075615dc5c0927302be077c343828f10b602bc13c8b0501d6243a343c19b069a48bc3638797069e257c0588fd708d6243c4b786650d0e4b7c68a4577904e16ac1d588df0e4a47a496182af04ba227c6bc844f0aee29f244fc8df27f20cbc0f98329015a1b5426488a50cca243a32bc6f1238205cc24e82af03e649cc0c4819117022b9c39292b526d20dc2206c011194e237c9fc840d057a195c013812f26f206644ac4657994e237c15e922f0d8e067461e8231072202c4507844f071e180415f834f21ca2e1c5738b810c6e221215fcb3f16822b6459d8793057d18061a6835314d234e469a878f057f18dc2cc889e83ab271c0088ca711be0cbc0418085057e009c50b81d5081b10341a6835319d91036597834f1651) (ReplayFast.packedGroup 6 0x47521d4c067157d0dee0008db486d71e0431f40ed800203b210dd22f043501460288d8a869f0864667426d8ce209b2191c21913bd0bee10c8df085c32a8c4fb425184a20e9a169c6510d110afe10186be85771cec15acd57197a1f32009c0132d010ace0fb81f903f629c2148cbb322a509e6857842b1d0d09d675082751f9a145479b42758a2614b4762426b8a2638ea130d02304c23d6c28a902684c3144c2968f5284275a34922821325f108e6156821b9b964b7c32e820b114e17ccb29861f131e08e414d80f1076e086ca3083d104c209ac13a8cdd01a6129c8cf8279089230a451f88da84f3268c2b74275800200a46d1896c84c35a34b12424b8a76142211cc2390cba18a49b388a70be612b211cd2f1071a222a10dd30b0c3e086c32e8a3f040603c406a811f076e0354b3e82030002017c924421ba6ce080c30f821b26ca4f14978953f001a00541c7932d115908de000808c84270034b3341f382723f5c4eb8dd083db084c9178c410cba07b40f94213846e33bc109865d1a8e3104316829d18f24bc412f8239072a2f442ef82fb271108e66208c8f195208847f0423798820e241c58c8f1952037c2ef82211db1084e555875b07320e341cb8bd101be177c677818b03f2323c620862d1952120c11088111dba1fa41e181ad05c23b3a0f9c65d072e323c1c68b4304420d1c67783c3053631e4978889083db0e5c65441dba45e1e9450c871483ab1fec7fd419b9c62489425a41938be63622055d41505220a3c8e889e9111602ac18d86f6831f399413d8e4a8073317431b8d98805f00bc01c8e3882fb2a6c802416da03617bc876413d827a2cb20b5c50f0df9053691283088253127c2a641278ad259d2090cda1049503168448f4704f640d2061c1eb03ca071a060d1c1131653da05fc5f100de182c20e854108364fbc10c870b0c3206c434e92ff0cf6534a034c71d178e01a452740b18ca22df447f40afaa561c7419340a9a4f60c9a04fc5c323e9026e04d8e91219d026e04d90c30a2e429204dd17b0a26428a04bcce3066e34aa042c2ad111619c414c4083a82a0ad202ecef90a263c0201ec03b029a48a41f34035a45e1474578400983d207b451140078be61132000c435000202c408e90af088216ca000c03d0162410405881191dfa0fec0008e310162046408e8115010602142108007282a00240c986231ff642f401a949f214d00d642187ad02d9002630f821b015e18a4922802726de4de46ee400787f602c40038099001242f40008e310162021408084211ff6063c04f90a6801302c40008119010a11e40b54007816241a2000c0b121a200041f68443015200f40588119023a045404180850842001c9128efd14aa09741408ff51fe212640044007a11a3bf40039225020242bc004904101320f3402e8ffb006a247410982b312e9002682081011bfa41a47fd90c904360024168932d164900266fe891d2396024c3fb80270f5a4de429990c4800f126485e40018162046477e811901623bfc054803d084200040038a5514ba4ecc42883cb129e00dc50083e31086205c004906b211e410c7c680991c9a098411d400984fe41a2003c001023202c477f80a90842001c853894f006e0f8c42488af21a20a0431b8ffb23ca4ecc42882d1211a434c7c586972c09001e05881010842429c4a7800716de42fa003c0b10002429c210894f02020a0400382d123ca0022003c001050202c48538421129e040400393b300132dbc7fa4007810a020c08a811d023202c40549415214e10844a78eff006e0f8c42188170436040400384af015e4914013836902424de400482bb16ca1a64863400996de422a003c421015200f40588073211a48bc51a8b5b0202001c5b790c0800f00dc1f1884d0f82210c40b83cb0d2e151c00382bb05720da482092450472002485a4007800e048c0938129018207dc94e817c800304640588eff015200f404180850202108406180bf0002024c04d8097012a066c4a783e3109a1f0406281d50162076c01e80a9010a086c0418027269e1a7c08e811500e608dc0f99245216907ce4ad8391071a07cc13c82bf02be077c41e83bb15de305c0a1935e846f02140418115023a02c4054821b004e00f49a78237034a09d454c827084eb4d6405881db007a02a4042821b0106009c9a781191dfe047408a842112b607cc0db82d3074e0a6c1e38b1d04e90b4e1688c2c846f076c9bc812f04361a7c3b291e52766256c1c8892f03e60e240af8279057e08dc3cb878f187d0afe0fb81fb15dd09e61d683a9184d08de0ef883d077e30da0eac11d022a0464061821b017e024c013809b03b604bc77f81010002253c1f1884d0f8203149a78095012e1a7c91781d50eca2be48f28c2b072207dc0b183ad18e6077c1c4883d294630ea0eacffb129e075496e41dba7fa37da0eac10116de0b4a0cdc0b1214d02fe77f8101017d030e77f8101018602fe05f90a68187026483440bf929e4cca054ce55015102b69178406815302c408c811d022a020c042922f015a066c054862308f22a4405f40a9815a00f40588083010a108405490bd022a047408c81011786030a0cdc21d27fa02bc70f40c3843a505477e9501004e024c05790d11ff600d414080c30f761eb482090af02db503485a40a9815a087401e80b10232047408a8083010a))) (q (q (ReplayFast.packedGroup 6 0x390a260d415098101aea0a806a8913505424446bfa82a39ca35cd4152c0114fea0a853e870750541c145ffa82a17fa35bd4151d5d1a96a0a89ea81ff505407f453da82a14f2170d41505c104c6a0a81308d4750546ea469fa82a25f234cd4151a7d1a56a0a86f28d2750544fb42c1a82a0b02344d4152a010afea0a82be8c4b5054312442da82a10b2343d41523891886a0a86208ce3505470c4657a82a37ca31fd41513411866a0a8c248c2f50546cf4613a82a27c2308d4150d89180ea0a89b6864750541914601a82a27422fdd415133d17b6a0a89ee8543505415045bda82a45da2d8d4151311168ea0a897a89f7505449644e3a82a180a0e5d41503951386a0a861889af50545fb4469a82a27e2233d415158d10aea0a95e886d75054a3e42bba82a569215bd4150d450a46a0a966c84ab5054a3d4223a82a16f20c7d4150d49052ea0a917e825f50549bc405fa82a017a084d415025d041e14b9208818b50544df4021811e08cc445828f0522041c5568b4719fa31141a682230aa200840628e5f02120954401883b253104261a6827b029500865a3834d188a2ab473f8e45031e4c4c08492ad0041088e34785b0820f041c3468c8d09a2004434785f30c96088cb3242918d1e1a34008887f020e3234b3285f309a2192c111c00b04c6088c6624263a82a273a111c08f020e323425186e927a21a34268846911160a3c316871f0e620b4c58f8279018a1382083c68f011e088ca3f864f0c92041a0d1caad188a02dc5ea414b91064a640eb82b6818b1a3c27d868f0d1a023c44580c509a2193c3248c8d020e4dbca3f8d49155a135c69e4107926e0bea062c32f018a02cc8da82231aba2ab45a38cfd10fe1e4496d81d71755031672280c5282a222c147832f0d1e18b40478233233e295c0c985ff062a088c38f8d5d155a2d1c67e8c4510fe138c0fe8791107220f46e681a325b620043e486ad03ae0954083827b08cd0316b52888b051e0a24047814b152621fcad8822304c610aca688a4503263e8c78980c5221640ac839414b91160a3c316814b1aba2ab45a38cfd262607f43a082ba82975054b52888b051e1a3c346808f2b62088c13194d1191a2914b3282910016003c2f6898d0f120dac0a593130746168c39886f505a60d922d1d4150522003ca3f874107462b441b4961f0d2a1adc45f8817282e168c02d8e268b4710ac84a44e184c60cbc79693130e82318c13d907a84f309e485e4223811e51fc2389313282a1a3c047843328fe1c742a086190d1a1e242a196a50c160b9c316801105660e8c1be83a70e6228ac47f92271566534c06f8a57044627942708e1307461cc49ce88ff1afa2aa45f18d83062629da270c32f08f2023c4c2906f0bf63cb4270860125f61d0428885a3158a21945644601811e2a4c54f8a948bf7023c189827b1a4906fea0a871a837350540dc814f037e236a2f7cdb11b72349c53b8bfc8a1314ac28442df85be3f322f2cc49016e2f6a2e0c1ff114516e6a6996091bd516de3be89c28b5707dca85457783f62cca2a6c1a502ae152c45586cd1f99152e0d2854b16aa383c586454b8286051464d42c5801e0b1466f4549a82a14ec2de4533a82a1c32293c42111f514769b7888a8a1f12943ff45098a523f32206c5fb28ad0f1e03f8c488013505414789fb11160f141e380091a7d07e6ab884d0830f07e40c387e50fce1f643e3887702fd0f8e1f1874486e748bc5fe8bff15c20d4c3c98bc503fe32dc41c88cd2d122fe41b987012a061b543b68bb1210205cc206856717aa13e608684c98466276a206d22f17fa0fbc1ac8c0086e72b841a9922f17fa1e4c65b8839119a5a245fc81ff0aa215949c683ef17aa184c6008bef0cca42041acc63700350c4e39c86e300350c1e43d947885670acc5408a6a84d317c432082b1039508ee14c8bc7291104a608c8efd00023b9c080823b043612d4094423b9ff61dbc85e90a7092600dc83481d501324ffc18387c12c7a32cc426949512923e2c2978bf521a614eca0841299ff6429c08c8efd00023b9c08090d1025234448688ffb217a429c77e8493006e58f465994951f163cec869823b2932258a11dc2d1164a3ac41b4837512ea41a210ac7972afd077ea698e1c834f018c92f800124d502761ac8242812b1e8495740558c2e485c3da8268805b5a6403e807f14e9009634b802d004a246c355873f0e7a210c42687d300a900f6297803b07961a5c091849f081a23b4489803d0e7e1cf4421884903ee069c40b88af127e39349db816325e61b74415882f1052208c0ef88e906260254308823a80ab1f2c48b81f7102e39340c5893f0246085401d83cb234213e41b984c900aa02743d544f990562334a8144c994f62354a81416b82d6143c296851522ad12be0fd9422891b147c29381250a56459a241c04300ca00ac235c001010d119e7308e251cd6397445c8e66804b1ec40124447ad462a0a20dce3f1f6110362f286b920ae23b2205ca89151e164c569440780be5aea017c02f1ea200b472543ed86a643420f8c8131042466a044c1f1120223d4044827f12050a36333828c87cf18e431784e910de17021f1c75f146d0f5e13e827320fd0f361e684990942452a1e6cf2d092a3cfa07ac47911ce48bc9bb401f803e03d2004c1eb00110ede2c9844687670ecc50243ab8f3a) (ReplayFast.packedGroup 6 0x20f43f48839104603c4000820b023e02ccab38db70bc62194b3c82851b6232b412e810d17fa49b406580d1032e52443ba8779103e16242b38299041e04dc2de8174821b07fc2d081b32bb22fcc0c48cf50e3e0e1c15782bd2926338201cc29f00c20ee40ad888b041600e44639630807304340c1803903fe07ec0ca8ae1117a4c2c41f89e116e900e6adc883b116e06540c280391a92199496f8d5d0c6e577a01cd5b9107622dc6f48839119a1e5c96f803915c642046cb876d04221c020cacb471bd22d820c2d5b9107622dc41c87d9030a352433292df1aba18dc84041859bd210246c84183a45e2dc46ac81ff077620e43ec8183081236aa0c1d22f16e204340c1819516e207fc1dd883910021f646ac807f077217040c28ce102be55ac37884c904b1060e9178b7103fe0eec41c8d5900fe060c9178b71032b15445db951e83071f64b52922f16e207fc2e0818519c2057c1dc86f115c6276a086d22f077219ec90a936f07f604345b88d5903fe01fc0a08dab15c636dca8f879529fe0efc67088390de205cc400825904662f1c5bc9244828307fc0b284090ab61f543ec887d10725a0c29c410da6de0fec33d9215021a01a410d9245028215ec41c888107a2358c2b783ef22d218dc2d2414184162d1c5b6814115c24ad441c88cd0ab2231c5b941418e3a4c2c0ca8b750c2618dc2e190d1086a38ccb0d410da6de19ec90a80f107722b8c20a810d03fe07ec570930b057e2dd48c889e100e620e44008140821b2b8c9b784150a621e5c33d921501e20ee41df88391076200446688b7021a2dcc5a3814100e6586415f92a5070a307c21995b32ba2032454383670a8214ec3b6944305d213ac26282d12bbe261427b83d68283096c12c821f044208cc58782c1178d04363cb83bf10722004571936f07f619ec90a84b70772060c6ad807f021a096c119821f04422f1c0a082c18436491452883651cb204646884183820208440c183168423082c2a885b283071e5c1df883b116e20e446688550fb25744519876d0dae1b64aef86330c7218bc160807f0422060a160c633142a28441f3421180fe043421c821107961fca14fd22f00c230546328af50f2e32dc1a681ff107220ec3ec8855100222dc1608c45053e37a403f840918ba096c6308ae326de554463383fb062e10e40c184df1e750b069178c650f2e2bd465b8839119a0d34ab38c672d12100c630429fa45e31943cb8af5196e20e43ec81ff069a31142048c6115c65544ae88c66847333dc5ff836f1b750186160829f00c208bc654822905fa12d463f4061853e0b0463a8061182a088411c8c83166e0d2cb2842c18536018614f8c7707a230dc1b982031a520d14078922f1a4e322c98586cd1a561ac431b843b0d7a086c32e929729220dec06a8cdd0eee1dd42b7806105825272030c203032a4dcc29f80612cf910ee1b390d486e74b7c1d3429f853e0dcc11cd38f18ee143461b956719fa48bc69392df1a5618dc11c8d1708762b8c691443ba45e349c26c843a8473559c67e8b3715c64dbc38e8069043601fc8a88eb904720194b5d871a88770ff49178d27166e1a1445a885500fe10ea286c551176d0a7e9c786f518ee0a7c59b8cfd00fe29f411c90bd133a3a9211ccb3719fa01fc9178d2709b2137c68b8d0b26de467c96f8c371a5618dc2868119005200ac6888efd04720752286ccdd094e3ae214fd22f1a4e1e4c37a8b37080634bc69186db14fa0a7c1fd936f1a2e30dc3328e170c6e4b7c69544d18416159c2d944038ace335a1b9cd290536320a0fcd567271e0dca009c1f908064b7c008930b0f3a195432985b503c2004c1f58d1b240a13442e987030a1a057475b86fc802719540fc879d25da00343298941096216d40f0840300221344b218d8f0cda19ac2e9815d00261c0a286c1f9261652cc286923707391c2e14b82a88dfb0fac04884b08a1b07e420192ed1a361b3a11dca490eb905ae11d816b0a1a3f3207cc01526b203e20fcc1f90cab52cc96f82ac80ab3da47c48f871d8201547c1426ba4423f341358e3c880719542fb879d0eba52cc96f9643055908ee0b586fd1f9a144c7da41ed98d23a120edc3db1c62124421a8403000204a408a821b20a607b4211849304760004917870b2812222c1a493e30dca076a201ce31086a023c21084410e4a1ce442187ad0e5241048578403281a12dc85a845522711ce621a8e31011e108448f84c7092220b4a4f89630a563d5c0e0c04124b207040434729886a38c4392808f0882108448f84c709221ca49b784550e7244e41269051209a12e455b8b53189e0d341a380b71a1232641ca8be08e5310d47188725011e1104210891f092211549b28739102a385439447399fa2402c20184b722720e82394c81525b91c9682990bc8e1b1d6c43a4493939a41320f6c1ed2bf5124621a8479092238c437c817d123e124a37cc44318d9124e2638b630926414a263c70d1df905f60be90a6892311e424884c7123e0bf2263c0430886131a248c47909221be444e817c8df3124423c8435113a429a248c43509221be486844918e361244829471ba066093482e470d9db2093476f470ba45e222c1cb865c8df3124485e4407a82a101a134d41504d11bdea0a951c8de75054aa941dba82a076a0e0d41503811b8ea0a87da8dab50543b846c5a82a)) (q (ReplayFast.packedGroup 6 0x59c17886a1043a17dc00f82cd05923024007801d0d9e463c1e584b0803f007c0078013231d007e35082f1059617dc0b38757043a007c25880590562035a02cc6a1071a17dc10e87330d420bc416585f70eae1d4410e837a803f007c178838d06ea17dc35094cb0eae1d4410e833507ae0aa402c8bc7068a06c4b55862b0e0624c21ebc5f705e21d5c3a886a1043a0ac41bdd6ab0b9a279a19ac38d0669007e1c685f7003e0cd618a8321063e0dea00fc38d0bee1d5c3a886a1043a007c1eb84e30dde0cd430643d7843a1a842fb81b10ea21d5c00f82f1071a0aa415896ab0b99007e02c801e82cf059c1c687570ff9059e35082f12616059c16643cb8eae1d44b5585dd08ed0e16350821d1d3a522c2fb858c86f71a8410e826906560ac4385437393aa08e4445436f82260afa1a2c28902b60b6219ec2d9066b0ac4154402586ba08fc4ea40038006009201ec00300790c5e00187ec8583000c3f742ab80061eda14fc0030ee509a63ab875117ad090660d8c18847317fc1b24125824a147c24685091f7d074eb5b81d30c3a48bc11c845508e508e60e984410c3a48bc0c9813f0cbe17d48c3931726de47d40c841d3a45e064c09f861d02161a34224810500de1a3c0e981e7930e19c20e9d22f03261874224813f020a1a34a0c865f08e21a3c22685f50216074c9898567074e0e8c1848a2f06f21a520e9d22f032604fc2248105283211c42269251262618741d1939d15ad021e34680872d4e074a0c8c6f90321074e32780110c3a1d4c26984731a5a007434940878c9e48bc008861d0ea61a948c084e303ce114c23a888d001a005404381d283cf1d4c32780110c3a18fc33084d30d4a1adc2c481e11975074e0088cd7020a10f41fa800b0dc5042e2f881e681af004434886a50325027608581d312e10086008809d01ae008435d86490e9e09a2010c0d7004248bc00886410c964e6406f4021a71e035c91780110f42027438284e1047209a42f8865f11fe46d41128241020a08fc0104241811e47644e04021813a1e8438284e1236a17c432f823911fe035c082860b28fe11241128241285e0414932922f0022330401082ab0f0a429c2958f8a8473027438281b98d3a27f206bc09d01ae1e8438384e10e1e17c400886bb0562372206bcd19013b46d43d080110d1a0a7c32586790ca219844fe809d01ae2714b4683c3245e02140f28cba81af02749178011053e192c328866113fa1a343d08679027e288425382390c1a0b04445919f01ae3a7c68f40d78c1a035c0678de306ba06e49ac81550dda01a2160c68d0f420a7c1e18678813b48bc34687a1053e19e432580110ca2198432982c112720f2414e82450bda02742e78a0d1d3d0b0632580110ca219844fe865311160a5416089c529821a1c1d142c1a45e04fc32985cf289a48bc200931302ce2c1c01042ab8a42033c0a7429fa45e381a11cc68d0f4248bc11c890b053e261c338891f02090a7e9178239283a1a343d0818f05d20b1c16683792d5508e634687a10cf20ba4917868d0f4219e4989943482f71894ab081cb283d00ce0d5817b05c600ca0f9c5690f4623da0b6d22f094e381a041c0370bce50da035c06b06a60cf2035ca1316b9008e9c7806b0002531c77381190022080c011816d18da07cc243861d22fa020cb3e41f3a45e07cc32e416d8046076c0358001298e0464197823902da13cc0229053098e1c6c2f084990dce3f5a0b6c02300d604640b64239804601ac0008119237601140b6c2fd07a23f5a011c1db00d60cbc1e8802329ee00042b79490804701ac00083d10f5e48bc3638ca705a2046408081a5034e018c8dd96bb008a12d410d802309b2243ca4885b9233e4dbc23082e71f4e0a24108402382da3cb483d802320350846288803883b70f4446f412f8c123822035d38f00d6080c52c406b80d60cbc06580d102260044101922f0d0e083c0ed812e83f326946108c9f0c7a32e20edc911038a396442c8229045a0e541c785c50ec22752097c8df072a0aaa035c32f19ae032c06880d50226004410193ab038a1a1c03585bd041e06dc0ba8969064617b409785c30c0a0a6c52b853723da0d0446f830907360e3c90f81ca83672d441a68d06832b48bc7fe922f069a0cd4591419183b605f20c2c2890071047e32786491b9104363b68a3280c308043454039853e01840ad8039023e04320c1c2030002035452c4137825e141a08fd2df0772559c53e80010416296491781370cba044c4458183023e032c06890d106ca0d9c17a8a65103e064411e961a823f48bc0c183b90416000452c888b0166559c3cb81f903f64ad441c8837119a2034460828504ba061445487bd023e08e46cb8db303421cdc5d48a56823f0ee40fc81fb2ace29f408f8dca830b0ee453e879716aa3604b4490811af61994b3f8d72830718e4a6c411f8aa215e408f413780020ee41058a590166559c53e80d503f207ec6e585510ace04dc5b6857916e504de95a8839119a07ec09b8dbb0c6e29dc6d99349210219946cb41378f2e5a2408fc5510ace56cc6d7876d0c6e2422086c03900020a7c91780610772056c5b88c8103fe0d34078820b2ace0eec08f8db7107202cc44092df021a35fc1bd85ef252e372c3ba85510ace36ac9c384ef118a12942c2410da45e4b7c6dc8b71069a07fc1dd8837101a) (q (ReplayFast.packedGroup 6 0x3f1a06bc0d701ba40b40fc8c51262626aa06bc26101ae26d41e18b1683f30d6413e82e32109059e0de81c306ea07bc0df91ef03f209040b391610a5a3ee2120c49523de03746be8d73048215cc25c91128483125462883a104fa299a0fcc1f922be09047d4901305c644f2120c57308fa35f20fcc167048104d69ea85c3236a04d41c2816726164c4c0fc8241a2c614b47dd4135826a0e12051c37523de26f406e80a3283a0dec12081359956326c2ca930b1961028e1ba81ef038648bc0658039041e0a2409a84f5154a028a1c9c0df040b4b7c070d38f074d0376a56818528a1028e64d8ca5195a2c448938caa8143028c0cb804b00664f548da85c70b9603841a080dd1216361465080a12c8608140df40e1832e044c08d80cb037e461470085368147012cad780df01c2566c95281130236028c2c58d850d4e06fa1c2d61529821e12120d1230aa609021bdc4f51406259a1bac61703861a7a1b8c3711b4e16642cb8d4686e335046688d6a806710f464683710066457c21e800486e310f429d87868067206c21e84f306e24b8400283f10b860fcc005841d0a7659247938375137a44fc7d59015006645121bad13f09423c9a019c28100650dc621e83f300160fc42e1841d0a7613ccb24889d25c2001440d9025079a3cd47dc8ead22c2040c171824f123a415404c885b20fd0ade70d836682ab1a343478011027e19441f5864b044a0dc415b943525f60e8c174894302aa4d644f389d306c90dc609f84a31c190ade35182b7081d0d16b279313027e4e3c00885f306e2173c65d81e10d1e1a340c7834486e304fcb27868d2d6e10f4325868f271e59cc2f9801103620dc43be80b106ca089418a921886e359cc9c780111c590a9e544840b0b3e2a32145c2a705150d667b68f5504fa3f1a1a2c73507450d06025850e867b21e40954335820a0fe472c43178eaa2f5a179c68f010d0b66a0c935c84d31c1c13486bb0d820b620a4c69705b61aaa0a3c14702922b6a155c60b00de16c2084c04702122262077c4a50096029c037860b04324a9406e836f023603bc2d840a9a382107c30380a8854f2c541a883e08517277467641fd82ca54820f8c00b002a334c2f0415d8316097c47e411f8b3e2d52073c16503fa01ec153408b811607c4145922f150a2b740fe811f17ca157403c8b130fb220e4a118bc10faa21f49c384ef0fba234c0b286db053a2e8c1d780e717c60c5caab84f103122fb40ae8be68517047c5f2808b0516022c5f4811f17ca0aac5428cc915b90aae5f481f10116047c5f286db1466235441f82ab1782022c0f8811f17ca1b6c14d8ba30cce4b7c70b835917d90aae0f8857b15b90a2e2aa8be283e30bcc045411f811607c45e08795023e2ebc378817308062f4437a8add0aca07fc1a883bf107220d43ec8801104e0a2c91787a7150a01ec1ea935b09b607445f0866f17ae1c7c12c823315be2de4157837117750a2e045840317a22fa40f88bc115ba0d4408f8baf0de205cc37a84f883e3047c5d7840317a2022c1798add066a2354402807f04b609641198955003608845d3411f88062b7404586dd17a2159419f828b17d223e45198a8511aa20fc2bd8bc1023e2f44045833f05162fa42b286dd146607c4464428b8116058c1d6922f150a16b40fe88250faa0abc409833d0ec61e543c68bc117da0a745d1801b01ce0a2c155825d04be0624b488bba867b022c917918d1509047e14d8ba281ef58d46f5408b97d60cf4321922f150a2b740fe867517a201ec2a8856917ca05941538be10cde047c3d1920501161c1455984e10cbd022e33a87a315ba48bc54281fd17a201ec2a8856917ca05941538be1240a32343378be3023e254404580f7011e149a07bc00b002e0fa407b869327c63902045d22f150a07f45e8807b0aa20594153808b17c1047e56e922f150a19d45e8807b03fa1e8c4a8811f0aa215a45f18be502ca0a9c5f092050c92193c646866113fa301c3a78b20854f136c153411f8cea2f444a8811f0cde19b40e481dd086d047e08f9676867b2fac5f4938f055a4e3c5e0879715ba32dc41c87d9069a07fcab38bd108122b8c5f241d98f1e076446683e30df6238c3b695e083b31e3c45a88e103b10cd62b286ff066a2fb42e88be2866b2f8c3598397174d0bce1a98adc829305140a48b0a828f05140a38ba485cb05f4392842309250b7e9178bb515ca0cdc5e542dd8e2a261c3738a52859b0f0c1748852859757b42af8c548593004426642b186120e3c23342a99df6040c85d421d80220e7c2db949c82cf144c28a8fcc81af0b7416f40598a761f4200fccd70eae4a5c00f405585360e7200fc01f05e24c6200fc2f12616007c9c7839c803f01641c6875b003e059c17e84b500aa0bc43ab87510d42087444986c1067a5aaa02cc38d06ea1d6c00f816705fa12d498582f1055e1ab406b870f14aa0acc02c40d7896a0bf41c68375055e0acc02c87c314a9016600d8af3183230d40a1881d05c9015615482f127860e349df86a10596003c9e680590eb60dd406b8a550eae00741c983690a6a4784179821d0d9e173457585f7250e0152154c2f127860e349df86a10596003c9e680590eb60dd406b8a55003a0e4c1b4853523c20bcc3a881cb15d60e1402a40d785e24f0c1c6834080b31a8417894ab29961d6c2d18166803f) (ReplayFast.packedGroup 6 0x1ac0a9406996aa01845a18e7d00d223940408af280d718dc579406980c22d0c0128b5f0d5e39f45ae406196aa10840128b5f000a2d6c579865d0c6e01a45ae82cb0d5e45cc8b486cd0ade020403088b5119a1744483806a81032d740128b5f000a2d6c31b8fd703b101a60028b5b004a2d7c579863716aa23bc045859f00d22ccc2bb95db0ed2352a034c02516be2d54477808b0b3e2bcc0028b5b0c6e018445988c107b212f435a8b2d07122c32030c00516b600945af86370f1e0bac34184e50cce29d414d8b02804b1e7494b802500af00145ad80c714e901361ef8b42804b0e5c002804d055a222c012822923ca3372012c00516b60134599879702720ef441b880d107220041568101161a2bcc110892b00c202cc08c82832cf209743168633004a335c0508e471fea3fbc218808100ae095a012c88b055a0d9c3cc826928da275401294c10c2e08ea030c04d0272222c5868af3044224ac7fd802906ce514c3cc826900d201443a985ff200a40d4030961480d32c345798221009a04e47fd80691256222c1b38269000a2d6c5998797077a20ec45b82ad011219ec5a98de92ace2d0a044c36728a61e6444582ad01e2275401294c1062a08ec04482030376207a034c04d06ce514c3738799000a2d6c599879702720ef441a88271116097411882930d7e0adc4a1872b165a4b0c5ac40618a522d52026cb0d15e60884002879f071a0e641e183c5165a022c03080b3016e29d414d8b0304be01340348fd513360d2419882cf163501a61388469001a005404695d4809b02cca318ca923ca08bc9e58919009a218411591ff1b7a003c33e8f6914022974835836b070901861cc808b071a0f0c3cf8b0d15e6018414d80df00d2518c8f2804d10c2298c007829706d63b22034c08b161a08842a581571d7d0186596818b161a2bcc1108b0304be0a0c408880b0fd2204c413815d2b5a0db40e68b53035a2b3416a8fd504523b82016d6091b1a47d2002ccb5245e29d45998201000a2d747eb9423107a1f240308b430e9a2d4c01696b480c31e9c917806100a21ff2030cb33000a2bcc5ae9313011648bc53a8fd70f2a1e9c0308b5301d24e54039844d0892159c93d8105027e1ff2030c7a72d6a222c8cf808703a50016b398b4300c21e9c01696b50d2201a4336800506b100b6028802c80d3590c014806908660534a3f40698f4e1a44b2181dd039210040a6962080c30cbc0028dd10dce278c016d22f005a023c03481a900c23a92034cb43245e023c034414d8f4215a4b5a829080d351fca69888d020901865a1922f011e0144a3f842f086629d401684db16a60a748cf8b3302da2bcc100806916ba3f5c0309423181a38bc36d883916ae200412d8221161a09ec837828f059901a68cf866f0ad21c7403483351ca2491439b85fa800b59cc0a6856907e6003c1f885c7249e07743d187150dce261c42c8005264e012c279964900a240948af826d1882456418c83210e8e0ac42c4842686432c3464d807f04d50c6616882c71ca509b61408f34829b077438c40e38d1a27f4306872680a30d8c1df8c8d00221a3c34685f3149a0bcc4fe814d244a0c8466b86f91cb20f0c44682890be619fc008922f149a00cc18c884f001e1c348b286f900963884210856706ca1a4c37586ef1366038c13683111352183c1d18e0b00a222240d28103087e3a6c13d8981201d0c661af86eb0dde26cc071831913525272190d225077e00440a685f3149a1a3466b86f90bf639620a6c5f3149a0f2400485f3149a27f4304868f0d1a4594427800b131a47d43008671053a0c84386814d29390f26347868d0be619249fa826286c70efc008868d0be60f241e68649149a223435289d306c50f361e49225077e1a3c34685f30cbe186c66b86f90bf60f0c44682392be90f2e1e18740879348942f9884f008a25ca1dfd64f271e222c1df8cdd000231b21dfc5f327a90ebe2cf933c87431e8c4c841318efa279419482ef02610e7e3cc864d17ad08ee11d83a682bb204c413815c8727357467e8bd514ee355a179c61d0cbe0bcc32d4185830a222a001c2db00050e1613f90610bd60b6c13f8def007a41821bdc7950f2630ea1bac78f0c6a1d2218bd4d3284a133a178c063011908de17886a1003e1b42046c46b01190066021926300c608da00bc00b0032005cacd857481ff1d3c18b40bb86f602ec1ba964f262603fc0ab43458d1e1a348e88c5b04ed03fe09f804f0326327407f815504e60d1207fc3e9053a0f2407f437b817604fc21e8cd686eb02ec8b2813e81770f0c72b818325f502e605c80bb0035051e0ab8f8b028e32421acc4212c7a52a460f431f95d6055c7c542cf8cba1b9c32b886284834fc400988a683f315a49cc41c79dfe47ec23d417592763bf20b3c14f038d04d6491858681bb032c107868681470c544ac404b8142028c025837507864b8406e80cb11160a240ad967314c9037605080a326264ba2050c3f90146012c0e281c306ea07bc9ea889d231e17142e385cb01420e3c184946f0d120b3c0b78dc503de0e54184831f0109035e5eb837906d5028e02580a501be046c9708567271e16d496f87752756566ca198a09175205d2050c393038a0e4c05093d50b8a47bc2e585c7236a4b840258033037a070c1ba81ef037e132c051813502ce035c817917105c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5063ad922f05f214ca07bc7df0421039e290851081af105c20c85cf2d8903160db85a281733b641298e2e80f702d403d82ac816b02e46358af900f630ec06b956718920d340a083fb07fa03dc62f407b81ae031462b80b518ca167457c8145017231ac2ab81f702ca039c1c48c3124ee1f943ec817f00f62a5cab383c680f702e46358af902ca02d4632814503ee155c06b80e7018a315c2ce8389186249dc3f287d902fe01ec5258c4881cf308405a81a515f20f0c1a3831e81af039c63840b5816a31c4477801a816b02e46358af90286006c9858c73018a315c06b80b50b36319206bcaf90696035a05ac01b261631cc05c8c6b15f2157436d83950716308461886b10e4602d2062c0c51892039cb398c7081cf039c9c78c3a81cf02e463580e715f1050e61d80e793723192062c0b918d62be40b2855b0286006c06292df29662a5c61d80e718be4d246378c65031a05142c981cf13fd050e57c80b918d623bc638887311ca30ea062cc7315f202e4635801b018a30ec4398c7102a631bc9a483d10285054e3c88af903ee0f0441e88331072220405c8c6b03723192062c15318de0314632415395f202e463582092692050e54b80e718bd031657c80b918d61c8403f80c481732be49c780b881af0e5461040b99876319405c930b18e61e440ff83c1107223340fc8c7106a2158c35786fe8173006c05c8c7301ae30ec0a18c2b066e3194aca957918e215443214143828631c405c80d70746300c1d34143817231cc00d80d71876565463240d78786050c61080b9041a1ea41d280d718560ccc18f40d78de205cca7b91c102a6279406b8377052e1a620a1c0b918e6006c0c083891862062c0ac8c2b028620bc3f485d718c90566106815918e215a4b1f4159817231cc0ac801a830302e4639801b06aa0d6c6158c7102b3561c632414383e2470205cc0b91842050c0fe83b915c60ab20a1cc6518e202e4610801b03ee0e5c61d837b03020f042c9883918de1f646388563003605143ce81430e562f5cb1a815883fb0e5c61d4159890a2a5a0a1c01b0de21b946158c7102c60cfca598c3b095e20e43ec815118c902e616880b918560ccc18f83c306c215a40ac40b9a9660b44378815718ca1e7400d814303ee30ec1ce834307761cb42d4883d17ae31bc4348663034258ec22792df152e02e49a48c5f01d2130c25f83fb09b6546c62440b9952e006c62b80df0172269c76341f1855e0af49c88c30817302e405b8c5683cf111402b844883b32e0c3228afa82df222c0b7823d13aa130483e946c839b528c73b92bc83730edc3b381b8838700040bdc20b14b103660258448812349943d3922f045202441ca87fc819f07c424e406b845202440e18049245e530c06782f5072a47b444585c3013e01ac420409f852a16f42d8409184520bd49178e9f01220a748f69225013e05ec0824091809248bc06c8091039a290c3ba92650ff9073691780df0f36189a0e4cd711a0e336451e8b508383126c2df8546837723bc0ab41b98aae07f2073c55b01cd06d633782c883231dd42db417182e23332055c61f0155031e3be80c682fb18842c1417b823248aa0aec1f70aed054e00e82c4829b0c041818fcc80db01b41a7413d808a35a209cc0cb0645043e38d90d0815f0af405740c78eee1b52062c557021d02c613f8974814314f4062406b82321842034d38f07464e743bd96a70545015e09c80c700ad018e65388df057a0c9202bc13d00d638c49c781390d1e1a34000801108861604220842100521154651806300ae0644050817d0c961944389803b0a5e0f9453e8843102e01a413b834506d206d44d98e4d058e4232034ce31027201ac9c7802900ae110c0be852f084204f434681910e2629f4248800119461154220888b127a1a3c00888d7010a07ac0348d7705c259bc418872f016101a6171806880c704e40008ca308aa110409e938f00d638c4445893d0d1e1a34221802900e6018c8ec81e7029a29f420181532272188c6f641538d1e1a340088e790c9619449368263023f0e9c08f83a2829b1a3c346851108061a4a09ec1390002593a09cc3b5271e222c144806b055a046408e8115298e04e403191bb034e581c02292df0cba1af410882e71bd61dec2bf81be82734e3c156811d043657cc4ea411f86f20c22083c8590e2502c62c485370efa02c2063c0010381015e02b90d281433e2c7ab824d1ec50226a0f80811aa901ae2f8806b0eb605ea035c089245e01ac9dd808f1c6204fc0c84089a45e004403585f10ca6192c047868f0d1a110442e80b111fe198454540818d3606e2035c75b23b208649dd806b0d7a1974b298e0480d7041c917868f011e59cc43a4069a14e3bf40ea92dc80c321742dd4057995e40d2026cc0f17f63002012d4a3261e175a002c06b00d2022c026969b004a00140308b4314ea015c5ad8b5f0f1e2bcc31b80b7258e2cb41c48a4b0a9901ae00282ad009b01340308b432ace3f5c034808b00c22d0cab380250a9a015c0028b5b16be1e3c14d8af3071204f45814057804a2d7c034811f01150136035806116860134ab3805680d701340308a4b16850136034808b000a2d6c0128b5f0f1e2d745aa859f0d5e01ac0268b570b5e4df446588c127022bca026c061009901ae034808b004a2d545af8b5d0d5e167c0028b5b1666) (ReplayFast.packedGroup 6 0xbd4430800d0456171400e9225263246546eb827706d2454c7d89151212e0b6c0918b651032212c876849f237905a600e832f02d2536c91282f5232a3a2c6ec8ea7263208ac71c85e704fe3aa47328dd71ce200f616d803c82d300740148e4b05023a9a0abc001023a101a0aac0f5000904f624f8b66826f0cdc5dc404d887a0132028c1370df20144025801d07f21e1424b80b8826f04dc37c8051009617cc7518e2b09160bcc74c413787f2007402586f9026e02e480d8051026e120480885f305e504de129821f0df2012c00e80b900a225cc24b90ca817302e477e40fd8f3203f2038c1e903d601c2093c015001a023207fc1eb03ca226c2c440fd945a1c5c433839f24c103e69c780e39a4e1fc49c7818481af055c4f98f8a8157351c0028cf9191e0f3c6a240a3aba6006a03fc1cd258a15cc3e64059846a03fa026c53b01ad00760dc83c3003a1e9c02c81370d1a222c0b580290156467c9b780fd02da021c0c9918701c6002438e918121d25304200831d1d1a05f416882f7103e081c1e580a3040e4604185871d0a6210cc64482e70a2201f403f833d009a3aaa071c0ab1116467c00e812705e502ae02c801d0d1a05ac00896b70156055407c813d0e12038a07cc01d0d1a05ac02c87a72d6e02ac0aa8603082e03e4148415588020b3471b413d8156049e0148e452bea17cc327801d00b204dc989961501be4bec67483110116177c0d5841a81575adc02c87a711161a3400e813700125a9414a81f1149a1d4c2e185f306fe530409f881f040e037c1e580a38bbe0dc479f4069986631343e68c4680b71f345ec405383460e4a00eccbb03ca078c9c786510c96194c3d38059026e0044346801d010a084c02d89b323c6014a02dc01d0d1a4e3c44580591976079409b80850426250c328864b06ca4d644e9405393660e0c51c401d8d1a5adc32886530f4e00743878856803b4c4c32992fb00b65adc3d3868d03e232ec0f093130c96194c02c81370156129c029801d01465a9c0e180688147460417380a280a739149c7802900b602ac253805300b2049cb52806f0369049e09b80590f4e016c34696b703e21df405584d70a22060c9c7888b1976078c2a88029262619443258011065e51fc0aa854f02d22d1c4418cfc8157016cb5b87a70d1a07c49c7888b2626016437484ad004205541b2405bad6e1e9c34681f101564e3c4458cbb03c600a472293130ca2194c02c813727a2128c6d291930dd23274007815506ca049c3498135039e060c73d813d197a0a9c6f2948f09b6016c5f78d9914ee364a0e7c9bd04d609d45498103054e073a0aac65305a61cc41d14059826e004402c8cd70ada17cc0dc87a703fa004c3259313271e0d940aa868d1116279c11f81f883fb0f0c0dc8cbb03ca335c2b6836503721e9c0fe80590be604dc008868d1116021411f872703e107f602c85f30482016466b856d026e4e3c1b3931303fa004c055815483fb17cc427943d001a50e20fcc9c5074507c65eb85fb0f9e0a7411c40f981f222320e7c26104ea09ec84141c385c215f4a2d41b987860ab409bd6350786086c91781cf026e0354065820301a206f4a04888b013e275209bc1cf000e4f441e1821b245e06e435e8741074e0be417b811b0786222c0898289026e08420dcc1cf2c6a0f0c014821b245e1d643a9811b0386005c0dc41cf878600a40bd4125824a00e20e1c88b0512056c1cf837283732754338837281b30364225407d80fa4e3c68540e9805604a203ec3b9111603a469e828900722ae4156807d2626037c189808f1c5d03a60028c51271e342c445834d051200e455c82ad00f203a4b398d8081d307fca118839107a1f643e494bf1af648fc1d882071ae6022c07486d2836f1a0439e829e830721fc03fc07f00fa29e20c0d19f111505fe0f592f680cf090c033831682df22ec1d1416b85f21d6c67282d882b3266456c415383fe325ca1141438b8a175430e82a4827f1084073808f28fd03de0d3872481cf0f44a3f84350232039c09f80f705ca0a6c9d74141823212d209fd47f084a015ca3f81192c7a04fc25a8fd6827f51fc08c82fc81ef4e3ca3f842500ae039cb1e80f70012257461e40f7884a108453040e7884a51fc210801914c258f49c788de80b304fc003c0070eea4a5a003c001245e4b7c2ec86bd2ca602ec02c85f30892001c07384a701a65454208858a81cf00040a08448800f000405d80590be611242fa800719ae4b7c9179673283e1af4b29845701ce129c0a040598002335c91792df0bb21af4b2986590c3a03dc2248059028649940a040598002112402c95148287000405d80f7089248bc96f95610cb2187490a800719ae59cca0f86bd2ca6092c07341418002100c105842881cf000425680d501ce00e41448dbe81ef02ec254938f038502ee91792df0cb9001e1e180bb0ea61d6410d922f2c6a0dcc9178143121a02ec30c963501ee4cec3a98001028217ec37280070cb618744f6816b0309050e05d86192c6a1d4c0a1836500220e7a0a1d635043648bc18e89d481ef02ec0008141043648bc10180f70286222c078839b0eb21d4c1b3835d0dc217ec373816f248e58dc2b54143873202ea07bc399030502ee917865d01760f0c0c140bb8176086c1e540bba45e02ec35e814108064e3c0e18501236a03da026d5c90099)) (q (ReplayFast.packedGroup 6 0x144224400d99ae48bc008801d002a1944325802d001a01ac9c78057020a1e9c9368e9f0d1a513c0108262801b00b400a805726264e3c007813f0ca648bc00e800d189a2f7c55a8b51016e06cc26e400d801e04fc65d81f5003a0414119922f001a2efc56d84470f220d344b0400d801e007409f922f001a02e43c2859f03450036007888b26de007408284ad128a194c925800d0151008632983a701022414010402da71e00543288da5244a014c11b868f0d1a4894029818f11fe194c917801d24da32ec0f2811f12da36840424015801e4e3c28e8051271e003c09f9313245e037c2ef802d002a378470640158f4e014400e938f001e04fc989922f01be177c0169139002a46fc082800f0c8e187400e808704a20e9c085918702de28bc124402d80a200bc237802d001e163c50d8f111e3e12e469d402f801e19bc4a38c9c805b1a3c019802f001e19bc26781ef26de00440a18c9d005a1944329845f00ce00744f38a470d522794520402d8d1e00cc017800f193a19bc4a3802d001e4dbc00881430cde193c39589e7024100b6017800f0cde1a3c01984cf01f64dbc0164033803a00cc718884080670074392402f99ae015c0198421005e003c09f403380ba00ca017d2250be60f6c6d2802e8067003c224801d245e25cc2fa8091045a003479680332272177c49384872bf642f2019c01d020a25cc65485f5045a002c34780110d1a192c131938f06060202007c033001e004c00e8cd7009e461c220843d020a01bc614400f8d1e1a3466b801d009e5a94083810500a2192c2f98da50946013464280331082003c0c788ff09c635d42c388c2809f335c02b808f0cde335c00e868f009e182c38e9181299a15044fe81310e3a182c00e868f230203042fa8cd70a8227f400886e900c200cc2389313023d013e337808f0d1e00cc66b8011003a041442085f31b4a0144251800f0c96116c0c781eb03ca07bc0d8804f018e0cac20983790f7225aa047c01d19ae10f4082803308e2023c0c040bf8612053c1d1403399ae004400e864f0ca61e6c3248033017e19bc083810500de24dc131410780ae335a05fccd70ca600cc00e80bf00ae041205fccd70c9e26c449b89fc811f004c0e9402185a21dd43bf885d11fe0074082860b28fe48bc38f80130ca6194423c8973111608fc66090a71f16023c0108856811f0acc00e862d0172023c54984470206265c0d58bf31569023e723819325b902063bf87750efa004c3298651002219fc00e808124da0e8c08f8a2b0e620df40838581011e08cc30580bf034e51fc4b980b90f5e222c853823f16de11940818192817f49b4290408f802648bc00e81051b822722040c01d002648bc04781050ca208b400693590ca602042e7860b0eea089414a80111c0601ac93680a982de1dea040c01103223312009c68f0d1a004c329865103ce0204054885b08e2182c8c0898b043902a600980a88103004c04080a9803a04140f3844119ad020600981e70d1e1a3432586530ca2004400e84710c1601bc17d918103620ea40c8898b0152552422d81e903c6129c2318167074501761ed8094802748bc91283db012a593c989808119ae593c05f85f300ba213c00e84431cb21a3c34680132bc6063c47f8da1271e047a05fc5f3046e060c029405d87d60172040d64f0ca601760288cd6809f06c4152860708a1004e0298081003a335c475964f262650fc00991d11cb1004e04080bf003a335c028964f0be60044029804f262604cc3258cbb03c6291cb5983e91b0a0784009938f074623acb3991b5070e1c7c02e88df003a064c09a82a72195064e7148e5f04f6391a09ac1031df9017600e862d14da11fc63181ed0206017415440bf948a014a040c053000e2912029c00f19ae004c028400f80a600740078309271e36a2029c5f3114e591c00e800f06124e3ca4e400f80a6003c3ad9673283d014e00780110be61a3402996730101016619b938a80a70074b19864900b1003e3ad819f245e1ab42f9801d0d1a1a3c0c981b527764bb4007870d03961c7c0ee80bf26264e3c65d8135074607d40f189e5003a080448a8f8b04f2014c5ef814516a1080600e862d022e1e146f285910b3e2f220eec01d1cb106d63ad819f0d1e1a3442e8011003a077432586411aa9067e2f9875b0c4a55840da941e826b04d40cf93dd0ad250420fec52f0a2e3eaa0fcc10120f602c48a841f1a9a603620e7c5e722a1070e01b943a81d304fc642820b01d2330c57186c511e64b02074c13f2d4a03a460f41bb805258620dcc63701f103de6a48e6f007103be0788956810317cc3648081283d025604a90ed01de0bdc1e181bb06cd03be91280f712e50256876922521da00bc02282f1005e10d439240938bd2089a017c9732036007401781b9051243b4afa828f20f645442f486151f6209f404a829b01de089c46787f71e5a201c450826701264492077c2d105ae0d7418a90968127024c25280ef26de343c0e14095805e3ec400e91512bea0a3c83d8289039e0b4416b909707860ab404a8c4b08b24d8a0e7c27d0bd2089c46787f71e5a201c1a088a1224906e687681cf244a06e44468724839f43b4912888d12e50736afe8ea4838703648d841b9808a0bc20dac1cb19ad06166d68839119a0ce20c1c30509f505f604c87b3292d05b600e915082d7) (q (ReplayFast.packedGroup 6 0xf0c4458289007e0254001870f0056405c7a885250071000e04a83db000200fc4c295f50046007480e803305ee0ba4001403f808e010c000829b007e010410f8023012a57d41ed828f1cda41ec1ab827d005d011e0218001053600fc020821f0046011c04a95f51d2e0a3c8c08acb06ae00ba023c04300020a6c01f8041043e008c00595f5051e2b2c6198af1005e12ac1ab866514ae310a021c88d004500fe01f80430067044c10c802307862234a298033232e0a5c1d388f10739010e10f80012be901060b68022807f000401ec023078605ea01dc023003a0cbc02980608063534c07882470236011c084806d0575008e0008973004642f4018817910a23ec2018c0011d49008e02e90ed217a0004018802325be00ec1dc888b01e200fc23c8db5007900fe91781550cba454201ec0010b4e0e9c17683031912106c3a18e1280774b7c018938f001600045a08aef0c6e05ec9329150804700c410b805d21da42f4000810100464b7c42881cd1f6238d401d907b007a0e8c1d3816f06d20bb401f8007089245448c0806f01ea055405885c91e5a168c0698aba807f008c3d78cc1130602cc02a403d8002073496f803100ba002c14d891929a60e242248af116a22cac0758b00806f00042e48324806300044b9402f812a222c0788289187a00049178cdd217a3a9400e8bd306ce0d94905803122a2406c168830b062a0c6c118823f047a024c84b85a320f604e43fb8615100e205c4508265025644941b4813b228100b6000817a805310c42478eb480331ebc1d08cc0802700142a88d451bea33e2000c43507a200049178029005e02ec0098037009a00b2009c0290032004c073802f0232010c85e8e63009d00be08c8019005e015ca48402f805200bc000805f217900be0008115041600640738065007e014420e802f00821bca017c01925be48bc08c802f283e12d2017c0290032004c07390ed19ae14ec0178039051200f2028c0290032004c073860b0e4900fe01480190026039c00096a50e4900a600c8001245e00a402880e7295200fc96f9653028100fe0148001003201440739581295223cc032820b245e502466b854300c6044415f803e80c7335c00082fd271e03a201fc03f1411014600c811900a2372c02bc0570969017e10487ae80a300040218037271e1eba021c057015900de08c8019000248bc77f80051a8a0fb496f8932805300640008073020212dc01481190086014401b8eff09d200146a2886d07da05d48538845010500de0218001245e1ebc022804d053600dc49981df021d01460218119003212d2014c11900020064073806501e65aec014812700a2010c4cd804e80870064917805707de4804b29804280a303cc42d9323124a491414d806311be329c2a280ae809f000461e8aed05364804add8bf080530064073806504160004039922f0202335c08c96bb005201ec26f8057292a43447c581751ff6429c79d90d30a922fd409e81290132216c834404d8f5e0e5c1e9404596122762021c88b26de01940468041233e0a24000962b245e015c35e85bb024900f60ef8724806f00040218483155e1e0c6f5402d92664542014cefd03aa086c68840199b8e00a496f811d022a0004a2a840d245e0a6c00c89d519ae01149dd86f312d900a608e95f280330474022808d00be0004a2a80190ef249b200cca730ac1002e91780b50016006400e897f0032002c21a80092be90066005922f016a0064014802d1dc500a6005804c8033013c005897300ae2eda005d22f0022013c028829b0052006410d85f5195238c492592652c6a27549608a590016080c09782a10492186c4eb8ba8803300a4028829b012a013c37a803728c6006408c885105da3ec40338023032a218c01e406787b6430460f81492115006691780510052518c078809507b6013c03380190906000400988590532148c25a8d4280cf0144014803705365754035922f1e5a013c05a806705da13fc0ca406b851e073201ec029245e014414d80f1012a0f6c027803d0166046c08c91ed009217144c381cd08ba0e8c521816f0766067444c8449027e2d2201ed22f1e5a00dc05a8095039e00a4028829b009e214417683a300aa06546fc90bf1f16422c860827f007901563a588970032575201bc02900a20a6c027822b0452218498c91e5130e170c52c800b039a4b041018249051e218c521402980a20a6c04a801d0052510c79682f514b200dc101816b00aa05b41b4849f03f101464468051245e222c02794630f4a02541ed871905ba073400080130922066c6a140519116013ca3187a502320b740e6404fa71e014491780b511161b1c0788061003a086c105804f23da11b2030c06100d62f4c4bf406b87ee019c8f68f2c80c342f4445828f00522f4cafa4051a45e02d4363805100c23cb401080510b8a2f4c0338e35039a28fc0ab4067aab242fa030d22f016a1b1c028809507b604640299443045217e486090bf183e39fc1688031038242ea029c11900a202541ed897328ba17f2028c01d043617d4027d36b009b04644b9403381a20372017c1fd1779000e80f8e4b1ea23fa42978002805b0024392402b85fe512a006d38f001a222a010cf2d1dc60024392920b02d1003600681a8802b29a40ac4013884200ac09f400f801a17d446c400d820e0034009800f0896) (ReplayFast.packedGroup 6 0x222c3bb8289019e00e446f8f8b2196145486240078002335c2b3800702260f4400a820b245e012c010888b051200e400f822301b200c45fa8c3d1fae1b1c31c802322be14647e54023800e441a00fc00119ae0054010888b245e08c4025856702260864105801f085610b428292df141e173c06c889500de029c09c80bf074d007e66b80150042222c144803900960f4400f80310a210086000829b03e1007e66b804b000648bc445828926de00e44a9809a802b000472c400b969a009400a800b17b60e54010400b804a01ec0118d6f169a03e40d2814503ee167c0058d03071233c41d7825f18fa0a6c5588cd70bca01e42a88186802b00940118d6f169a007c00c80f900562f6c0a281f70b3e3e2c0058d03071233c493b87e50fb2005418281f31ac100562ab925a8017008c6b780f917b6167c03d8b4d0f220054005809d156100ae477801e804b2d3400f801901f232549c78d03101209bc6b0402380f600940118d0326162d3400c8c950686035a012d30b004a4b7c55885e50046340c5a68bdb01f2051400f801900221b0c1c881f301fa33c46b08551031605941a69346804b008c9858d03169a2f6c0fb801f003203e46a1859d017a54cc3f18837077653941a186e7061a3252011cb4d261600641cb8c95068e035a010c34d1a05007e6b6938f1a061e5400f8bdb003203e45a687af2a3e05144dc80d7060e3e2c6b0816319aa0bbc8e0401f9ada2d341a98b4d2a3e335c2b7930b1ade35b400f938f1a05007e10380f90d5e2d3400c8dad03fe50a40c28835106e1d9c66a8813118224a40b994f70b3616441198d431ace065c9a4881f1a9e4a3414a8c7c803300643d180f90786340c00f8b4d004232544048d610ad249a2010c0190786340c00f8b4d03fe4c2c6b78a9d1072208c44087d9065e03e417a82f906ae33540b18021273215442b485c11ac2016436f824f0a3640d2010cb4d140e51e200fc0190786340c19780f917b607ec1dd88390fb2007c1ab8b4d19aa05140b185ab096615445db8ab0803f2f6c00c83c31a06007419780f9002232541d3839d0b52359c1d581a1256e007c13486290a1500668cb8d6d003a03e417c938f1a0600641cd83ab17b6359c6e18b4c80330be41748d6d01f235bc357909d05ee3f34091832f271e340c6d68839119a0b4450e8a1f189200641c78cf1169a1c8ca8f81ff135a045c0c286d90dae18c431d87f50571006617c82f71ada03e46b786af1f9a2f6c0a28b4c802b07fc3c883c1107a1fa45ed801501f2167ca99401597b600546b3818d004a03e200ac0b303fe1e441dc83c110721f645ed8019002a353c0108ab10206008c6b68643070215440718d61028a0594af2402397b6565407c402188f215c441a8813107a21a441c888102020004b0e8cdd07a213b407280ff18fa35b443584ef0cd239bc94687ad23324e1c9f08405098500665ed8d43017a01ea00ac0150e760ee49a48b48802b12dc0ff8791078220f44198bdb08f2139c9a4886b1ace466495e83ff00fd003e96f8001001e5874000800f271e079452c400fa71e085c0248113005600bc0248113042e4e3c00783690746037408d8021118e237a007c11b02260124010938f042e003c1c780dd118e0a2a007c00f002a00849c781da802b07a4089804928820084019938f0002085c2e4820f014a029c521877d0efe0c9c9128023132a036400c400fa71e0e8ca23811b0092510405980210066003c10f82170b4606240d08abb002a00dc01d814d122a00f400d82df0c6e3f2a01ed22f03ee06b43f387e3101e20dca51803d184e332c31b8286807b07dc0d687e7101e1f8444387eb0fc6000c91783ad02c60b0401e89651a66216495e844f0976485468e403d8f1e00f41438acf187100f63c783ad036e0c3c7bd403b807600f409b8bce807b051404b403b82f2000410f803b007a051475c922f037230da01ec33b175900ee0bb833706a21e4401d801b05be18dc955403b94ee231c673403799a60c9200ad22f002a2cf45c28ae514ee2dfa00ac037245e00545a08ae90f2e4ad40fd88392556231c2da8dcb119a07643bb855101920ca459340158f1e18dc143880f11c620ec00a8ad9197e2cea00ad2b5118e005201bc01b15ee2bbc53b8afc80430084019c2f5005f4e3c0008229111657540774021a44a4e3c000802102f500ae1768871074e255c2e380dd295500868f685c710a2044c0249441271e000410b811b11160a24010802f089200ac06581bd02960842015c88b0512046c7c58cd700560e8c000888b0512066455d817114de00e2017c00f271e000401090d123da17142e1822905da335c2a894410166307c91782171266035401b83a3005e53342d18a3f034227545a48d9510b218dc0e4402fa71e222c14480010042046c8f685c710a23e2c66b81130092510410b8071005700e40df960280434e3c445811b23da170c0248021019606f404f402391160a5c037806d1576168a010ce35271e05bc1d1888b052e47b42e3885102265104445828902363e2c01087750766141c108402191160a2408d8cd700720284b01400fa5be4994912800e800700040118003288600f2001c03f0046007404a83db00061dac9178f2d0002073c08095f5130a00ac118802103863f6a015c3c30045000e0118003078600ec01740038046)))) (q (q (ReplayFast.packedGroup 5 0x289c4dc8d650042065c06880c4804302cc5ef8b352a65005e10588c70006005c26a800b000e0cbc00080212c3233745a28c7b03fe4202010cdcb002a082c2b7802124da065c3ba8589022613f40df4021802e002cac180210b42166c5ea4021800e0cbc97587692101005e6e5800b002e001c6a2832f000a15ec41c88cd03fe15440869080802f0014003832f0f462edc936855100fa55e404540158016001c1978015002e00840028d3b03fe1994840402180064b7c00a801f0016001c19784d5168a35340ff88651885007e6a984d51a8d005e96f922f1265005696f922f002e24cc00a4017a5be0f4400383c30376176c1fd80b300160cbc5138b511ad635c42bd8153107a35943f4841506de0dc45ef818d262a357200ac3d1002e00546a0859100f9005e00a85950b36355a00ac007078606ec2ed8aa7016603cc00592df04160cbc00a801701a20aac728888a802f560c02d4015834a373c5b587691211002e96f80070786000c67c8b311a0e135431a8cfb0016562400383c303762a9c4fa80d1002a524493681970e22299437b4015800e0f0c6838cf9003a34042ca916c8017001c1e1800319f2135467d81bb25be341c31a800b000e071400e80032922012c7e3848f1f35002e00383c3000633e426a8cfb037602cc96f8d070c6a2cc4105801d177e16840fb837519d6002c22780151a02068412a8fcb000e04b417b8e22802b063495e92cb035d002e00383c30376082c90a95b50ef219dc339938d299a09540d0800a8027000c00094f3220d001e00780068017082c8f785b50ef24852003c20b0002001c9c78a58800f00541e880070042004c00f80cd01aa034c96f8cd7128248bc2b7848901122a2c00b806f01ce002c4838045048a3e2c8688289014600d431b8039028a2f7a00bc2490de21272009c0011282082c011801305360e5c1ca8017151647d2009ccd71282008c05d86ad0226082c445829725be2a2ca108025027216f4037823d032e05fc07388df038e004a012c001002e335c2b78a8b120e0922011c0bb0002335c2a88025000500861e880070002335c2a88003004202ec9708023004b4e3c6538c0d004a4c2c0a34025a45e24cc51880aa80474e3c01080bb000e0f4400a820b004a0c2496f888b052e09cc970922f02262b04981918111be039c0114025800e4b8405d83d1245e005401880e725be1ebc011c93321a10086089820b01aa033400f86b90041007e06a8204800f044c105800725be03b406a8489003e0384010c0d325be005410c820b06121a2401385bd04122b0200fccd7000e1224069820b01da4b7c2b3811307a2088c366938f0b6a) (ReplayFast.packedGroup 4 0xa240ad81130002034c2e485a3157626ec4474017800e0cbc9178c1115ca2f2c0ff88dd106e203405a863d10ca0a14605825d0e810056003832f1a2605740028aa900fa501c686400b9b96001c1e194d1000e0f0c00580171b960f4400f92970eee005496f8d710aa20cbc5ef8d07042a20d4409883d0fd220e440087d92b062d445148a25144e00041b3836505d21724345832d0eda08cc1ee825900ea01dc6ae814502a2075c0e8816100120a340d6817d1845007e99d8006802f001c1e1800111de03546da8abd0185005600f8021002a005c00383c3003a2cc467e859f028a4cec7e34017800e007c01080150016005c9a483d125be0cbcac195b9106a20dc40988c1004603dc12e83ca8047001c197957912962d3a010c3d1003e001c1e1832f177e2f5400d8bdd2b0618dc35786cb0ece50a200bc01f000e0f0c00b8bbf17b22f5400d95830e4216446a5401f8aa2335a00bc00707864b7c3c7832f002a007c0fb801715c600846808cfd1a0a1c840c68de6804307dcabc82b4803f2cc45a595831109005e0fb8017056a33f200bc1f70b3e55e40348cff01b6340200ad2df000e0f0c1978637006a366c619400ba5be48bc0058933002d002e00a800b25be001c1e1832f0006351c5a8801f0af606ec553883d0fd20f446b88d5d16a2)) (q (ReplayFast.packedGroup 2 0x7400180010052004c24a91008013000c26f800a800b082c4638dcb003e001c00083a7111a0a244d782e906ca0084025821128660e8c059800f252e1e2c2a8801d09a200e492785030586068400485a302be001400a801b002e18e4b0d4015801e00042ce9614800b001c197808b000a00540a283068043) (q (ReplayFast.packedGroup 1 0x1a000d2df000e0f0c105800300022962001c20b118e372c00f8007074e26bc1748365111a00840258005000637fc03e4003800e48bc0048019000e) (ReplayFast.packedGroup 0 0x271e003415683d1041200b410480110226000434380cb1586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32151 : (runProg 6 (evenMask 217) (s32151,get4 s32151 0) p32151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,(R Z7250 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4530,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1787,(R Z5177 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2610 49),(R Z6555 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z163,Z3719,Z7481,Z163⟩,⟨Z1095,Z4757,Z1095,Z1095⟩,⟨Z1928,(R Z5491 u106 106),Z1928,Z1928⟩,⟨Z2862,Z6823,Z2862,Z2862⟩⟩,⟨⟨Z353,Z4000,(R (R (R Z7763 u52 52) u110 110) u116 116),Z353⟩,⟨(R u94 Z1331 94),(R Z4956 u76 76),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2130 u106 106),Z5712,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3096 u52 52),Z6981,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z588,(R Z4290 u86 86),Z588,Z588⟩,⟨Z1490,(R Z5049 u76 76),Z1490,Z1490⟩,⟨Z2340,(R Z5800 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3256 127),Z7108,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7278,(R u65 Z30 65)⟩,⟨(R u20 Z875 20),Z4580,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1818,(R Z5337 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6713,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7645 u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),Z4840,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1944,Z5557,Z1944,Z1944⟩,⟨(R u113 Z2947 113),(R Z6863 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R Z4070 u76 76),(R Z7797 u104 104),Z406⟩,⟨Z1382,(R Z4986 u76 76),Z1382,Z1382⟩,⟨Z2149,Z5731,Z2149,Z2149⟩,⟨(R u63 Z3127 63),(R (R Z7013 u52 52) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4330,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1549 94),(R Z5087 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2368,Z5827,Z2368,Z2368⟩,⟨(R u127 Z3295 127),Z7139,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7340 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z962,Z4628,Z962,Z962⟩,⟨Z1853,(R Z5373 u86 86),Z1853,Z1853⟩,⟨Z2776,Z6747,Z2776,Z2776⟩⟩,⟨⟨Z269,Z3847,(R Z7672 u104 104),Z269⟩,⟨Z1265,Z4877,Z1265,Z1265⟩,⟨Z2002,Z5598,Z2002,Z2002⟩,⟨Z3002,Z6889,Z3002,Z3002⟩⟩,⟨⟨Z459,(R Z4126 u86 86),(R (R (R Z7820 u52 52) u104 104) u116 116),Z459⟩,⟨(R u20 Z1405 20),(R Z5011 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2223,Z5756,Z2223,Z2223⟩,⟨Z3194,(R Z7032 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z709 94),(R Z4396 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5139,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R Z7164 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,Z7411,(R u65 Z116 65)⟩,⟨Z1032,Z4704,Z1032,Z1032⟩,⟨Z1900,(R (R Z5397 u86 86) u106 106),Z1900,Z1900⟩,⟨(R Z2805 u86 86),Z6783,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z298 u86 86),Z3876,Z7743,(R Z298 u86 86)⟩,⟨Z1304,(R (R Z4914 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2043,(R Z5635 u106 106),Z2043,Z2043⟩,⟨(R u127 Z3045 127),Z6934,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4188,(R (R Z7841 u52 52) u116 116),(R u15 Z513 15)⟩,⟨(R Z1443 u76 76),(R (R Z5029 u76 76) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2257,Z5776,Z2257,Z2257⟩,⟨(R u63 Z3233 63),Z7062,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1734,Z5157,Z1734,Z1734⟩,⟨(R u113 Z2540 113),(R Z6087 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R (R Z7199 u52 52) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,Z7256,(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4548,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1796,Z5182,Z1796,Z1796⟩,⟨(R u113 Z2635 113),(R (R Z6619 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R (R Z7487 u52 52) u116 116),(R Z189 u76 76)⟩,⟨Z1129,(R Z4761 u106 106),Z1129,Z1129⟩,⟨Z1932,Z5534,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u52 52),Z6828,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z376 u24 24),Z4016,(R (R Z7767 u52 52) u116 116),(R Z376 u24 24)⟩,⟨Z1338,(R Z4968 u76 76),Z1338,Z1338⟩,⟨Z2135,Z5717,Z2135,Z2135⟩,⟨Z3107,Z6996,Z3107,Z3107⟩⟩,⟨⟨Z618,(R Z4304 u86 86),Z618,Z618⟩,⟨(R u94 Z1527 94),(R Z5073 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5806,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7114 u110 110),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7284 u52 52) u116 116),Z35⟩,⟨(R (R Z911 u84 84) u86 86),Z4587,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1823,(R Z5342 u86 86),Z1823,Z1823⟩,⟨(R u113 Z2745 113),Z6719,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7650,(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4857,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1969,Z5564,Z1969,Z1969⟩,⟨(R u113 Z2956 113),(R Z6868 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4084 u76 76),Z7803,(R u1 Z423 1)⟩,⟨Z1390,(R Z4991 u76 76),Z1390,Z1390⟩,⟨Z2153,(R Z5736 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R Z7017 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z682,Z4338,Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5112,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7150,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7359 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),Z4648,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5379 u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2781,Z6756,Z2781,Z2781⟩⟩,⟨⟨Z273,Z3858,(R (R Z7679 u52 52) u116 116),Z273⟩,⟨Z1283,(R Z4888 u106 106),Z1283,Z1283⟩,⟨(R (R Z2024 u104 104) u111 111),Z5603,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),(R (R Z6898 u52 52) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z478,Z4140,(R Z7825 u104 104),Z478⟩,⟨(R u20 Z1409 20),(R Z5015 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2237 u111 111),(R Z5761 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3201 u30 30),Z7036,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4420,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),Z5143,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2528 113),Z5866,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7169 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R (R Z7431 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z1048,Z4732,Z1048,Z1048⟩,⟨Z1911,(R (R Z5402 u86 86) u106 106),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R Z6790 u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7749 u104 104),(R u15 Z309 15)⟩,⟨(R u94 Z1315 94),(R Z4920 u76 76),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2052 u48 48),Z5650,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3056 127),Z6941,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4262 u86 86),(R (R Z7846 u52 52) u116 116),(R u15 Z531 15)⟩,⟨Z1447,(R Z5034 u76 76),Z1447,Z1447⟩,⟨(R u112 Z2274 112),Z5781,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3238 63),Z7070,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4488 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1750,Z5162,Z1750,Z1750⟩,⟨(R u49 Z2548 49),(R Z6155 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R Z7220 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R (R Z7269 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4561 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,Z5191,Z1800,Z1800⟩,⟨(R u49 Z2701 49),(R (R Z6663 u52 52) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3741,(R (R Z7594 u52 52) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R Z4786 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1936,(R Z5544 u106 106),Z1936,Z1936⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6845 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z380,Z4044,(R (R (R Z7779 u52 52) u104 104) u116 116),Z380⟩,⟨Z1364,(R Z4976 u76 76),Z1364,Z1364⟩,⟨Z2141,Z5722,Z2141,Z2141⟩,⟨Z3116,(R Z7005 u110 110),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z645 79),Z4314,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1533 94),(R Z5078 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2354,(R Z5817 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z7130 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R Z7289 u110 110),(R u1 Z39 1)⟩,⟨(R Z915 u86 86),Z4600,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1831,(R Z5360 u86 86),Z1831,Z1831⟩,⟨Z2762,Z6731,Z2762,Z2762⟩⟩,⟨⟨Z244,Z3826,(R Z7660 u104 104),Z244⟩,⟨Z1236,Z4865,Z1236,Z1236⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5571 u106 106),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2978,(R Z6874 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),Z7811,(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R Z5002 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7021 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4350,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5120 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z5844 u106 106),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3324,(R (R (R Z7155 u52 52) u104 104) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R (R Z7374 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z978 20),(R Z4664 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1873,(R (R Z5383 u86 86) u106 106),Z1873,Z1873⟩,⟨Z2791,(R (R Z6761 u52 52) u116 116),Z2791,Z2791⟩⟩,⟨⟨Z284,Z3862,(R (R Z7685 u52 52) u116 116),Z284⟩,⟨Z1288,Z4896,Z1288,Z1288⟩,⟨(R Z2029 u111 111),Z5611,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3016 u106 106),Z6907,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z502,Z4154,(R (R (R Z7830 u52 52) u104 104) u116 116),Z502⟩,⟨Z1413,(R Z5020 u76 76),Z1413,Z1413⟩,⟨Z2242,Z5766,Z2242,Z2242⟩,⟨(R u94 Z3210 94),(R Z7046 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4432,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z5907,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R (R Z7185 u52 52) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3694,Z7451,Z139⟩,⟨(R Z1070 u86 86),(R Z4740 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,(R Z5415 u86 86),Z1919,Z1919⟩,⟨(R u127 Z2841 127),(R Z6811 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7754,(R u79 Z334 79)⟩,⟨(R u94 Z1321 94),(R (R Z4942 u76 76) u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2084,Z5669,Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R (R Z6968 u52 52) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4272 u86 86),(R Z7851 u110 110),(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R (R Z5039 u76 76) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z7081,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4506,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1759 u106 106),Z5166,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R (R Z6339 u52 52) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,Z7229,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R (R Z7274 u104 104) u110 110),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4568,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z5331 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R (R (R Z6691 u52 52) u110 110) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R Z7617 u104 104),(R u1 Z200 1)⟩,⟨Z1181,(R Z4797 u86 86),Z1181,Z1181⟩,⟨Z1940,Z5551,Z1940,Z1940⟩,⟨(R u49 Z2932 49),(R Z6856 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4060 u76 76) u86 86),(R (R (R Z7791 u52 52) u110 110) u116 116),(R u88 Z391 88)⟩,⟨Z1371,(R Z4981 u76 76),Z1371,Z1371⟩,⟨Z2145,Z5726,Z2145,Z2145⟩,⟨(R Z3121 u116 116),(R Z7009 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4322,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1542 94),(R Z5082 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2358,(R Z5822 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R (R Z7134 u52 52) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R Z7304 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u20 Z925 20),Z4620,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1842 u52 52),(R Z5368 u86 86),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2769,(R Z6741 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z262,Z3830,(R Z7668 u104 104),Z262⟩,⟨Z1259,(R Z4869 u106 106),Z1259,Z1259⟩,⟨Z1978,Z5585,Z1978,Z1978⟩,⟨Z2990,(R (R Z6881 u52 52) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R Z4112 u76 76),(R (R Z7815 u52 52) u116 116),(R u65 Z449 65)⟩,⟨Z1401,(R Z5006 u76 76),Z1401,Z1401⟩,⟨Z2214,Z5752,Z2214,Z2214⟩,⟨Z3175,(R Z7027 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z702,Z4368,Z702,Z702⟩,⟨Z1606,Z5126,Z1606,Z1606⟩,⟨(R u49 Z2510 49),(R Z5851 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R (R Z7160 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R (R Z7389 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z4684,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z1894,(R Z5388 u86 86),Z1894,Z1894⟩,⟨(R Z2801 u86 86),(R (R Z6776 u52 52) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),Z3868,(R (R Z7738 u52 52) u116 116),(R Z294 u86 86)⟩,⟨Z1297,(R Z4910 u76 76),Z1297,Z1297⟩,⟨Z2036,Z5616,Z2036,Z2036⟩,⟨(R u63 Z3023 63),(R (R Z6914 u52 52) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4164 u106 106),(R (R (R Z7837 u52 52) u110 110) u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1427,(R Z5024 u76 76),Z1427,Z1427⟩,⟨Z2250,(R Z5771 u106 106),Z2250,Z2250⟩,⟨(R u94 Z3218 94),Z7051,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z737 15),Z4448,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6001 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7193,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3704,(R (R Z7470 u104 104) u110 110),(R u20 Z158 20)⟩,⟨Z1075,(R (R Z4744 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R u127 Z2850 127),Z6819,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3980,(R Z7759 u110 110),(R u79 Z343 79)⟩,⟨(R u94 Z1327 94),(R (R Z4949 u76 76) u86 86),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2108,Z5708,Z2108,Z2108⟩,⟨(R Z3092 u52 52),Z6976,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z579,(R Z4279 u86 86),Z579,Z579⟩,⟨(R u94 Z1480 94),(R Z5044 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2318,Z5795,Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z7101,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4518,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1763 u106 106),(R Z5172 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2576 113),(R Z6465 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,Z7233,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,Z7252,(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z4532,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1788,Z5178,Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R (R Z6559 u52 52) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z174,Z3722,(R (R (R Z7483 u52 52) u110 110) u116 116),Z174⟩,⟨(R (R Z1097 u24 24) u30 30),Z4758,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1929,(R Z5492 u106 106),Z1929,Z1929⟩,⟨(R (R Z2881 u24 24) u52 52),Z6824,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z366,Z4004,(R Z7764 u110 110),Z366⟩,⟨(R u94 Z1332 94),(R Z4957 u76 76),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2131 u106 106),Z5714,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3097 u52 52),Z6993,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z589,(R Z4294 u86 86),Z589,Z589⟩,⟨Z1491,(R Z5054 u76 76),Z1491,Z1491⟩,⟨Z2341,(R Z5801 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3257 127),Z7110,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7279 u110 110),(R u65 Z31 65)⟩,⟨(R u20 Z878 20),Z4584,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1819,(R Z5338 u86 86),Z1819,Z1819⟩,⟨(R u113 Z2739 113),Z6714,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,Z7646,(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4849,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1956,Z5558,Z1956,Z1956⟩,⟨(R u113 Z2952 113),(R (R Z6865 u104 104) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4072 u76 76),(R (R Z7799 u104 104) u110 110),(R u1 Z414 1)⟩,⟨Z1387,(R Z4988 u76 76),Z1387,Z1387⟩,⟨Z2150,(R Z5732 u106 106),Z2150,Z2150⟩,⟨(R u63 Z3128 63),Z7014,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z4332,Z669,Z669⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5093,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2369 u48 48),Z5830,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7142 u52 52) u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7341,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z4632,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,(R Z5374 u86 86),Z1859,Z1859⟩,⟨Z2777,Z6748,Z2777,Z2777⟩⟩,⟨⟨Z270,Z3848,(R Z7674 u110 110),Z270⟩,⟨Z1268,(R Z4883 u106 106),Z1268,Z1268⟩,⟨Z2003,Z5599,Z2003,Z2003⟩,⟨Z3004,Z6891,Z3004,Z3004⟩⟩,⟨⟨Z471,Z4130,(R Z7821 u104 104),Z471⟩,⟨Z1406,(R Z5012 u76 76),Z1406,Z1406⟩,⟨Z2224,Z5758,Z2224,Z2224⟩,⟨Z3198,(R Z7033 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u94 Z711 94),Z4400,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5140,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2525 113),Z5860,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7166,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,Z7422,(R u65 Z117 65)⟩,⟨Z1038,Z4708,Z1038,Z1038⟩,⟨Z1901,(R (R Z5398 u86 86) u106 106),Z1901,Z1901⟩,⟨Z2806,Z6785,Z2806,Z2806⟩⟩,⟨⟨(R Z299 u86 86),Z3877,(R Z7744 u110 110),(R Z299 u86 86)⟩,⟨Z1308,(R Z4915 u76 76),Z1308,Z1308⟩,⟨Z2046,(R Z5637 u106 106),Z2046,Z2046⟩,⟨(R u127 Z3049 127),Z6936,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4254 u86 86),Z7842,(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5030 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2258,Z5777,Z2258,Z2258⟩,⟨(R u63 Z3234 63),(R (R Z7065 u52 52) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4476,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1735,(R Z5158 u106 106),Z1735,Z1735⟩,⟨Z2541,(R (R Z6091 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3452,Z7201,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R (R Z7262 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4552,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1797,Z5184,Z1797,Z1797⟩,⟨(R u113 Z2636 113),Z6623,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z7571 u104 104),(R Z190 u84 84)⟩,⟨(R Z1153 u24 24),Z4762,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1933,(R Z5535 u106 106),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6841 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4024 u106 106),(R (R Z7773 u52 52) u116 116),(R Z377 u24 24)⟩,⟨Z1341,(R Z4969 u76 76),Z1341,Z1341⟩,⟨Z2138,(R Z5718 u106 106),Z2138,Z2138⟩,⟨Z3109,(R Z6997 u110 110),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z621 15),(R Z4306 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1529 94),(R Z5074 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5809,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3264,(R (R Z7115 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z7285,(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4588,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1825,(R Z5349 u86 86),Z1825,Z1825⟩,⟨Z2750,(R Z6724 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3810,Z7651,(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4859,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5567 u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R Z6870 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4086 u76 76),(R Z7804 u110 110),(R u1 Z426 1)⟩,⟨Z1392,(R Z4992 u76 76),Z1392,Z1392⟩,⟨Z2154,(R Z5737 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R (R Z7018 u104 104) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4342 u106 106),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5113,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7152 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z7361,(R u65 Z68 65)⟩,⟨Z969,(R Z4650 u106 106),Z969,Z969⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5380 u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2782,(R Z6757 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z275,Z3859,(R (R (R Z7682 u52 52) u110 110) u116 116),Z275⟩,⟨Z1285,Z4889,Z1285,Z1285⟩,⟨(R (R Z2025 u104 104) u111 111),Z5605,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3013,Z6899,Z3013,Z3013⟩⟩,⟨⟨Z483,Z4144,(R (R (R (R Z7827 u52 52) u104 104) u110 110) u116 116),Z483⟩,⟨Z1410,(R Z5016 u76 76),Z1410,Z1410⟩,⟨(R Z2238 u111 111),Z5762,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3202 u30 30),Z7038,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5145,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z5867,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z7170 u52 52) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,Z7432,(R u65 Z128 65)⟩,⟨Z1063,(R Z4733 u76 76),Z1063,Z1063⟩,⟨Z1912,(R Z5405 u86 86),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6792,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R (R Z7750 u104 104) u110 110),(R u15 Z320 15)⟩,⟨Z1317,(R (R Z4938 u76 76) u86 86),Z1317,Z1317⟩,⟨Z2053,Z5653,Z2053,Z2053⟩,⟨(R u127 Z3057 127),(R (R Z6943 u52 52) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4266 u86 86),(R (R Z7847 u52 52) u116 116),(R u79 Z550 79)⟩,⟨Z1465,(R Z5035 u76 76),Z1465,Z1465⟩,⟨Z2276,Z5782,Z2276,Z2276⟩,⟨(R u63 Z3239 63),Z7074,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4492,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1751,Z5163,Z1751,Z1751⟩,⟨(R u49 Z2549 49),(R (R Z6159 u52 52) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R (R Z7224 u52 52) u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7270,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4562 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5318 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6667,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3742,Z7596,Z194⟩,⟨(R u88 Z1159 88),(R Z4789 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1937,Z5546,Z1937,Z1937⟩,⟨Z2912,Z6847,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),Z4048,(R (R Z7784 u52 52) u116 116),(R u88 Z382 88)⟩,⟨Z1366,(R Z4977 u76 76),Z1366,Z1366⟩,⟨Z2142,Z5723,Z2142,Z2142⟩,⟨(R Z3118 u116 116),(R (R Z7006 u52 52) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4316,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1536 94),(R Z5079 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2355,(R Z5818 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7290 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z917,Z4604,Z917,Z917⟩,⟨Z1833,(R Z5363 u86 86),Z1833,Z1833⟩,⟨Z2766,Z6735,Z2766,Z2766⟩⟩,⟨⟨Z247,Z3827,Z7662,Z247⟩,⟨Z1241,Z4866,Z1241,Z1241⟩,⟨(R Z1975 u110 110),Z5572,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2981,(R (R Z6875 u52 52) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4096 u76 76) u106 106),(R (R (R Z7812 u52 52) u110 110) u116 116),(R u65 Z441 65)⟩,⟨Z1397,(R Z5003 u76 76),Z1397,Z1397⟩,⟨Z2191,Z5744,Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R Z7023 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4358,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5121,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z5845 u106 106),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3325,(R Z7157 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R (R (R Z7380 u52 52) u104 104) u116 116),Z87⟩,⟨(R u20 Z984 20),(R Z4668 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1880,(R Z5384 u86 86),Z1880,Z1880⟩,⟨Z2793,Z6763,Z2793,Z2793⟩⟩,⟨⟨Z286,Z3863,(R (R Z7686 u52 52) u116 116),Z286⟩,⟨Z1290,Z4897,Z1290,Z1290⟩,⟨Z2031,Z5612,Z2031,Z2031⟩,⟨(R Z3017 u106 106),Z6908,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4156,(R (R (R Z7831 u52 52) u104 104) u116 116),(R Z506 u76 76)⟩,⟨(R u20 Z1414 20),(R Z5021 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2244,Z5767,Z2244,Z2244⟩,⟨(R u94 Z3212 94),Z7047,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4440,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5149,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z5915,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7189,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R (R Z7458 u52 52) u116 116),Z141⟩,⟨(R Z1071 u86 86),(R Z4741 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,(R Z5416 u86 86),Z1920,Z1920⟩,⟨(R u127 Z2846 127),(R Z6814 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R Z7755 u110 110),(R u79 Z335 79)⟩,⟨Z1324,(R (R Z4943 u76 76) u86 86),Z1324,Z1324⟩,⟨Z2104,Z5674,Z2104,Z2104⟩,⟨Z3068,Z6972,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R Z4274 u86 86),(R (R Z7852 u52 52) u116 116),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R (R Z5040 u76 76) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2300,(R Z5789 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z7095,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4512,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1760 u106 106),Z5167,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2573 113),(R (R Z6439 u52 52) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z7230,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3561,(R (R (R Z7275 u52 52) u104 104) u116 116),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4572,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5332 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z6695 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3747,Z7622,(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R Z4798 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1941,(R Z5552 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2940 113),Z6857,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4062 u76 76),(R Z7793 u110 110),(R u88 Z393 88)⟩,⟨Z1375,(R Z4982 u76 76),Z1375,Z1375⟩,⟨Z2146,Z5727,Z2146,Z2146⟩,⟨(R Z3122 u116 116),Z7010,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4324,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1545 94),(R Z5083 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2365,Z5823,Z2365,Z2365⟩,⟨(R u127 Z3292 127),Z7135,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,Z7320,(R u1 Z44 1)⟩,⟨Z937,(R Z4622 u106 106),Z937,Z937⟩,⟨(R Z1843 u52 52),(R Z5370 u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2771,Z6742,Z2771,Z2771⟩⟩,⟨⟨Z263,Z3831,(R (R Z7669 u104 104) u110 110),Z263⟩,⟨Z1260,Z4874,Z1260,Z1260⟩,⟨Z1981,Z5586,Z1981,Z1981⟩,⟨Z2992,(R (R Z6882 u52 52) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4114 u76 76),(R (R Z7816 u52 52) u116 116),(R u65 Z450 65)⟩,⟨(R u20 Z1402 20),(R Z5007 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2217,Z5753,Z2217,Z2217⟩,⟨Z3177,(R (R Z7028 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u94 Z703 94),Z4370,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5129,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2514 49),(R Z5852 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,Z7161,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R (R (R Z7392 u52 52) u110 110) u116 116),(R u1 Z101 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z4688,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z1896,(R Z5389 u86 86),Z1896,Z1896⟩,⟨(R Z2802 u86 86),Z6778,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z295,Z3873,Z7740,Z295⟩,⟨Z1298,(R Z4911 u76 76),Z1298,Z1298⟩,⟨Z2037,(R Z5618 u106 106),Z2037,Z2037⟩,⟨(R u63 Z3024 63),Z6915,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4172,(R Z7838 u110 110),(R Z510 u106 106)⟩,⟨Z1433,(R Z5026 u76 76),Z1433,Z1433⟩,⟨Z2251,(R Z5772 u106 106),Z2251,Z2251⟩,⟨(R u94 Z3221 94),Z7052,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z738 15),Z4460,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1712,Z5154,Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R Z6013 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,(R Z7195 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3706,(R (R (R Z7471 u52 52) u104 104) u116 116),Z159⟩,⟨Z1082,(R Z4745 u76 76),Z1082,Z1082⟩,⟨Z1925,Z5465,Z1925,Z1925⟩,⟨(R u127 Z2852 127),Z6820,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3986 u86 86),(R (R Z7760 u52 52) u116 116),(R u79 Z344 79)⟩,⟨Z1328,(R (R Z4950 u76 76) u86 86),Z1328,Z1328⟩,⟨Z2109,Z5709,Z2109,Z2109⟩,⟨(R Z3093 u52 52),(R Z6978 u110 110),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z580,(R Z4280 u86 86),Z580,Z580⟩,⟨(R u94 Z1481 94),(R Z5045 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2319,(R Z5796 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R (R Z7104 u52 52) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4520,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R Z5173 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2577 113),(R Z6467 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,(R (R Z7235 u52 52) u116 116),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3515,(R (R Z7254 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4536,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1789,Z5180,Z1789,Z1789⟩,⟨(R u113 Z2633 113),Z6563,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z180,Z3724,(R Z7485 u110 110),Z180⟩,⟨(R (R Z1100 u24 24) u30 30),Z4759,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1930,Z5510,Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6825 u110 110),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z368,Z4008,(R Z7765 u110 110),Z368⟩,⟨(R u94 Z1333 94),(R Z4964 u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2133 u106 106),Z5715,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3100,(R Z6994 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z590,(R Z4296 u86 86),Z590,Z590⟩,⟨Z1492,(R Z5055 u76 76),Z1492,Z1492⟩,⟨(R (R Z2342 u110 110) u111 111),Z5802,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u127 Z3259 127),(R Z7111 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z7280 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z879 20),Z4585,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,(R Z5339 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2743 113),Z6716,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R Z7648 u110 110),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4852 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1957,(R Z5559 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2953 113),(R (R (R Z6866 u52 52) u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4074 u76 76),(R (R (R Z7800 u52 52) u104 104) u116 116),(R u1 Z415 1)⟩,⟨Z1388,(R Z4989 u76 76),Z1388,Z1388⟩,⟨Z2151,(R Z5733 u106 106),Z2151,Z2151⟩,⟨(R u63 Z3140 63),Z7015,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4334,Z671,Z671⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5105,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2370 u48 48),Z5831,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3297 127),Z7146,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7342,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),Z4640,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5375 u86 86) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2778,Z6751,Z2778,Z2778⟩⟩,⟨⟨Z271,Z3849,(R (R Z7675 u52 52) u116 116),Z271⟩,⟨Z1273,(R Z4884 u106 106),Z1273,Z1273⟩,⟨Z2015,Z5600,Z2015,Z2015⟩,⟨Z3006,Z6895,Z3006,Z3006⟩⟩,⟨⟨Z472,Z4132,(R Z7822 u104 104),Z472⟩,⟨Z1407,(R Z5013 u76 76),Z1407,Z1407⟩,⟨Z2235,Z5759,Z2235,Z2235⟩,⟨(R Z3199 u30 30),(R (R Z7034 u52 52) u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z714 94),Z4404,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5141 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2526 113),Z5861,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R (R Z7167 u52 52) u110 110) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,Z7424,(R u65 Z118 65)⟩,⟨Z1045,Z4724,Z1045,Z1045⟩,⟨Z1905,(R (R Z5400 u86 86) u106 106),Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R Z6786 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3878,Z7746,Z300⟩,⟨(R Z1311 u30 30),(R Z4918 u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2049,Z5642,Z2049,Z2049⟩,⟨(R u127 Z3050 127),Z6937,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4258 u86 86),(R (R (R Z7843 u52 52) u110 110) u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5031 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,Z5778,Z2262,Z2262⟩,⟨(R u63 Z3235 63),Z7067,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4480,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1736,Z5159,Z1736,Z1736⟩,⟨(R u49 Z2546 49),Z6095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,Z7215,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7263,(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4556,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1798,Z5185,Z1798,Z1798⟩,⟨(R Z2645 u116 116),(R (R (R Z6643 u52 52) u104 104) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3738,(R (R Z7575 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),Z4763,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1934,Z5540,Z1934,Z1934⟩,⟨(R u88 Z2889 88),Z6842,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z378 u24 24),Z4032,(R Z7776 u104 104),(R Z378 u24 24)⟩,⟨Z1343,(R Z4970 u76 76),Z1343,Z1343⟩,⟨Z2139,Z5719,Z2139,Z2139⟩,⟨Z3110,(R (R Z6998 u52 52) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1530 94),(R Z5075 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2347 u111 111),Z5814,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R (R (R Z7287 u52 52) u110 110) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4592,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1827,(R Z5350 u86 86),Z1827,Z1827⟩,⟨Z2753,(R Z6727 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3813,Z7655,(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4861 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5569 u106 106),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2965,(R (R Z6871 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4088 u76 76),Z7807,(R u65 Z434 65)⟩,⟨Z1393,(R Z4993 u76 76),Z1393,Z1393⟩,⟨Z2155,Z5738,Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R (R (R Z7019 u52 52) u104 104) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4344 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5116,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7153 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R Z7367 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u20 Z972 20),(R Z4652 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5381 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2787,Z6759,Z2787,Z2787⟩⟩,⟨⟨Z277,Z3860,(R Z7683 u110 110),Z277⟩,⟨Z1286,Z4892,Z1286,Z1286⟩,⟨(R (R Z2027 u104 104) u111 111),Z5606,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3014 u106 106),Z6904,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z484,Z4148,(R (R Z7828 u104 104) u110 110),Z484⟩,⟨(R u20 Z1411 20),(R Z5018 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2240 u111 111),Z5763,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3203 u30 30),Z7041,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z728 15),Z4424,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z5868,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R Z7171 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,Z7433,(R u65 Z129 65)⟩,⟨Z1064,(R (R Z4735 u76 76) u86 86),Z1064,Z1064⟩,⟨Z1917,(R Z5406 u86 86),Z1917,Z1917⟩,⟨(R u127 Z2837 127),Z6808,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R (R (R Z7751 u52 52) u104 104) u116 116),(R u79 Z328 79)⟩,⟨(R u94 Z1319 94),(R (R Z4939 u76 76) u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2056 u48 48),Z5661,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u127 Z3061 127),Z6959,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4268 u86 86),(R (R (R Z7849 u52 52) u110 110) u116 116),(R u79 Z551 79)⟩,⟨(R Z1468 u30 30),(R (R Z5036 u76 76) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u112 Z2285 112),Z5786,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3241 63),(R Z7078 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4496,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1754,Z5164,Z1754,Z1754⟩,⟨(R u49 Z2550 49),(R (R Z6223 u52 52) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7225,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7272 u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4563 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R (R Z5320 u86 86) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6675 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3743,(R (R Z7602 u52 52) u116 116),(R u1 Z195 1)⟩,⟨(R u88 Z1161 88),(R (R Z4792 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1938,Z5548,Z1938,Z1938⟩,⟨(R u49 Z2920 49),(R Z6852 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4052 u76 76),Z7786,(R u88 Z385 88)⟩,⟨Z1369,(R Z4979 u76 76),Z1369,Z1369⟩,⟨Z2143,Z5724,Z2143,Z2143⟩,⟨(R Z3119 u116 116),Z7007,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4318,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1538 94),(R Z5080 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2356,(R Z5820 u106 106),Z2356,Z2356⟩,⟨(R u63 Z3271 63),Z7132,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7291 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z922 20),Z4609,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1836,(R Z5364 u86 86),Z1836,Z1836⟩,⟨Z2767,Z6736,Z2767,Z2767⟩⟩,⟨⟨Z250,Z3828,(R (R Z7664 u52 52) u116 116),Z250⟩,⟨Z1242,Z4867,Z1242,Z1242⟩,⟨(R (R Z1976 u104 104) u110 110),Z5575,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2984,(R (R (R Z6878 u52 52) u110 110) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R Z7813 u110 110),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),(R Z5004 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2211,Z5745,Z2211,Z2211⟩,⟨(R u127 Z3165 127),(R (R Z7024 u52 52) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4362,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5124,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z5846 u106 106),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R (R Z7385 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4672 u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1892,(R Z5385 u86 86),Z1892,Z1892⟩,⟨Z2796,Z6766,Z2796,Z2796⟩⟩,⟨⟨Z288,Z3864,Z7687,Z288⟩,⟨Z1291,(R (R Z4905 u76 76) u86 86),Z1291,Z1291⟩,⟨Z2033,Z5614,Z2033,Z2033⟩,⟨Z3018,(R Z6910 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4158,(R Z7833 u110 110),(R (R Z507 u76 76) u106 106)⟩,⟨Z1421,(R (R Z5022 u76 76) u106 106),Z1421,Z1421⟩,⟨Z2245,(R Z5768 u106 106),Z2245,Z2245⟩,⟨Z3214,(R Z7049 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),(R Z4442 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5150 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z5943 u52 52) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z7190,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3701,Z7459,(R u20 Z149 20)⟩,⟨(R Z1072 u86 86),(R Z4742 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,(R Z5424 u106 106),Z1922,Z1922⟩,⟨(R u127 Z2847 127),(R (R Z6815 u52 52) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3911 u86 86),(R (R Z7756 u52 52) u116 116),(R u79 Z340 79)⟩,⟨(R u94 Z1325 94),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2105,(R Z5690 u106 106),Z2105,Z2105⟩,⟨Z3071,Z6974,Z3071,Z3071⟩⟩,⟨⟨(R Z562 u76 76),(R Z4276 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1478 94),(R (R Z5041 u76 76) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2313,Z5790,Z2313,Z2313⟩,⟨(R u127 Z3248 127),Z7097,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,Z4514,Z758,Z758⟩,⟨Z1761,Z5169,Z1761,Z1761⟩,⟨(R u113 Z2574 113),Z6443,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R Z7231 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R Z7276 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4577,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R (R Z5333 u86 86) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R Z6703 u52 52) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,(R (R Z7631 u52 52) u116 116),(R u1 Z206 1)⟩,⟨(R u88 Z1217 88),Z4824,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1942,Z5553,Z1942,Z1942⟩,⟨(R u113 Z2943 113),(R (R Z6860 u52 52) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4066 u76 76),(R (R Z7794 u52 52) u116 116),(R u88 Z396 88)⟩,⟨Z1376,(R Z4983 u76 76),Z1376,Z1376⟩,⟨Z2147,Z5729,Z2147,Z2147⟩,⟨(R Z3123 u116 116),Z7011,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4326,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5085 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2366,Z5825,Z2366,Z2366⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7136,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,Z7322,(R u1 Z45 1)⟩,⟨Z960,(R Z4624 u106 106),Z960,Z960⟩,⟨Z1846,(R Z5371 u86 86),Z1846,Z1846⟩,⟨Z2773,(R Z6744 u110 110),Z2773,Z2773⟩⟩,⟨⟨Z267,Z3832,(R (R (R Z7670 u52 52) u104 104) u116 116),Z267⟩,⟨Z1262,Z4875,Z1262,Z1262⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨Z2995,Z6883,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),(R Z4116 u76 76),Z7817,(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),(R Z5009 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2218,(R Z5754 u106 106),Z2218,Z2218⟩,⟨Z3182,Z7029,Z3182,Z3182⟩⟩,⟨⟨(R u94 Z705 94),Z4372,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5132,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2515 49),Z5854,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z7162,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R (R Z7395 u52 52) u116 116),(R u1 Z104 1)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1897,(R (R Z5390 u86 86) u106 106),Z1897,Z1897⟩,⟨(R Z2803 u86 86),Z6780,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z296 u86 86),Z3874,(R Z7741 u104 104),(R Z296 u86 86)⟩,⟨Z1302,(R Z4912 u76 76),Z1302,Z1302⟩,⟨Z2040,Z5623,Z2040,Z2040⟩,⟨(R u63 Z3025 63),Z6916,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4180,(R Z7839 u110 110),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5027 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2252,(R Z5773 u106 106),Z2252,Z2252⟩,⟨(R Z3224 u110 110),Z7056,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z739 15),Z4464,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1723,Z5155,Z1723,Z1723⟩,⟨(R u113 Z2538 113),(R Z6015 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7196,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3716,(R Z7472 u104 104),(R u20 Z160 20)⟩,⟨Z1083,(R Z4749 u76 76),Z1083,Z1083⟩,⟨Z1926,Z5470,Z1926,Z1926⟩,⟨Z2855,Z6821,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3990,Z7761,(R u79 Z346 79)⟩,⟨Z1329,(R (R Z4951 u76 76) u86 86),Z1329,Z1329⟩,⟨Z2121,(R Z5710 u106 106),Z2121,Z2121⟩,⟨Z3094,(R (R Z6979 u52 52) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z586,(R (R Z4286 u86 86) u106 106),Z586,Z586⟩,⟨(R u94 Z1482 94),(R Z5046 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2338,(R Z5797 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z7105,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4524,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R Z5175 u106 106),Z1770,Z1770⟩,⟨(R Z2593 u116 116),(R (R Z6482 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,Z7236,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7255,(R u1 Z12 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4544,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1791,Z5181,Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R (R Z6591 u52 52) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R (R Z7486 u52 52) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4760,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1931,Z5533,Z1931,Z1931⟩,⟨(R Z2883 u24 24),(R (R Z6826 u52 52) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z4012,(R (R Z7766 u52 52) u116 116),(R Z374 u24 24)⟩,⟨Z1334,(R Z4966 u76 76),Z1334,Z1334⟩,⟨(R Z2134 u106 106),Z5716,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3101,Z6995,Z3101,Z3101⟩⟩,⟨⟨Z591,(R Z4302 u86 86),Z591,Z591⟩,⟨Z1499,(R Z5056 u76 76),Z1499,Z1499⟩,⟨(R (R Z2343 u110 110) u111 111),Z5805,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3261 127),Z7112,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7282,(R u65 Z34 65)⟩,⟨Z889,Z4586,Z889,Z889⟩,⟨Z1822,(R Z5341 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6718,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R (R Z7649 u52 52) u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4854,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1960,Z5560,Z1960,Z1960⟩,⟨(R u113 Z2955 113),(R Z6867 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4080 u76 76),(R Z7801 u104 104),(R u1 Z420 1)⟩,⟨Z1389,(R Z4990 u76 76),Z1389,Z1389⟩,⟨Z2152,(R Z5735 u106 106),Z2152,Z2152⟩,⟨(R u127 Z3151 127),(R Z7016 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z4336,Z676,Z676⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5106,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2372 u48 48),Z5837,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7149 u52 52) u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7356,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4644,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u104 104),(R Z5377 u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,Z6752,Z2779,Z2779⟩⟩,⟨⟨Z272,Z3854,Z7677,Z272⟩,⟨Z1282,(R Z4887 u106 106),Z1282,Z1282⟩,⟨Z2016,(R Z5601 u106 106),Z2016,Z2016⟩,⟨Z3009,(R Z6897 u110 110),Z3009,Z3009⟩⟩,⟨⟨Z475,Z4136,(R (R (R Z7824 u52 52) u104 104) u116 116),Z475⟩,⟨(R u20 Z1408 20),(R (R Z5014 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2236 u111 111),Z5760,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3200 u30 30),(R (R Z7035 u52 52) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z719 u110 110),Z4412,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5142,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2527 113),Z5862,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z7168 u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z7427 u104 104),(R u65 Z126 65)⟩,⟨Z1046,Z4728,Z1046,Z1046⟩,⟨Z1906,(R (R Z5401 u86 86) u106 106),Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R Z6789 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,Z7747,(R u15 Z308 15)⟩,⟨(R Z1314 u30 30),(R Z4919 u76 76),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2051 u48 48),Z5645,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3051 127),(R Z6939 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4260 u86 86),(R Z7845 u110 110),(R u15 Z530 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5033 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2273 112),Z5780,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3237 63),Z7069,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4484,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,Z5160,Z1737,Z1737⟩,⟨(R u49 Z2547 49),Z6151,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,Z7217,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7264,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4560,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,Z5186,Z1799,Z1799⟩,⟨Z2700,(R Z6659 u110 110),Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,Z7576,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),Z4767,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1935,Z5542,Z1935,Z1935⟩,⟨(R u88 Z2900 88),(R Z6844 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z379 u24 24),Z4040,(R (R Z7778 u104 104) u110 110),(R Z379 u24 24)⟩,⟨Z1345,(R (R Z4972 u76 76) u106 106),Z1345,Z1345⟩,⟨Z2140,Z5720,Z2140,Z2140⟩,⟨Z3113,Z6999,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z634 15),(R Z4312 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1532 94),(R Z5077 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2353,Z5816,Z2353,Z2353⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7288 u110 110),(R u1 Z38 1)⟩,⟨(R Z914 u84 84),(R Z4596 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1829,(R Z5354 u86 86),Z1829,Z1829⟩,⟨Z2757,(R (R Z6728 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R (R Z7657 u52 52) u116 116),(R u65 Z239 65)⟩,⟨Z1235,Z4862,Z1235,Z1235⟩,⟨(R Z1973 u104 104),(R Z5570 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2977,Z6873,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),(R Z4090 u76 76),(R Z7808 u110 110),(R u65 Z437 65)⟩,⟨Z1394,(R Z5000 u76 76),Z1394,Z1394⟩,⟨Z2156,Z5741,Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z7020 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4346,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5118,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u112 Z2499 112),(R Z5842 u106 106),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3320,(R (R Z7154 u104 104) u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7371,(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R Z4656 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,(R Z5382 u86 86),Z1871,Z1871⟩,⟨Z2790,(R Z6760 u110 110),Z2790,Z2790⟩⟩,⟨⟨Z282,Z3861,(R Z7684 u110 110),Z282⟩,⟨Z1287,Z4893,Z1287,Z1287⟩,⟨(R (R Z2028 u104 104) u111 111),Z5607,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3015 u106 106),Z6905,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z491,Z4152,(R (R Z7829 u104 104) u110 110),Z491⟩,⟨(R u20 Z1412 20),(R Z5019 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2241 u111 111),Z5765,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3208,Z7043,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),Z4428,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z5879,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7176,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R (R Z7450 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z1065,(R Z4738 u76 76),Z1065,Z1065⟩,⟨Z1918,(R Z5409 u86 86),Z1918,Z1918⟩,⟨(R u127 Z2840 127),Z6810,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R Z7753 u104 104),(R u79 Z331 79)⟩,⟨(R u94 Z1320 94),(R (R Z4941 u76 76) u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2083,Z5663,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6961,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4270 u86 86),(R (R (R Z7850 u52 52) u110 110) u116 116),(R u79 Z555 79)⟩,⟨(R Z1469 u30 30),(R (R Z5037 u76 76) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5787,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3242 63),(R (R Z7079 u52 52) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4504,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1757,(R Z5165 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2551 49),Z6301,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3462,Z7228,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R Z7273 u104 104),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,(R Z5329 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R (R Z6679 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3745,(R (R (R Z7615 u52 52) u104 104) u116 116),(R u1 Z199 1)⟩,⟨(R u88 Z1162 88),(R Z4796 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1939,Z5549,Z1939,Z1939⟩,⟨(R u49 Z2921 49),(R (R Z6853 u52 52) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,(R (R Z4058 u76 76) u86 86),(R (R Z7788 u52 52) u116 116),Z390⟩,⟨Z1370,(R Z4980 u76 76),Z1370,Z1370⟩,⟨Z2144,(R Z5725 u106 106),Z2144,Z2144⟩,⟨Z3120,Z7008,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1539 94),(R (R Z5081 u86 86) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2357,(R Z5821 u106 106),Z2357,Z2357⟩,⟨(R u63 Z3273 63),(R Z7133 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7292,(R u1 Z42 1)⟩,⟨(R u20 Z924 20),Z4616,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1840,(R (R Z5366 u86 86) u106 106),Z1840,Z1840⟩,⟨Z2768,Z6738,Z2768,Z2768⟩⟩,⟨⟨Z261,Z3829,Z7665,Z261⟩,⟨Z1256,Z4868,Z1256,Z1256⟩,⟨Z1977,Z5584,Z1977,Z1977⟩,⟨Z2989,(R Z6880 u110 110),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R Z7814 u110 110),(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5005 u76 76) u106 106),Z1400,Z1400⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4366,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5125,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z5850 u106 106),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3327,(R Z7159 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,Z7387,(R u1 Z91 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z4676,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z1893,(R Z5387 u86 86),Z1893,Z1893⟩,⟨Z2800,Z6767,Z2800,Z2800⟩⟩,⟨⟨Z291,Z3866,(R Z7737 u110 110),Z291⟩,⟨Z1296,(R Z4908 u76 76),Z1296,Z1296⟩,⟨Z2034,Z5615,Z2034,Z2034⟩,⟨(R u63 Z3019 63),Z6912,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4160,Z7836,(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,(R Z5023 u76 76),Z1424,Z1424⟩,⟨Z2246,(R Z5769 u106 106),Z2246,Z2246⟩,⟨(R u94 Z3216 94),(R (R Z7050 u52 52) u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4444 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5151,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z5947,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z7192,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3703,Z7467,(R u20 Z155 20)⟩,⟨(R Z1074 u86 86),(R Z4743 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R Z5457 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6817,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3976 u76 76),Z7758,(R u79 Z341 79)⟩,⟨(R u94 Z1326 94),(R (R Z4947 u76 76) u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2107,(R Z5691 u106 106),Z2107,Z2107⟩,⟨Z3075,(R Z6975 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z577,(R Z4277 u86 86),Z577,Z577⟩,⟨(R u94 Z1479 94),(R Z5042 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2317,Z5794,Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R Z7100 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4516,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1762 u106 106),Z5170,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),Z6462,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z7232,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7277 u104 104),(R u65 Z29 65)⟩,⟨Z864,Z4579,Z864,Z864⟩,⟨Z1817,(R Z5335 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z6707 u52 52) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7644,(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),Z4827,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1943,Z5556,Z1943,Z1943⟩,⟨(R u113 Z2946 113),Z6862,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4068 u76 76),(R (R Z7795 u52 52) u116 116),(R Z401 u104 104)⟩,⟨Z1381,(R (R Z4984 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2148,Z5730,Z2148,Z2148⟩,⟨Z3124,(R Z7012 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4328,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5086 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2367,Z5826,Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R Z7138 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7338,(R u65 Z62 65)⟩,⟨Z961,Z4626,Z961,Z961⟩,⟨Z1848,(R Z5372 u86 86),Z1848,Z1848⟩,⟨Z2774,(R (R Z6745 u52 52) u116 116),Z2774,Z2774⟩⟩,⟨⟨Z268,Z3842,(R Z7671 u104 104),Z268⟩,⟨Z1264,(R Z4876 u106 106),Z1264,Z1264⟩,⟨Z2001,Z5596,Z2001,Z2001⟩,⟨Z2998,Z6884,Z2998,Z2998⟩⟩,⟨⟨Z455,(R Z4120 u76 76),(R (R Z7819 u104 104) u110 110),Z455⟩,⟨Z1404,(R Z5010 u76 76),Z1404,Z1404⟩,⟨Z2219,Z5755,Z2219,Z2219⟩,⟨Z3188,(R (R (R Z7031 u52 52) u110 110) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z708,Z4384,Z708,Z708⟩,⟨(R Z1629 u30 30),Z5138,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2518 49),Z5855,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7163 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R (R Z7396 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z1025,Z4700,Z1025,Z1025⟩,⟨Z1899,(R Z5394 u86 86),Z1899,Z1899⟩,⟨(R Z2804 u86 86),Z6781,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z297 u86 86),Z3875,Z7742,(R Z297 u86 86)⟩,⟨Z1303,(R Z4913 u76 76),Z1303,Z1303⟩,⟨Z2042,Z5624,Z2042,Z2042⟩,⟨(R u63 Z3037 63),(R (R Z6929 u52 52) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4184,(R (R Z7840 u52 52) u116 116),Z512⟩,⟨(R Z1442 u84 84),(R Z5028 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2256,Z5774,Z2256,Z2256⟩,⟨(R u63 Z3232 63),Z7058,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4468,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1733,Z5156,Z1733,Z1733⟩,⟨(R u113 Z2539 113),(R (R Z6019 u52 52) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3439,Z7197,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3718,(R (R Z7476 u52 52) u116 116),(R u20 Z161 20)⟩,⟨Z1086,(R Z4752 u86 86),Z1086,Z1086⟩,⟨Z1927,(R Z5474 u106 106),Z1927,Z1927⟩,⟨Z2859,(R Z6822 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z349,Z3996,Z7762,Z349⟩,⟨Z1330,(R Z4955 u76 76),Z1330,Z1330⟩,⟨Z2122,Z5711,Z2122,Z2122⟩,⟨(R Z3095 u52 52),Z6980,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z587,(R (R Z4288 u86 86) u106 106),Z587,Z587⟩,⟨(R u94 Z1483 94),(R Z5048 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2339,(R Z5799 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4528 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1786,(R Z5176 u106 106),Z1786,Z1786⟩,⟨Z2594,Z6539,Z2594,Z2594⟩,⟨Z3496,Z7237,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32151 ok32151)
