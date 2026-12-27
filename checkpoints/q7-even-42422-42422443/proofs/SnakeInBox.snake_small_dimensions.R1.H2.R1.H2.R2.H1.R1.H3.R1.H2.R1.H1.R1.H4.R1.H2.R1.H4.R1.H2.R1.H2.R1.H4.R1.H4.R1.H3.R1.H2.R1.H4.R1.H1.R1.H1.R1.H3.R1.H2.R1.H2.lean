import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 57349) (lf 57349)) (node (lf 121508719730837) (lf 1135017070347386952) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 7896125296833490157620) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 7231862342004387381256) (lf 1925349) (lf 1925349))) (node (node (lf 1677860873) (lf 3260741) (lf 1677860873) (lf 1677860873)) (node (lf 1026919682161262724) (lf 9297861658262689251352) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044945627757707400) (lf 9298167939321234718810) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 7453367388276404027404) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731956871) (lf 3228021) (lf 9731956871) (lf 9731956871)) (node (lf 100617462112403) (lf 102265050841116) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810643) (lf 860290893927120932) (lf 1810643) (lf 1810643)) (node (lf 68727597867061) (lf 7453367401470543560740) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910023) (lf 12886237248) (lf 1677910023) (lf 1677910023)) (node (lf 450585) (lf 105565599039546) (lf 450585) (lf 450585)) (node (lf 9224371956933029609626) (lf 13153894463) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 3457297) (lf 1597575) (lf 1597575)) (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 9150666024534118629430) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 6936741458422261956616) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609030) (lf 3440975) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7046750245) (lf 6715398552731947221016) (lf 7046750245) (lf 7046750245)) (node (lf 8634004080183119200394) (lf 9127583752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 7453223277486374420500) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956873) (lf 3506559) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 9297996768450533867548) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832672917) (lf 122606553235492) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 120957285662756) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 113263120072776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726917660) (lf 122608834936902) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224522429) (lf 1044942872938086468) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 4362346525) (lf 85771570872336) (lf 4362346525) (lf 4362346525)) (node (lf 56630687883271) (lf 9150512907644345892928) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 8117459179931387346952) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3178845) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 9297978751853001097240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 14966423564) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 7453376399873705295892) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 1008895936929988632) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9150666010240467468316) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040023) (lf 11409285162) (lf 2040023) (lf 2040023)) (node (lf 16712130803) (lf 7453331373773036159014) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 136353267253326) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 16376389748) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 14764834908) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 4764803079) (lf 4764803079)) (node (lf 15100813457) (lf 9150404794865009737744) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 9150593976835685220424) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 8855355973274968883224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 1004410478975811604) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 747687705345048612) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876947) (lf 1080953531236483100) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 112162266251316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 882810542942093372) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 108863060230186) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 1080971125167358006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 9150404811357684154414) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 6051162634893771505672) (lf 1827023) (lf 1827023)) (lf 8658067521)))) (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 8117414157133615939732) (lf 1135019264605519907) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 8265123228703135580212) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 7748371176069194350600) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918146) (lf 14966161471) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 108861046964236) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3252619) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 113260167282716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832787653) (lf 891817740586237988) (lf 14832787653) (lf 14832787653)) (node (lf 13724918087124272316468) (lf 882795694166409252) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838921751) (lf 13422362691) (lf 5838921751) (lf 5838921751)) (node (lf 4362510361) (lf 131953878499386) (lf 4362510361) (lf 4362510361)) (node (lf 68725987057755) (lf 1004418178778546244) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 1044938474891575356) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 1269903) (lf 1135030262339436640) (lf 1269903) (lf 1269903)) (node (lf 11953832472922519257092) (lf 9298140900131284402234) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 9002776794681489833992) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3162451) (lf 5033271307) (lf 5033271307)) (node (lf 303113) (lf 7379508360984463310872) (lf 303113) (lf 303113)) (node (lf 51132458688581) (lf 122604674187272) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314358860) (lf 738671709997269012) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10805715081) (lf 10939924496) (lf 10805715081) (lf 10805715081)) (node (lf 4094074901) (lf 8043681221830785957916) (lf 4094074901) (lf 4094074901)) (node (lf 1761367) (lf 1004410480183771174) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8117513238520078680100) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893321) (lf 16107044931) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393267) (lf 131954818023496) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977997) (lf 1004418179181199434) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345000124) (lf 127556637229126) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 6509830169) (lf 102264245534736) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 9298167925027583557696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 115457848393736) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 3342685) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049810471) (lf 7527136356769936703512) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960038027460) (lf 105012756578316) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 115458653700116) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 105564793733166) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255833) (lf 1004423674591936554) (lf 15101255833) (lf 15101255833)) (node (lf 16577880279) (lf 846767996659007526) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 878304193998700596) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 138552827412566) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832738461) (lf 122609640243282) (lf 14832738461) (lf 14832738461)) (node (lf 2056415) (lf 16375513196) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 9150485859658302554128) (lf 319523) (lf 319523)) (node (lf 1477237857281687560) (lf 8043744298613848326220) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 108807751488355205487820872) (lf 6125057699778824273932) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 918813498284261508) (lf 3244397) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174817425) (lf 9298086838244058185752) (lf 16174817425) (lf 16174817425)) (node (lf 1728595) (lf 14966489108) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7305676355290286866468) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 1135014318951071772) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 123157382692916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357895706) (lf 12617244732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 134151828045866) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 900827140340645946) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971869) (lf 7084369478396991160372) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450695200) (lf 8559919828922833928200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969249)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 7527136373262611120182) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 9002749773083725561864) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3457353) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298439) (lf 113259898847256) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 860277697908342792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 11006631972) (lf 16443400341) (lf 16443400341)) (node (lf 16712114419) (lf 7748524313849688014884) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429659287) (lf 13690830915) (lf 14429659287) (lf 14429659287)) (node (lf 8120606745) (lf 112163071557696) (lf 8120606745) (lf 8120606745)) (node (lf 68725718605853) (lf 122608700719172) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 909834884116725828) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3424537) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 5756068777307456864272) (lf 1564823) (lf 1564823)) (node (lf 13758963909) (lf 8265042170506912530496) (lf 13758963909) (lf 13758963909)) (node (lf 6778560549) (lf 846751503984590856) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3293523) (lf 11476770955) (lf 11476770955)) (node (lf 1333122666856742920) (lf 9150395792063801491480) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 51132458688525) (lf 1004384090159480844) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 7305676346494193844244) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 10200834072) (lf 3422724115) (lf 3422724115)) (node (lf 7852171285) (lf 8043699236229295472668) (lf 7852171285) (lf 7852171285)) (node (lf 14430134471) (lf 11140849702) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 9003001990056021557284) (lf 2023543) (lf 2023543))) (node (node (lf 10805780617) (lf 16643981379) (lf 10805780617) (lf 10805780617)) (node (lf 102816351084699) (lf 117661435084876) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 14966997074) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 127556905664586) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221601413) (lf 3260715) (lf 13221601413) (lf 13221601413)) (node (lf 10805813401) (lf 113259361976336) (lf 10805813401) (lf 10805813401)) (node (lf 113812943986823) (lf 8855355999663247949896) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474236461066) (lf 3440993) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11745452199) (lf 9298023787849274884120) (lf 11745452199) (lf 11745452199)) (node (lf 120960037978252) (lf 1004392886789505044) (lf 120960037978252) (lf 120960037978252)) (node (lf 1657386792662171752) (lf 134150351650836) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574676) (lf 123156980039726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2040009) (lf 1004406082942500914) (lf 2040009) (lf 2040009)) (node (lf 9150697582724241866934) (lf 127554489745446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 1008913530995081268) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 122610311331932) (lf 1826911) (lf 1826911)) (lf 2023615))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 9298140910026889052236) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 8560027917512914272268) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 131954281660560) (lf 9298140881439586730008) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668972421186) (lf 1044940126843371540) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880243) (lf 6936777502612443775012) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 12080144436) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 1004423675799896124) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 108863597101106) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 1008911880586788928) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 8855256909476329340980) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564941984) (lf 7453151213295266594824) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050865)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 188431) (lf 1008926174237950042) (lf 188431) (lf 188431)) (node (lf 680003) (lf 8265042165009354391606) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 8117315064743311228936) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 3293515) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 131951596797976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 1004406080123928584) (lf 120410282221707) (lf 120410282221707)) (node (lf 1126030764498567338) (lf 134149814779916) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7852171315) (lf 8043591149838238384156) (lf 7852171315) (lf 7852171315)) (node (lf 2007237) (lf 990896932388569124) (lf 2007237) (lf 2007237)) (node (lf 16443662517) (lf 111061680865316) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (node (lf 991257) (lf 131954281152576) (lf 991257) (lf 991257)) (node (lf 68725718491165) (lf 13288333382) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672121417788) (lf 13154222148) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 7084234350616960499728) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8412634141899923931268) (lf 8265060184905422045248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 7527091320773662916632) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 1004410478438940684) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 9002812830075578630164) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9298122869240100470812) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 122606687453222) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 7231889380094826070054) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 878300895061114926) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 136353133035596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 15571083368) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 127557442535506) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805780625) (lf 138548129792016) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 8265123239698251857992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 9003001974662858768392) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040452263) (lf 9150485864056349065240) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879339913230) (lf 1004396185324437524) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 7305658340891777351716) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 15101141145) (lf 11946156082) (lf 15101141145) (lf 15101141145)) (node (lf 136905775554793) (lf 1044926380263669798) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 136355548954736) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 1099005865245966440) (lf 778319) (lf 778319)) (lf 2105473))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 7379400274593406222360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012101) (lf 9298140911126400680014) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 8560036924712169029644) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301739535) (lf 3482023) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 9298275989428408090648) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 1099000914557960212) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 8560136017098110894116) (lf 2007157) (lf 2007157))) (node (node (lf 12147990677) (lf 12214362166) (lf 12147990677) (lf 12147990677)) (node (lf 8120623157) (lf 123157516910646) (lf 8120623157) (lf 8120623157)) (node (lf 138003407790235) (lf 1098983325056270396) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 134152364916786) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 918844288233209928) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 9150449850652492824628) (lf 516155) (lf 516155)) (node (lf 942183) (lf 666607518889443336) (lf 942183) (lf 942183)) (lf 17249018049))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 121508719730829) (lf 927853686511222860) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 8043699249423435006004) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 7305649318299359805448) (lf 1990885) (lf 1990885))) (node (node (lf 40133852274697) (lf 3293509) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682161262724) (lf 95667712540696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 107761535320076) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745239183) (lf 3277173) (lf 11745239183) (lf 11745239183)) (node (lf 133602945179827) (lf 105563585773596) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728709) (lf 1004406082002976804) (lf 1728709) (lf 1728709)) (node (lf 13724936103172250681444) (lf 107763145932836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (node (lf 991287) (lf 109963645616186) (lf 991287) (lf 991287)) (node (lf 9224371956382669815962) (lf 13154115652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 127555966140476) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1204363) (lf 3490065) (lf 1204363) (lf 1204363)) (node (lf 1564833) (lf 1080987066810892384) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 9298276005921082507318) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7231889363602151653384) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609028) (lf 3457359) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 319497) (lf 9150368770466037219352) (lf 319497) (lf 319497)) (node (lf 8634058123378647646346) (lf 14966390792) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 90169885884436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482261) (lf 1098983323445657636) (lf 16443482261) (lf 16443482261)) (node (lf 136905641205941) (lf 127554355527716) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330320810210796666888) (lf 15033983072) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 117661166649416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788972978204) (lf 1099000917913403462) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139104664395965) (lf 1098986069003436100) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 6509830173) (lf 95667175669776) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 9298086860234290741312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 111059801817096) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3244381) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 7084387477402337886232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 945860934504169484) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 108861583835156) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 1116999920173121560) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 9298275991627431346204) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761433) (lf 14966669354) (lf 1761433) (lf 1761433)) (node (lf 16712130791) (lf 103365233573926) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 1116999921649516590) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 138552290541646) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890863261) (lf 1004423677276291154) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105535) (lf 134155183489116) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 4765048839) (lf 4765048839)) (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 9298167929425630068808) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098345) (lf 7231790286609372577804) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479093893) (lf 3342691) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444497) (lf 9150503878454858579992) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998050958) (lf 1004411578487455764) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 9002758795676143108132) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626131) (lf 1080971123422527516) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 113261777895476) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1004410481660166204) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114409) (lf 120957688315946) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115557138589) (lf 9297978763947629002798) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843297) (lf 6124949611188743929864) (lf 1843297) (lf 1843297)) (lf 8658034801)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 8117414157133615939724) (lf 981897981551394894) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559201) (lf 9298140896832749518900) (lf 12953559201) (lf 12953559201)) (node (lf 1990887) (lf 8117306057544056471560) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3260743) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 105563317338136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1004379691844468744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 111060070252556) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 3424633) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 117658213859356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482323) (lf 1004411579561197604) (lf 16443482323) (lf 16443482323)) (node (lf 13724936101522781798452) (lf 9002893903664964468772) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 13423370312) (lf 10268893331) (lf 10268893331)) (node (lf 8120705077) (lf 136351925076026) (lf 8120705077) (lf 8120705077)) (node (lf 53332555816989) (lf 1004423676336767044) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 108864805060676) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 1564827) (lf 1135030264486920288) (lf 1564827) (lf 1564827)) (node (lf 97926681079912863791333380) (lf 9298167921729048674362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 97865662087176) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3195219) (lf 5033517067) (lf 5033517067)) (node (lf 860197) (lf 7527082313574408159256) (lf 860197) (lf 860197)) (node (lf 59928551710789) (lf 1098983321566609416) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 6936723450620822208532) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 13087408144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852236853) (lf 8265042150715703230492) (lf 7852236853) (lf 7852236853)) (node (lf 12618104422856248672278) (lf 1004411579695415334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 8560235096289913225252) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954912905) (lf 16107724912) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 136352864600136) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 122609103372362) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606779068) (lf 13288439878) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (node (lf 4362346513) (lf 105562780467216) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 9298276011418640646208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 120955406614536) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 7600923333064909127704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713499443340) (lf 122604942622732) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 120956211920916) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843401) (lf 1044940128319766570) (lf 1843401) (lf 1843401)) (node (lf 16577880247) (lf 7453367402570055188518) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 918841538447507508) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 123159932829786) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 1098993770618060882) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 1044956067077619804) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 352291) (lf 8855355968876922372112) (lf 352291) (lf 352291)) (node (lf 1477237857281671176) (lf 9298122895628379537484) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803303) (lf 7231862344203410636812) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095555379338) (lf 3260781) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12886327440) (lf 9298122867041077215256) (lf 12886327440) (lf 12886327440)) (node (lf 63228026216531) (lf 945860935041040404) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 7453250307880231714852) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339658901) (lf 11678277678) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 131953475846196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439179) (lf 14966816828) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 103366038880306) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 927848738104918074) (lf 103914386186381) (lf 103914386186381)) (node (lf 864795044787683484) (lf 7379517383576880857140) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450695200) (lf 630578721870413832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969217)))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1138821) (lf 1138821)) (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 6936723444023752441864) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499205) (lf 3162443) (lf 110510650499205) (lf 110510650499205)) (node (lf 819750800901554310) (lf 117657945423896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 1004392885984198664) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 120955675049996) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 4094074931) (lf 136349911810076) (lf 4094074931) (lf 4094074931)) (node (lf 1810629) (lf 14966620196) (lf 1810629) (lf 1810629)) (node (lf 136905641320629) (lf 8117459195324550135844) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 13691805772) (lf 12282159251) (lf 12282159251)) (node (lf 532505) (lf 113262583201856) (lf 532505) (lf 532505)) (node (lf 68725987057741) (lf 1098986074036666436) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 115461874925636) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 83572547584016) (lf 1826967) (lf 1826967)) (node (lf 15369576645) (lf 9150485886046581620800) (lf 15369576645) (lf 15369576645)) (node (lf 16443580645) (lf 7305793433487435923464) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3342675) (lf 13624254603) (lf 13624254603)) (node (lf 58827831894059) (lf 9297969744653746339864) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 1004392886252634124) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 6936777493816350752788) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 10939990040) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 8265060165114212745244) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650887) (lf 14966636582) (lf 16577650887) (lf 16577650887)) (node (lf 8121147507) (lf 1044925280752042020) (lf 8121147507) (lf 8121147507))) (node (node (lf 720660063086346376) (lf 16644595832) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109995) (lf 119860458373196) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 14764728412) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 13556875338) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 123154966773776) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 9150503904843137646664) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 8117513223126915891208) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474035109892) (lf 3473761) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745452175) (lf 7527172385566955733016) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 747678908379611156) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 1044916484659019796) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10182728842672787832836) (lf 864780749122306076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098977826827436180) (lf 131953073193006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1646745) (lf 882810542271004722) (lf 1646745) (lf 1646745)) (node (lf 2039929) (lf 11140956198) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1080971125033140276) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 131956428636256) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 1098999268176199772) (lf 794719) (lf 794719)) (lf 1958111))) (node (node (node (lf 13355901063) (lf 3473729) (lf 13355901063) (lf 13355901063)) (node (lf 1400995) (lf 6641530511643681980440) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 9298167931624653324364) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 738667311950757900) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973579) (lf 3375473) (lf 1140973579) (lf 1140973579)) (node (lf 131954281660560) (lf 9150593950447406153752) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470404365078690807826) (lf 105013293449236) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315731) (lf 97867541135396) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147957909) (lf 13087703092) (lf 12147957909) (lf 12147957909)) (node (lf 4362526773) (lf 105565330604086) (lf 4362526773) (lf 4362526773)) (node (lf 138003407855819) (lf 1044940129527726140) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 120958225186866) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 1080969474624847936) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429913244) (lf 9150404814656219037748) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876645) (lf 81372987424776) (lf 876645) (lf 876645)) (lf 17249050849)))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 1138823) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 9150485880549023481910) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 136349643374616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 1004410478170505224) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930667) (lf 990868891083964428) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 8264952078723155656732) (lf 33538661834789) (lf 33538661834789)) (node (lf 1613973) (lf 1004423674189283364) (lf 1613973) (lf 1613973)) (node (lf 139104933028069) (lf 8117477209723059650596) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861196) (lf 14966898758) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067245757) (lf 134153572876356) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 7526956208386795044880) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 882780301003620360) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624369291) (lf 3391835) (lf 13624369291) (lf 13624369291)) (node (lf 837765199679471754) (lf 8264961083723387158552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468941) (lf 1004411577950584844) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 103364025614356) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 8265123215508996046876) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 1099000915765919782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 93469628776486) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107389979) (lf 878301994572759086) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 138552156323916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 884831) (lf 15101305037) (lf 15101305037)) (node (lf 2105595) (lf 14093746258) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3522863) (lf 1105927) (lf 1105927)) (node (lf 12953329817) (lf 6715425569931664982032) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 9150566955237920948296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1044909887589253128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093899) (lf 3162467) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452239) (lf 9298059816646293913624) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717255) (lf 1004400583371014164) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 91270471270436) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331460) (lf 981891931620196380) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3691405351) (lf 102266661453876) (lf 3691405351) (lf 3691405351)) (node (lf 16711950489) (lf 1004418177570586674) (lf 16711950489) (lf 16711950489)) (node (lf 16712130805) (lf 103365502009386) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 981891933365026870) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 138554572243056) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 134153237332076) (lf 1843423) (lf 1843423)) (lf 8658067577))) (node (node (node (lf 1140924423) (lf 3178821) (lf 1140924423) (lf 1140924423)) (node (lf 98967120789636) (lf 7526974227183351070744) (lf 98967120789636) (lf 98967120789636)) (node (lf 13490495625) (lf 9298167932724164952142) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465828) (lf 93467883945996) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154239495) (lf 3506545) (lf 3154239495) (lf 3154239495)) (node (lf 92487031301390908245950482) (lf 95667980976156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 860280998322323492) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867123) (lf 846766897147379748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6641530511650192507012) (lf 13087719478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532535) (lf 131953610063926) (lf 532535) (lf 532535)) (node (lf 9224371956933029675210) (lf 1099000917242314812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 107764756545596) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 981894683016511560) (lf 121508719763613) (lf 121508719763613)) (node (lf 516151) (lf 7527172400960118521908) (lf 516151) (lf 516151)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187)) (lf 17248952545))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 6936696433977169445004) (lf 1008918479804039244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 7453223270889304653832) (lf 1876163) (lf 1876163))) (node (node (lf 4899086345) (lf 3342661) (lf 4899086345) (lf 4899086345)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 9298240000213807661152) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 8117450174931155845132) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3309941) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 109961632350236) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007251) (lf 882810541331480612) (lf 2007251) (lf 2007251)) (node (lf 112434676557187077582389300) (lf 7748515306650433257508) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838675991) (lf 13422362659) (lf 5838675991) (lf 5838675991)) (node (lf 8120623129) (lf 112162668904506) (lf 8120623129) (lf 8120623129)) (node (lf 1810525) (lf 14966882372) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 12617351228) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3522833) (lf 1335435) (lf 1335435)) (node (lf 1826977) (lf 1080987068958376032) (lf 1826977) (lf 1826977)) (node (lf 42336097181701) (lf 9150449853951027707962) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 93467615510536) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3490127) (lf 1138699) (lf 1138699)) (node (lf 860199) (lf 6715425574329711493144) (lf 860199) (lf 860199)) (node (lf 8634058124478159274122) (lf 1004418174752014344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 8117306064141126238228) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731940489) (lf 1597475) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 9150449837458353291292) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 1099000915631702052) (lf 16443285653) (lf 16443285653)) (node (lf 16712114357) (lf 11006738468) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 16107044899) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648939) (lf 119860189937736) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441746460) (lf 13556768842) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609606975708) (lf 111063962566726) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 2214797329) (lf 98965710602256) (lf 2214797329) (lf 2214797329)) (node (lf 98530627489893313900199942) (lf 9298140903429819285568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 8117477194329896861704) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 3277149) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 9297996766251510611992) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1004418175020449804) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 8117459186528457113620) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 10469269532) (lf 14161240211) (lf 14161240211)) (node (lf 134702322573461) (lf 98967723868206) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255881) (lf 1004418177033715754) (lf 15101255881) (lf 15101255881)) (node (lf 16712130775) (lf 8117414160427787976742) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1135014320159031342) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 1044950575089516626) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 15570141288) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 8265006124671490523280) (lf 9150449830861283524624) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259986953) (lf 9298276015816687157320) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 81373255860236) (lf 7584161865) (lf 7584161865))) (node (node (lf 702640716170477700) (lf 3211625) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174817455) (lf 9298077831044803428376) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998018190) (lf 1004413777510744084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896979) (lf 6936741473815424745508) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 1116999920441557020) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 117659824472116) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 1004411581171810364) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018089) (lf 127554758180906) (lf 17249018089) (lf 17249018089))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472885) (lf 9298023799943902789678) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585337444088922204) (lf 7231754255613330292744) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 8658034785)))) (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 8117414155484147122316) (lf 1008919579315667022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 9298167918430513791028) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 109961363914776) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 666607518017028104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 8117477196528920117260) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 119857237147676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 1004413778584485924) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250566708) (lf 7453376408669798318116) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893319) (lf 13690830883) (lf 10268893319) (lf 10268893319)) (node (lf 434201) (lf 138550948364346) (lf 434201) (lf 434201)) (node (lf 68725718605901) (lf 1044942878508122180) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 111063828348996) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1826971) (lf 1117024662070427760) (lf 1826971) (lf 1826971)) (node (lf 11953940559313576148996) (lf 9298276008120105762874) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 103363220307976) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3227987) (lf 9597722763) (lf 9597722763)) (node (lf 7046733833) (lf 8264952076524132401176) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 1099000913752653832) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 91269397528596) (lf 7584211051) (lf 7584211051))) (node (node (lf 1204243) (lf 878301992559493136) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 9150485866255372320796) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248573974) (lf 1004413778718703654) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 8560280132286187012132) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780629) (lf 16643981347) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393259) (lf 138551887888456) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 1099000918181838922) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054572732) (lf 134153707094086) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 6509830161) (lf 109960827043856) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 8043699260418551283784) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567594852366) (lf 8265006119719660945432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960038027404) (lf 1098983321835044876) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856946281) (lf 127553281785876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944596496403) (lf 878297595318222876) (lf 15944596496403) (lf 15944596496403)) (node (lf 846776247694688404) (lf 112161863598126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2040033) (lf 122606955888682) (lf 2040033) (lf 2040033)) (node (lf 16577781943) (lf 107763280150566) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 927848737702264884) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 131956025983066) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 1099000918718709842) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 1099005860212736104) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 9150503874056812068880) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 8265123241897275113548) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 7453223273088327909388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918820095354028164) (lf 3309933) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16107700398) (lf 8265123213309972791320) (lf 16107700398) (lf 16107700398)) (node (lf 50033618214931) (lf 1004418175557320724) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 93469494558756) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537345173) (lf 12080021539) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220161174) (lf 136351522422836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139083) (lf 1004418178241675324) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 9002857882564526833714) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730676) (lf 7527091336166825705524) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1585337444088922144) (lf 6051198663690790535176) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8657838145)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 7231871349203642138632) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3244363) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981531652258) (lf 119856968712216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509478091) (lf 1004396184519131144) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 127552744914956) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187621) (lf 138548935098396) (lf 3557187621) (lf 3557187621)) (node (lf 2007261) (lf 945860936114782244) (lf 2007261) (lf 2007261)) (node (lf 16980549875) (lf 891802893421166628) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 13825761358) (lf 14429642899) (lf 14429642899)) (node (lf 991297) (lf 117660629778496) (lf 991297) (lf 991297)) (node (lf 53332555702301) (lf 1099000917779185732) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419804) (lf 120959433146436) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 1564815) (lf 6641512492847125954576) (lf 1564815) (lf 1564815)) (node (lf 15369609413) (lf 7600977398250670227520) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 7453367386077380771848) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 7084369463003828371480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468997) (lf 1004400582834143244) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 97866467393556) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 10201096216) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299813) (lf 9298077833243826683932) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430036119) (lf 1004418176765280294) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 1098968476817391652) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 123158993305676) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766861) (lf 14967079004) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007727) (lf 990902975944425546) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (node (lf 12953329821) (lf 131951059927056) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 9298077857433082495048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 8560280116893024223240) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474236461060) (lf 3490145) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040452267) (lf 8043681219631762702360) (lf 16040452267) (lf 16040452267)) (node (lf 12322848423038629232654) (lf 1004393986301149204) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723048) (lf 6936723459416915230756) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182836931263069331474) (lf 900827138327379996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9002857884217955877012) (lf 136351119769646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2039961) (lf 1004410480989077554) (lf 2039961) (lf 2039961)) (node (lf 8121131113) (lf 134151559610406) (lf 8121131113) (lf 8121131113))) (node (node (lf 18143888187405) (lf 900827140072210486) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 136354475212896) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 1099000919389798492) (lf 778331) (lf 778331)) (lf 1958079))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 9150666036628746534988) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 6936723446222775697420) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140973575) (lf 3441009) (lf 1140973575) (lf 1140973575)) (node (lf 16107700368) (lf 9298167903037351002136) (lf 16107700368) (lf 16107700368)) (node (lf 12470512451469747699730) (lf 122605479493652) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 9002812838871671652388) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626117) (lf 12214255651) (lf 99516339626117) (lf 99516339626117)) (node (lf 450613) (lf 109963377180726) (lf 450613) (lf 450613)) (node (lf 120410684874907) (lf 105015977803836) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 127555295051826) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 1116999922857476160) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898681500) (lf 9297978767246163886132) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 942181) (lf 8117233999950018412552) (lf 942181) (lf 942181)) (lf 17249050817)))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 1204359) (lf 1204359)) (node (lf 1319067) (lf 1080983768276009050) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 9150503894947532996662) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 747672312182259720) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3359055) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 319525) (lf 138548666662936) (lf 319525) (lf 319525)) (node (lf 8634058124478226456770) (lf 1004411577682149384) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930661) (lf 1044912086612508684) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971768328) (lf 3408255) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 7379517370382741323804) (lf 33538661834773) (lf 33538661834773)) (node (lf 2007189) (lf 1044940127917113380) (lf 2007189) (lf 2007189)) (node (lf 16980582645) (lf 909817291930681380) (lf 16980582645) (lf 16980582645))) (node (node (lf 7896026202252887867526) (lf 14631067738) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 138551351017536) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406604316) (lf 1004418178912763974) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139105067049149) (lf 8560280149878373056580) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 2214830105) (lf 8264825971336519286800) (lf 2214830105) (lf 2214830105)) (node (lf 47834058006599) (lf 9150503900445091135552) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099005867796758692) (lf 9002893888271801679880) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13624500363) (lf 3473755) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422562) (lf 8855256894083166552088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285601153036) (lf 12818939916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194319) (lf 9002857866071852417044) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 9298140883638609985564) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843415) (lf 882810541734133802) (lf 1843415) (lf 1843415)) (node (lf 7986798647) (lf 6936777503711955402790) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 878304193596047406) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 123159127523406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 1826924) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 134154512400466) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 1543577607) (lf 1543577607)) (node (lf 15100813465) (lf 7379508356586416799760) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 9298140907827865796680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 9003056017858387312648) (lf 7584161895) (lf 7584161895))) (node (node (lf 86321394720901) (lf 3228003) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 8043699234030272217112) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 860290892853379092) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 7748380198661611896868) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321931657363) (lf 1008895937198424092) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 105565196386356) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711753881) (lf 122607492759602) (lf 16711753881) (lf 16711753881)) (node (lf 16712130793) (lf 8560136020396645777450) (lf 16712130793) (lf 16712130793))) (node (node (lf 51131384569869) (lf 1008906383028650038) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 138555109113976) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827035) (lf 134155384815724) (lf 1827035) (lf 1827035)) (lf 8658067569))) (node (node (node (lf 40133852209159) (lf 3195205) (lf 40133852209159) (lf 40133852209159)) (node (lf 125356406513826) (lf 8043483061248158040088) (lf 125356406513826) (lf 125356406513826)) (node (lf 128106595131529) (lf 9298276019115222040654) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 97865930522636) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301985295) (lf 3539313) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 98966515908636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 1004396186398179364) (lf 14698569875) (lf 14698569875)) (node (lf 66528306159669) (lf 9002857874867945439268) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237015) (lf 12483584058) (lf 1237015) (lf 1237015)) (node (lf 4362526745) (lf 136351656640566) (lf 4362526745) (lf 4362526745)) (node (lf 8191345281055680184474) (lf 1004411581708681284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 108864268189756) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 1008916280780783688) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 8855337974269622157364) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 6272631650169745866760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248952513))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 8117288054694580748428) (lf 1117004870861127756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 9298077846437966217268) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 90169080578056) (lf 1876131) (lf 1876131))) (node (node (lf 4899151881) (lf 3162439) (lf 4899151881) (lf 4899151881)) (node (lf 3691372583) (lf 100065759117336) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 9298276029010826690656) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449976939) (lf 882782500026875916) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 3342709) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 112160655638556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728661) (lf 1004410480049553444) (lf 1728661) (lf 1728661)) (node (lf 13724936103172250681396) (lf 8560172045895129923620) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838659603) (lf 13423108168) (lf 5838659603) (lf 5838659603)) (node (lf 532533) (lf 123157785346106) (lf 532533) (lf 532533)) (node (lf 53332555817037) (lf 945863686705791044) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019293) (lf 134153036005436) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597579) (lf 3178773) (lf 1597579) (lf 1597579)) (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 11953940561512800755778) (lf 8265042167208377647162) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 8560054936911655288840) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3539279) (lf 2885787659) (lf 2885787659)) (node (lf 7046750217) (lf 7084360455804573614104) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 1004423672310235144) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 8560027921910960783380) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10805715085) (lf 878287698908119056) (lf 10805715085) (lf 10805715085)) (node (lf 4094074917) (lf 7527172387765978988572) (lf 4094074917) (lf 4094074917)) (node (lf 1098999269451923604) (lf 1004400584578973734) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549861) (lf 134151425392676) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 16107462768) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 123158724870216) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 14966931530) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975676) (lf 115462009143366) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 4362346521) (lf 100065222246416) (lf 4362346521) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 9002920909869565952008) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3293533) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 7379562404179991855128) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1004423672578670604) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 111060607123476) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 10940022812) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 102266258800686) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 990896932791222314) (lf 16711950551) (lf 16711950551)) (node (lf 16712130743) (lf 8560136018197622521894) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 878301994975412276) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353229) (lf 115461539594322) (lf 16980353229) (lf 16980353229)) (node (lf 2056431) (lf 134155988795496) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 9150512914241415659596) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 666609717912698892) (lf 8121032777) (lf 8121032777))) (node (node (lf 7526974222789667537028) (lf 3178861) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174669969) (lf 9150512885654113337368) (lf 16174669969) (lf 16174669969)) (node (lf 8781650092016033906830) (lf 9932890132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 7231889378995314442276) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147925139) (lf 1134996726765027356) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 119858847760436) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 12616982588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 11409391658) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186389) (lf 864793393975787578) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 9150503890549486485550) (lf 139101174472861) (lf 139101174472861)) (node (lf 1585320401457348640) (lf 76974940848136) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 8658034753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414157133615890572) (lf 1117005970372755534) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 7379562420672666271798) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 738665112927502344) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3424585) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875364007) (lf 112160387203096) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 1004384089891045384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 909804097791148044) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 123155772080156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 12819136548) (lf 14161584277) (lf 14161584277)) (node (lf 139104933028083) (lf 108862657576996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 13691543628) (lf 12282175639) (lf 12282175639)) (node (lf 991285) (lf 109964048269376) (lf 991285) (lf 991285)) (node (lf 51133398229021) (lf 107764958199876) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 8117477227315245695044) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3326229) (lf 1089541) (lf 1089541)) (node (lf 1237135) (lf 1135043458626453624) (lf 1237135) (lf 1237135)) (node (lf 11953940561512599404548) (lf 7527172407557188288576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 8560136001704948105224) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 860169) (lf 8855247886883911794712) (lf 860169) (lf 860169)) (node (lf 59929625469003) (lf 860268902083624972) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 8560036929110215540756) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 1543675923) (lf 1543675923)) (node (lf 7852171301) (lf 9298059818845317169180) (lf 7852171301) (lf 7852171301)) (node (lf 103367511432038389123694614) (lf 12819152934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618513076) (lf 990882085223497764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268876937) (lf 16644333688) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 113263388508236) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853197) (lf 14093639762) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609204125884) (lf 120959835799626) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 6510092321) (lf 112159850332176) (lf 6510092321) (lf 6510092321)) (node (lf 127007486189767) (lf 8265060189303468556360) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 9127690248) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328850567594819598) (lf 9150449835259330035736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990904631520952460) (lf 1099000914021089292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242088) (lf 9932996628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944596496389) (lf 878300893853155356) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675319574692) (lf 113261375242286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843353) (lf 1099000916034355242) (lf 1843353) (lf 1843353)) (node (lf 16577650871) (lf 9002893904764476096550) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 981891933230809140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 120959097733212) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2023647))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 9298275985030361579536) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 9150566957436944203852) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 90169349013516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918820095555379332) (lf 3342701) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16107552912) (lf 9150566928849641881624) (lf 16107552912) (lf 16107552912)) (node (lf 63228026183699) (lf 1004423673115541524) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 8117333094534983532580) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 12080930868) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 138550545711156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733373595) (lf 990896933999181884) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 107764085456946) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 981890282822516800) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 8264961099116549947444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101304993) (lf 7305577260705321746440) (lf 15101304993) (lf 15101304993)) (lf 17249050873)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 614467) (lf 8043681236124437119030) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 91268592222216) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3260747) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455051) (lf 1004400582565707784) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 9396125708) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3557187605) (lf 7527082315773431414812) (lf 3557187605) (lf 3557187605)) (node (lf 1810581) (lf 1004418176631062564) (lf 1810581) (lf 1810581)) (node (lf 139104664576181) (lf 9002902910864219226148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 8120705049) (lf 123158187999296) (lf 8120705049) (lf 8120705049)) (node (lf 68725987057693) (lf 1004413780866187334) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 127556503011396) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 1826959) (lf 6715299469142098378768) (lf 1826959) (lf 1826959)) (node (lf 13758931077) (lf 8043699256020504772672) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 107761266884616) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 7379517368183718068248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458639373) (lf 882810539720867852) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8560090972305744085012) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 13087473688) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299797) (lf 9298086840443081441308) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 1004423674323501094) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 6936741474914936373286) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 16913031292) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 131955086458956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733389981) (lf 15570108511) (lf 121510733389981) (lf 121510733389981)) (node (lf 974959) (lf 120960372670546) (lf 974959) (lf 974959)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 15100813469) (lf 136349106503696) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 9150512912042392404040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 990866692060708872) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745419407) (lf 8855337958876459368472) (lf 11745419407) (lf 11745419407)) (node (lf 12322920488879339945998) (lf 860280997248581652) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 7231871364596804927524) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10182836929063844724740) (lf 927848736091652124) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319459988) (lf 138550143057966) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950537) (lf 1004411580500721714) (lf 16711950537) (lf 16711950537)) (node (lf 13872528070710259515496) (lf 8560280133385698639910) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537050976269) (lf 918841538581725238) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187765) (lf 138553498501216) (lf 106115557187765) (lf 106115557187765)) (node (lf 778327) (lf 127556167499880) (lf 778327) (lf 778327)) (lf 9445859000902036996286))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 8265123242996786741326) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 91268860657676) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3154255887) (lf 3457393) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 1098983322371915796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 103365099356196) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 12215148598) (lf 10537312389) (lf 10537312389)) (node (lf 3691421721) (lf 112162400469046) (lf 3691421721) (lf 3691421721)) (node (lf 138003407855771) (lf 122608163848252) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 11946262578) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 1135012670153392192) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 7527136372163099492404) (lf 532543) (lf 532543)) (node (lf 876647) (lf 8559955857719852957704) (lf 876647) (lf 876647)) (lf 17249018097)))) (node (node (node (node (lf 1335431) (lf 3440913) (lf 1335431) (lf 1335431)) (node (lf 1319063) (lf 1117012567442522202) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 9150593966940080570422) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9002758780282980319240) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803497552822404) (lf 3408207) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2617548809) (lf 6641611576436974796824) (lf 2617548809) (lf 2617548809)) (node (lf 8043708269824413548682) (lf 1004413776705437704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 7231862348601457147924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299827) (lf 9150422815860589019164) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482309) (lf 105014367191076) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028021) (lf 115459727441956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1253401) (lf 14631329882) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 112163608428616) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861148) (lf 1004423676470984774) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 990899677409542212) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 2214830097) (lf 9150269686876188377104) (lf 2214830097) (lf 2214830097)) (node (lf 56630687899719) (lf 9298077853035035983936) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 108860778528776) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 9150404799263056248856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601103884) (lf 9396019212) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194287) (lf 107762072190996) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 9298167905236374257692) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761481) (lf 1004410480452206634) (lf 1761481) (lf 1761481)) (node (lf 7986667575) (lf 97867675353126) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 981891932828155950) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 16375513183) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 127558113624156) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 2617319431) (lf 2617319431)) (node (lf 12953329809) (lf 7084369458605781860368) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 1098953083654602760) (lf 7584161893) (lf 7584161893))) (node (node (lf 112709673787525) (lf 3260771) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 8265060162915189489688) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998051014) (lf 1004406080929234964) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 8117315080136474017828) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 1008913529384468508) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 109963242962996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1117015867253129368) (lf 1099000916571226162) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141303956283625) (lf 107763548586026) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 6715425586424339398702) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 5460866824533992112136) (lf 1827031) (lf 1827031)) (lf 8658067553))) (node (node (node (lf 1140924421) (lf 3227973) (lf 1140924421) (lf 1140924421)) (node (lf 125355399856260) (lf 8264843990133075312664) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638012041) (lf 9298140915524447191126) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 103363488743436) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956875) (lf 3178869) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 100066027552796) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 1004400584444756004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 7305793448880598712356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910035) (lf 13087752250) (lf 1677910035) (lf 1677910035)) (node (lf 8120705079) (lf 138550679928886) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956933029675162) (lf 1004413780731969604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 8117477222917199183932) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1117002671837872200) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 7600977391653600460852) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 6936714436824497684488) (lf 1892581) (lf 1892581)) (lf 17248821441))))))
set_option maxRecDepth 524288 in
private def p33334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fbc0088298a1eb09041e290f3836e077a878c1cb01fe08e241bc24311b2077c43c8836a1df093c82950ed84b206ca795c77707713c1679584791e0917b62e985eca1d7193433f50e98d761ae430d50e78806063c1b4490b921a242a872c39907060e5455a493987320e5449c50e38c9a19ea870c069008e026286fc2d90db20bb2854c63b215143763de87c50f493056209804102ae42ac2164acf982a2b3a86dd0d7162527d63f890492186186a4a1c9f50726250a829c5d30fda17a48298408a1b3107c34b861aa1af2e6c1e28b8aa1ab013405143bb88020eea869c21d044e06ca868c04900d20262867c68b014e17f415a88e310ab21b442a4c1587260e0460a50cd844a08cc0d94acf957e0dec56750cba18209441138208a19300640108098a18f007404c50c580d20a62861c6550ca21f5a17dc26d05f5430612881b2a17f1ddc1dd50498fe2412285ec7f5081d42ee55b837b158d3a6e02381af013d3a3e1b7818f032e027a746c2710c9a0a52479c3ff04b60f94207485791e6215a743c0f7059d0ef620083bc9d0b1a5c05e82c0850709bc31c834305052ac65588bf89d031b1c361861a97f309ac05382b697e72fcc5fc8e8509563a6a5fccbf317f212a47434bf9895e2fce7478e8d096a3a02558cff310250dce1b98ab117f22fa41cb8bf297f30df41c28bf895630dcc5588aa506fe2a9a85cc7dd0f2d3e7e25884ad1f3d42de01e842ea15b09bc856442f8c5210ba402c4b90c521a2c209826b014e00f440248839196220a140c63b00ae0a0285ac6390e5d403e099803f067240548078156905b232c41650b38db61b643eb427b809e09ea858c62f1152243c47f90af87321c22856c04f050542ae442882f90da20ba854c05704fd429e304860b0f05429630086030f053f6e32b8fda89c7176c08284e2a1470ffc3ff8263081d42863ff85f0a13f1fd43d5509d8ba61fa42f5508984de0d2c844509b8c4e00d481850998c4e1e3c35350978c561a2c13580a7206e0ad484acff3107d424e31b8f08a12341b43f787d6a11f0b8405b810f0941423605582b490bb243c42e508b976a1a7c5eb508980a60a02843c10502553e8e15482a31dad3c2e785862f0c563e8a785cf090c4e3c2a842d0851f3218b47e450858c4e18a47cd5083828e13fa840c03708560224408c81110f941fe01b842aa0fb1074037810f08b941ee059849ea0f3070c0df849ea0ef246c42b5075844608d40955073919e41c648a8832a0df23cc44e506d8ee61dc430d40ef8b162eca075c0eb002603ba14bc271052d41ae05984a09fb709c47ed50619d163e648308f8c9d173a2c25684ab1d2d3a2e7d984b91d1541a614f8f24a0cf38dc721ce4f0956390a832c6330e3a19ea831c1b90ad1418625984ab1d05417e35986d4a00717840879002a0bb02cc251505b8ef213ec2bf50599c6e393c25c8de6a0af415c7cc84b71d2d415e25a84bb1d0541567498fc109723e52829c87511ab235c46a50518c6e413e027827ea09b1dbc0dd83a0a09710043bf90498d721f5a107c6f7028e0c2a106c20d043a083a81dc5fd20761a9a488c13102b120464888810a08f1ddc3eb5045840603b2821c7f10f4941064748840a07f1e3425d86a6a07b221c43d44278826109a81dc8e7121e236a81cc78d0e1540de133803b04f140d634486a2a067011409280e8a063099c19a8278a05f104c217502d8d161a8a815c78f0be540a607281e503e208e2813c42b0d4e409643f88e9921223a2811c6cb05dd048e0fb812301c940863038601057d407e19a884d8f1e1c2a405c80b12061c2a402c2b7109a201443d842ea03b1d3c0cd836c9127224c487887a834b06ac0d28238a03718b4020842ea0331bd43c0830ca02f04cc0ac50158c5e0ce413c50138486086c2f4883912362332808c4190dc204cc27b500f908620ae478882a8ebf1d643af87d6a01b014421c500b88fe0282800c63704f9028e05880e48143028c00880a08d531d743b287d68d4b107c80045f38d5217cc35250098d1212bc35350018d2e02f42504007800e0014800500781620b4415f413b82f6008c09c812701c904e609d81390471401642e890f11fd400e36484e28f5f178436484e68f5b1eb43dd87aea0031b8c17d4fff831e06ca7fec5e109c52236465888c9fd73fac4264ffb8f721b5448c88f3923623ca7fcc90f11253fde1a58ff58c723fa2443c805110d3bae34586891dd53fce487884c9fe3064411c48af901622ba472c63b04fd201e40388e490c3202c4304889900e22227f7c63704fd3fb64498feb921e239a44cc6330c6a3c2a42fc26f04f5203e407889884ff09bc13f4849921e2122427c85f1212213a7f4c26f05053f9e08e8fe591a6208647c8820832b06540cc802c9fc7065c0c9802c9fc306340c5802c9fbf1dd40e1857e9fbb03dc08d4fdb80ea0a627ecc5dd0926138a204c3f708113f5e1c3838f06ea30521b9c3731fae0e441bc8ab49faf0dcc60a8377159d0dce1c5837307122afa7eac4b51c953f460df81c309453bf631087550e050c4e77e832b06263de277ecf6b06323e1a77acef51fa23bf418a8f6c9deb0cac18983271de93f4e3e187bb03820eea7e8c319065e3bc27e7c06d00e208e2214c4130851377e7e78ddf006200d47304ddf9f9e37b401d8dde9f9f00cc01c803f1bc1) (ReplayFast.packedGroup 6 0xdba8d5c64d235301a414b51698ff645a28d3c6bf0db946963268296a3471f8420451a18b7e17c28cfc2430bd9467635884d6a337021408d51998cae116a8cbc207232b08a40955193837216443b58568a32318ac8c7d03720821a9a8c6c25102da081a8c5c2570b8617c28c4c261230f16ec2f8503f8926245e0e687810b011b5e81f89168da31b5c3d986d0a30b09048c1c7eb0811460621884d0a2ff208c43a517d849e45663f6840910ea23542f645c58b8a45628bdc7ed081145e639387a4a2ef11cc36e51759042046a8b9c6330cfd45c647b86d4a2df02cc076516d83c241cc2f4516b84c217c28b4c26122cf16f42f85165809244b28b1c2190345458608e915f9042234c2f6515d8296081a8add14d0bd9456612b85f0a2af080c2f85155890a10f47d25153a1e202728a8c6b10da9453e2f4914d91aa23ea8a5c8fd023545263328e4ca28f199482f51458d6e0b3a8a1c64d21894506325867ea27f046c47e86d4a27b22bc440513b8ed6159a89cc5e9226f1e6489ac903119d44ce89291319fca046a897c8831071215642a883aa25b18dc7f4512b91ba2332894c80d119943c603280670471439600788389fcf3f9c89250cf8436237a85bc1190da623f641288fca1631af427250a1808a0394847c01b013142363169112a103036c016507f8d7a1b72831c76b11f1415e07c811aa0ab012442f50498fbe165c2f4503f91aa17a2435c86b11b140e60a386f7061940c63cb86270f3127d613889f48277013409d42df880a0b7a814c04d2051409e13590cea027174c809501f8826409a747c4031d1d405619790b0a01f104c8405007883e423a7cfc62720713a1e317901e9287189c81f4939a0ae4152491c5dd21e124862598f9e923f12e485b491d8ee6412248dc939128524661fe8e86922b439456749138bb64282487c267201d10be209842e921b104c83f49098d1a423247cc5d520c5235e01f9014919718bc8184123808a048a45fc273200d0b361fe82cc856f09ac15b42b584d60ad2248c4170921110e20a844288931054224428b84d20a2a167c3fd059d0b2e1fe82ca891b105c246427984ce09e217ec26d05f910ae209842a90f3010421444f5883213d2222c4150889111e20a84468897105422544f1883213c2279c41909e515a62ea856889af176426b483390f220ca43bc87910ed21ae43c886a90b721e442d482590f2209210dc8d7043520d646b8834914b235c452486d91ae22fa411c8d71045211e4368846903321b440c400f9196003a463c8cb118d205e46588169163232c45848f791f223da451c8f91145224647c8890916f243445b488f921a223a481c915122522ee48a88ba9137245444d4867922a219a46ec91b11b9203648d880c9173246c45c48b5923622d244ec91b1139219648d886491e323c448148c591e22312461c909118522564848894902b242440a483d921e20f2401c90f100522a648788a88f73247c3dc48e392461ee2470c91d0f71237e49087b891bb24643dc45fd91be17f246dc8dd0bf920f646d85fc9077238c2fe483991c217f210dc83b043520ce41e821a901b20e410d400f901a003a404c809001d200e401800e8bd7090c2e985eb119e245441981b703be244c3b68797119a246c43283250741449e26884a287430fe41d043a387f20e8a2b3c5d50acd14ae2eb852a8a5f175c297452d8bae14b226ac5d909a913662ec84d88917105c245448f882e123a244c417091113de20c84f68bd3174c2f445e58ba617922f3c5d30bcd442e139910aa1f7093c87d4f2b88023caa85ec3ff2179431613890c4a1b309cc86c50bf880242fa849c635212509ee137827aa24b093484e5079883e41e283dc41f20f5420e37b9082a0bb107c82e501b8826406a81bc62b206d406613a9018a09b0fe4826500184de4002835c41f20d5403620d900ca0b7177482d4fdf8b723f7a44cc63711310b8620282e084fb09bc13e44e78bc2139a15dc27305750afe13982be857b09cc15e4439883610e22bdc5dd0af5129620f84a4893f107c24f449d883e1272270c5e109c1137e2f084de89cb1784272436b88060daa1b7c40306dd0dc62018370877f10041df43b988020ee21dbc401076d0a661388298852b09c414a429b84e20a6a160c27305810c1e13a8306861709d418544ff884213fa149c2710525116e20e845a8a77177c29d436988060da21b6c40306d90c3e13a830e861309d4184430d84ea0c32161c2730585117620e845c88b3107422c4455883a115222bc41d08ad128620f84a08947107c251440f87fe103a891c6bd1fb1160e2ee85828aff17742bf457d8bba15f22c0c5dd0b013f4620f8fd08be3176c2f85105883a4412742c2731d09422631c9088850309bc140420f84ea083a80ec40320394486319872ea23f2344418c90d10614476020842ca237056488cd0ab0859445e0998c14a22b182c397484b921a212a889c709222310b4887c883120944360988c14a2170b4c05a82bea21320b448251078caa19343b342df8fae0b7c11c510580ea195c22e477184ea1ddc3b8830e8217042c083802c885b104c21651038032181413f51018c1a008414b50ff88061d1c0c7836ca1f7174c3f685e8a17743ec1c990baa1fb1dd42dc87a8a1f72b1c1c08c0ea1f309bc02490c50bfe09fa87bc26f0c9a)) (q (ReplayFast.packedGroup 6 0xd0c1844cc9a47a34140a384010f861f441ff86f91b1e33cc6648dc7008204cc370833126060cec6ba90510ece435c6eb53038802100c1848603215948f62008403068248f2980c4671829435e3aa90d70e1244240ac4d05a5ee4c04310862d1b1a34148288cb6a6034bdc6a986232602348c66690511bb14c06314840108061bb418483431a3d364e23b845a9aa70bdc6828d530686364a97fc015004603a297ec01b01d14bee81790250d45372e0968dcaa5f3005401180ec909b1b8442642898dee09a4200840307fe2dcc5c08289056620f297bc29d0ded42de34f90b6a5eb1d5438449438d16250a820c563091d34be82086a28def1f543e18d2f0ded4bce069859120114bc6054848ca5df18ec82748ed91da205c96e4dcb826610042018147061e1bb46e54811902210b2976c5010b0122364468838a5d721ec21652e9802209fa973c40507fe0baa972c13d061d4b8e3928766a5c31d545b652df8c221cba6a9c4010806364c9588d52a5bb029c06752db8802101496cc697017a0b0a697d2cf1a5d4b5e57192d5983a0df41c28c3c911722bc44552d38a2617c2968c7cb0456140c289857ea59f100c2028e8ca59b1e1438544438c82110a965c06b08b54b26055868d091d4b1e23c8680a58b075c0ac5299879a2e0237bc40507fe4a620a3c4010806051c37b830ea58711f4960c04b08714afe31a84792019238e95580ce90b7216c47152bd8c7209fa95dc12505d54aa6200840525514ae615e82bb256f1804009827ea56b414494c50af86fe0df495948638dc604c495a82fb10c6217441688ff215e055a95ac38107064ace0ab91090e114ac63768308a55f029c06952ad873a2fe63458bf8a557205442052a981620aea953c4650c82018422452a58a321d9a951c53108e64a86325845aa53f23c4384529d84f21c244788842a5370c241838603002a3fa294cc6dd05d93fd60248ff4a52f01a4149529587f21db446e517f849645fa8f5c6f523d51e663b68798a5271fec8b552918e6e1d5a947c0fd23d94a3636b8794a51702dc05684caa48b093407c92450bd94a26070825304154a1e4088428a50b07343c0857ea26b1f7c89a41bf81fe040401641bd837e06f4941c091011600b2940c25d0b831fcc2e0527f836e49f63b683a0a4f7098c48952798fbe16242f45207849a481a93bc4310a4d49d612685ec91c3061439b852a90cf219c4705273908e20ea3dcc8f70f7149c67f1802d06020db2845d08b17a545b612181b90b1645b28a8c66322a149be0cd853aa4db16245404fb58ed644e27c7cbf312423e3c25c8fb4a4d705140a08238a4d31a7c5ee52678cca11a259ec5930b2a161c59e5265953a1a7c54c526382f20812930c1c107ba081292fc401038208e22d6c5ad0be149760e083bca4831724071843709a147262e491c9248200b292dc6c9021e13928d8c34123cd45ee127917aa2171dbc8d846838452442c1de46818d0217fc341525981f208fc82492579fca046292ac16102e200b2929c24d24a3457c08d524f808a0392894c5d3030a44a42f6524d8d2a0b02925c151047a077a924c76b0f31491e023809aa48b135c921c8a311a549060de8165040d48fe17c904ca47b04f418351358bd244d43cb523b89fe149a89cc7df227148e6210841f0af948de0e08208a1031724113818d031646348e49080a39b47344505235838e08e2919c04d01c917ae2cb85eaa2630204898523190da21a2917c0cf245b20644424853801e214a915c80710f9483e070920ea3a7095c8e95229808e43c40165227a1e20262912c65308b5488e13187ff230d48869088e4aa43f14943d6521d84c2459e3f99166a43718e413e521990be09f40099020a42f22dc46852158fe21eaa909ce4d1c0e0a8470b45c18b8217c2908c2a91e41483e10687ad0a4a134245dc8bb119d468612b87fb2341483612b85c323a5482e12280810235482620481e1106a21d2903c0f9023148162e384d0a407471421648618d3e478a404c483200505fe0c0817f05f6218440451d5836e4752900c1bd037e00b28eac3cd23a947fe33280850da223f408e51fd84720d84170506fa0de135a44fc8bb113d47ee3328085227d47e60de8165041147de449842ca3eb1ef43e287aa91df206447750fda1fa144410451f38a9e02828f8c7e1078e45fa8f7c48523db1adc26b51eb8de21f5a8f4c6b70599479e0298fe8a3cb1a5416145ab8eea16ac3d551e381ee1acc85b51e1836e0f140f051a387a6468a8efc23f20921cf61e6873ca3bb014c0d951db8fbe17a28ecc8d311ee2084466907701ee1acc82f8919054e046a8ebc3d320a547563b683a2a3a71fec2f84ff18bbe3fc2448c89111a547460b4815d0059473e45288dea39b22dc29645c58fe617128e5c083023547260718177040d44de3f491372249471e3f985c122d547164238884a2c3020c8b051c3a0ee206a8e0c22f036546fe3b784850ad146f67f1836ea37703f426c50538482165c82951b98f02160a39ec76d036e0fe42cb87df0486174c46688cf10ca41c448183a30742077c0f087990f2e40c4053868b0dc604c406386a311ce3fcc42e883d056a0bec39e86b511b946de0c7836ca36b0134073517f881245fc08c51b383761dbc1d1505ba0b641728d8c1bb0ad146062e49180a35f10c426551ad831e) (ReplayFast.packedGroup 6 0x1b36345826b0c3e362499786cd1b150d2e28d8db90c3e4c44283851d069634fc6c4932f1b163654135868b0d9b106425d878d0ba31b8481d434b8ea64c4424186cd06961d546a7434b897200f48d885d106951b362ed85df08be118423393070abe06bc64e45d18d16029c25c803d0c3e176c2e885dd0bc2407c590842b0f161e1c399887b110a21fc7f9881911d22fe415a92af25ba1a8c1fc85910b2e03dc3668c77239e47b21a5c7531baa329c1a58d4ca36312e401e85070ea635746e18ca70dc22c826aec4131286409448f4d4d8d161d4c30f901f16421e1436f90b496431a2c135861f082610ac43d887f107a23a432d86a2898336e467a84c10c46188499b8d90898336e409a8cf525f634842838dc9262235349989329018217742f084c1093a1a143008b211b2200f4975841904d620f437391b11ab92c8698885211641130609a931125f6348467a80c1266a00f46c884c116414cd62538db9026a33d497d8d2126624cd42158d91098203049888b219ba235343e487c10bb6089411685dd21120a046ee87a5068e0d041de8d77041635741ce879116414cde2928ddca66b22044788cf51a42141c6e49335266e42246ee93398dc21c2299bc51d0eaa377299accf51a420c446cf53338a2e1342994c5df0bc2190c3209328a663117c9838da108c2146c6c84897912e1184671532d910a206496e52fb855636e2979cbd70b162f42929c13d02f548b68179113a45a034a09ac1350a2e33a2820c0531b530d1c42f4d9786de0c2a696c35b1a51322623384611b362bbc6514a0980920bd41f1885e89df200c277883c912f177c2f0845f08ce115c0358c8e826b04d467448938bbe1784321864119aa441467141358a3636d497980c11b721f243e08507112e104c311803d096e04d44498da91b5a1b84817887b191220f43d284cf1b561e345044c898bbe178432186411a5a44146cb48939b72188c64484b7007a4104449902e9913141c6d841358a0e04d46d486891b9104d609a8da695df177c2f092fa826b4bcc34481351bb91e2607c9252826b17ec9798db5112e12dc01e8db90c4640bc43d88a90ac613dc09a84f1030e04b47fc80a909161a2444088c511e2221440c85d115de011c0d787550e061c243c4831102f60744066859d01f209342f688cd19122032577d2f31b6a225c25b8db90ac61a2406085dd15de32a423384cf18992bbe9798db5112e17ec01e8db90c46158c22f932d2226154c2a885dd071a2bba996c7551b71225e2838db91afe36546c486210dc24cbc996800d8ac6105c8208897101e22bc41c800d09ed4cbe2ef85e10c86190469491051af94cb63448d90a65701a404f53299a7244146d053278bbe178469d91051b454c9609e830c9b3f014c42f4ca78bb6177c22f84670abe06bc6534d378bbe178432186411a6e44146cf52f38a3a33bc6728cf5015212c46dc861f0d124c94676850d19c200f4817887b110a21fc7fc881911d24bcc24753258d12105c8208ff910f6247c28c8ce0868b1bb409e834506194bce05492f2a18f00548635323a55e48b42175321898a41ea98fc0630c8a111a98ec6e115da405a98dc4ab0d1222b445788951102123c001842ea633080c3d3480b9016220258bcc05162e162c6015317895a40ba66bd02f238a335a98ac61109fd4c4e6878884a62317742f0930f817a1a5c252530d8dda0c32985c01b01c942b631c90aca613177c2ee9082a60f177c2ee85e108aa115c304801b09494c162c58adca3d342243d25109896e40ba57ac72b0f512bb6884870a94fb29f457a8aed0b2e2bc257ac58b0b222bd2635c0fd23d131a62ef85dd18d2162463553038e561e92980d0830a4d0a0e0248282a5f711d493652bb848645c42f450aba156054a94dc1330dc2439291fc7e9224a45c68a686d490cf1dbc433923e90e745c443950838842420a936c06b08ad48f63c081cd07792b0e1e983cd1585001e31688ff120a217444180070859482631492faa33301d48cc51f187be42fa53eca7d24da29fa823c7f1208d465610e9194a1af0e143845041815212c482050af8c9611626edc3a51d0937663e686dc9117222c2784dd7874a0b026e5c7750af5371e15f8dc58c120a5a6c6c6970945361e05484b3019d35ce1d2830c9ac31a242464d53866e21340eb8905105a405a6a5c7770f4d34f64598d0f905e055a682c4b9085533de39487a699e71d3c9374cf1807600d46f24ceba5ee343a66ec63119af010c13c4ccd84824822615c1370dce13da17ec00b05f930a61e38b5c964330a4615858b1641332647888ea99870f4c5c64cb78ac613da657c47f035e0282655c24b23e10a2697b82891a1d2f960e880ec97c7200c41342898802100c94d8cab06760c446648cf3247a34140a386f704d20a2465b8d871ac24aa420c86e1109a34f447f868b107a190c8288d8c85130c4437b826908260a246758caf19ba1b84954878f19ae1c2c34588ff107a41443218cf08513104c3e187cb0f4e0c4420187d10082333466186e1026632f495490510ece352c6b9878f109a2f8c47f8bdd05120dfc5bf4be3880610141ff8be5215e2f8a661cdc520a2330a666c2a50ded32ae1888cf3247a341497b840507fe354c67b8ccd1b9641446ec8d8f257632aa6c7c1a1260133266798cc91bb533ce20084030dda))) (q (q (ReplayFast.packedGroup 6 0x7340e183f2a73701cc29a845aa7330e9c18653978026006c04f53958fca4e4e12485eca617004498553919e4e0c64779538f80224e1a9c6c1eb01c94e2e255890ca6e701349b9538982a22c129c3c0af03d603b29b4c01326d14e162318f0e912322442f6444990f6221c224538387560b029c0cb6f0d3e2d829bfc69f17394df621e852ca6f704f41855379840603aa9bbc5bd0f494dd63aa8fc8a2571dbc895537383fa05ec01180e481ab49ac27f40d182e60d5a001c0d5000603429b8c47700d642ba9b7c4c520d51b3e46988f70d9d2e369b783d107862e329b7cb8107962e72736ce6d1e0212cc7354e6d897212ac736536d816203a29b5cbbb170a0f1c5c84be397c605629b4c01b01354d9e09f830aa6cb094c102536380d611629b0ce850995034e0ac800b01a54cde0988fe6a5eb006c15f4d8f8c46363a431c33110c544a61249128a2c309148b0520f8b9a483a80fc629203d455e31092f48e07189c381484d866e21326a9c6271aa53ed62c48fb4a103087c840425784ae455a2f5c3cb0bd5401e2029006a66b4cdc99a493f848624fa98ec24d2639446e2c5911aa6bf04949275317807a4c5a6bdc6231af5411e2009046a21300f488451ef81fa47ba8dfc1bb237d45e62e3917892cf18c44b3526f8e9e49ba678c04319e149fe1e6927e8b5b095c2d651a38482468a824c2432091247e209891e9227097c489490984d6242246bc26711ad3f7e0248fee8ba3052c2e849f7820a42c2479c7f511e527b62ee8fde92cf010c215495193ee25444f683c512cd25461e383d312a127de4f389f7079a254a9aec051098645ba66bc63119ad4d6e053868b056915ae2b584a2a6b318cc3b1847f21d54d5e32386490fad4b0e31a92c2a26f165c89b5355838615fa9a9c32d066238429a8c4a509914d3e30686050cf14d360398456a697089c10f8206a6931a3c25253478c9e11629a2c06f04714d0e1298101047138ce7199343266e11947cb5343a66a38da719d343266a38ca9a1d3371f154d062308f0ea67f3eb42308fc6a67b38946f38e4f212e381a99dd33b06420ce47bc533b9da20c8c75a533788ce118c7d453359c9a118471f5331a3d60c32997c5e1020a08e2937c50524dd24fe2c585e8927b24f449f861aa653230c45653278d82186a98ec0f724ae4492983c0f90d621362979c0bb0ade128a66bc04319ad4b1605882c0a46b1efc3e387a4a4570964491928323db177491a51e984a6038484351e184aa103a8e7c6b1247d46c67f081b2a23706e488d511d8486077a88dc24303c1425612091e09fef00fc19c931c9feb36b49888d4e9fcf1b8c17d4dd58bb6177462c8b290b2e31726e8c339064a33fa6bdc46122393546218809e95cb16245724cb7826632da681c8a909e932ce09981311ab52446376872e826b04d428c8d84826b353432c862308c235ec4888dd5055635446818cb3026a00e40eb81330652446a6a8c2af1a9a118431186590e660104099842d10f6221442e882f1ba23f9c7fa8283062235449628cb49fcf32646458329258937566e182ab122235ec6a684610c4619646598135007204cc2168885105e37540a9838d02b1375628a8d1a9ba304cc3738317182a0e0417d4d1b9966076468d4dc38c720d2413e49119af614146628659026a00e46a684610c4610b4442882f05560abc68b8ca51fea352414183111ada356c0eb89109b1701146c54da98fca45b26c5c069112d35ee15584c11a2535de0228069024a02742a98098801b1a240064d71804600540724d6b84ce235c84a89089abb18e469b4cdf866e337a6a6c5df0bc234cc8828d9a9a930d247fa4d4583fa48ca69bc04904fd33f60228125013933be025932a99bf076c3c8931c998f007414c4ca7808a027a63bc0b1057d2c862ef85e124d9225e09280989127147467447878bba1784261907a8e6733a42e8c5170ba11b361268fe68ba31f243e08ce923d233a409a85d10d9a331c665878d2112333a366c0530f8208947fb86cd081e1ccc6ee8dd50f2635ea399c7870f1a1e4466587331aed1e1e6638dd10f1e35c4399c34703fa0fd2366c34704f5174667480531b721f043e78ff70ece17446ea875517b917460298da90f821f3c0298ff70ece17446b58db91b821d54195817916d917462ed85dd25e62c52260c04f25790d2e029827e826b04d49888db90982187c1a5889319b209ac34585d10a0214542898ced19f2338420c87868ba30d2c97d8cd1026a4c4466c84c11b7233bc25d80c1044a08b4103868b1126187c2e88cf90a0a14646768ce1007a225c3998805203e1b9c1cd87850f26336c66f834307e5174625d868b04d635743c68ce10a0633b420c85d08697130497d8135069636e49888cfd0a2e346c366851b1a0d1b3625d868b014e187c209803d1aba34942838d17123e201443d888510fe0e6c454881911d20d1406986a719fe1644615434b826a130428b851b1b72187c988834b0d9a352469f84130a0e351448f888111e22c84370870296434c448448d4e8e071e34381478ba45610aa366c51b1b72141c366878b0a3a36523c5cdb90a36141c366878b0c3e1ccc36f851d1b9a1b9c4028d5f073604f41a0830c8f1736e432186410a3a4c9a399c4130d1609ac39946cd8d1609ac30f86cd0826357469b8dc30f0f1b84399d12f123d) (ReplayFast.packedGroup 6 0xb9c35d871707d2513414b92128e2f1f1c3df87a719ee1c5c827921313eb1f543e387d30f9a44044fa50958f8e1efc3d38cf7159f1c5c87448738d8e1af43e387cd0faa1f4c859887307d251349a38e33201a144ca3048738f8e4252363d377024e047c3e387bf0d5650f417686c70d921cac3d487a70f4a0f042c2851328162b3c2aa86811c6621cc8778b8e959f1efc3e387a50b0a1e9c1e082ed29260b6406087cd159e1d9ca58d05118612b3e3e686811c662b3aa1ec7c70f7e0f94a1e54afa0ce52b615782a31ea1529e617839315a530c6a538c311c0d529e15182a91db5484ea53921298630a7470b48739862318462f8b2b0cc621caa55c2d905da52a61f290bca8171f543e9939b268e502c11c4c758cce199463a54a7a94e0a9c1568edaa94f3c8c14f8f50a7d74fac71254a59c5a3e0c2338f7aa8f709d4a3d54a38c8a4392a50c0412119527e3148c14a93b18a478554278f8e1efc3959426a93721cc5e94acf959e2e3aa4cc7290c79525e4488352a92b1fa48b848738fd621cc8c25243a4864a3aa49c7c70f7e0f7ca1e549187be0ef29fbd3f70abd523e1e28b84a307460c588548d802e009407650958f7e50f2616d3cd0cc245c2613c6610da92b3e5678875106a43bc5959095184d2b3e6168acf0fce1022a45c1b90b16447250ec62f03b23fda4b0d0ef12c2162c50e4ab986fe0e5c55c47a987d21f1c3df87a8a29b4534368548982f20d5aa43c7bf0f9a519e38f8766a857124c2705183878a2e2285fc0d901be3f8a7c8cf2b285642fa641c21f045e04aa567cc2d159e47c486d917b2306320a7c7c3c5151130b6a338247048229fa5a1c76b037216442b3489191220c3a435d04910d6475258fcb43078e0f4c58f4b4396860f146164bf38b621e92490cbf31f1e248425d84b71f21521681c8cf2a90705e4106548182f25082624c7e7189151fe1998ed0a8fb093c2f6547b912200b2a3cd385065e51de7cd8fad08c63942a27c16b2181114e17f944f0775112e031844a80ef114c03b54758d1240eaa39c21f06dd51c61058517040931263ed8c488daf165c36b48918faa1f4c09f93c088d32244234546f8b1630da976c64f08b9160e9768582a8db1a7c89c546b8f4e14543d55469820a1382a33c24f0486092453b54658c9e11520f1c24303c5518e2cc859118d951863939234a8bf1a3c25050b58dda42d2a2ec0af015a08e2a2dc01100260442a2cc143074e0c1a9e4c737087a4f2429654578d220afaa2ac0b904714f2e8a693caa86b3f84a1a802ca8a70cec1df41898312404aa28c1e501d947c617f91f1289f089c1b6544d8022006c07653c78e564f1aa25c7db2893164c2f454478b7e4a4aa22c17d06e144ae2e9912b127d300e2c985891805404e2c581b920252f7e1c28bdea8871a4415e544180ce0672a1fc04f014513ee2d984faa87b1cac3d3543b9316261c30d5437887a50dc2f654398c8e19f2a1bd243237550d60af81b2a86703dc5a7543196c612145b3438987122db23d4c72b0f5150bea178afd078a2d6aa17c3cf07862c02a16c36d06d6065c14b542b83920afaa14c7c70f7e509e2e387a4a84b01340bd542385fe0eeaa10c5c904194dde3959376a83f09c413a836a98ef1a4463b541d8f8e1efc1f487a6a8370cec3d354198c8e19ea993c6c5264d505e58883d317b5447e88f81a2a82b006401380eca827170c8b5541187aa2c0a27dc4fb26a9244e2dd8912a6fb06249be540f926624dc30d540d935e26cc30d49a39342268c30d540b8022006ca04c1ed01d9501e181836ca80b0c0c8db54038ede06ec2b344d981f213622f2c7df0bc950060e182068bcb164c2f253ff816a0afa8f7d1bf113e47ba9fec0fd09b3062426c46d78dae1e6226cc43d0e7e13629fdc48710794fe69fc839707162a129fcca8b07222d729fbc5030a754fd6333846a90cf175443353f38fca17b29f8c0c716094fbe011801d02214fb617f901ca7d73d942338f5ea7d3066c1b845c184c617029f3c5010b054f961f28cf6a7c71efc3e6876690cf0fec4334837906e17a299dd33b1e4e3a8c1928ef2a7c30f5c1878352a7bf3a543aa8e98a7bb379c74a84671d0547361ed83e5061913668e684d8a7b74f6479147a98b961ea299fd33f1f354f669a08f02a7af06149e853d585fe47c29e9c22706e14f4621e93cf8e6e14b29e6c7e90bd94f2e3f485e4a793086426c53c787d21ea29e2ce071e06119c79153c3808640ba9dbd3b71c9d1cb6219872d0c794f060a18238a65f041405780b3265e4e6c27053bf89f2157a8d8c6070c0a46c2225c64508954ef609984f4a777066c1b753b987c21eaa9dbcf9908c63eaa7b0cf5f1ec2118c712539982864e629dac47f013d4ece1d2835299ef1f1c3df8cf6a7630ce466b41e38b2e412483981e2a75f1d4c34045eb8fbe17aa9d6d39f00ea1b249a353ab872e314a9d4c5c9099d4e9e3b3855ea6eb0e941f84c218abe140429d4a5ba6ea3f1251bcc2114b628d41bc8a3694b70e141c88a5a984329845b68377147d2fc62c284d0957b2af45b68bf1070a2aba55ecc2107220de455e4c2198420ddc57b538d8fd245b278ec071053135ce19f8d729ce702bc9c644ad9e1239cc2568f1ca74b019c29d53a38b6a1e929d0c1cd077d4e7e03a8296a70b381c9c28f02a6ef1f1c3df9376a73b)) (q (ReplayFast.packedGroup 6 0x215e1258408859f1acc167885711eb1f8c61341558d6e4a3c0aa82ce90b717641fe86b710b60b3a452c6b10fc6198436a88f511f622dc45253ada75a3b32452c8a52791525620f841b0991524e5af8b8f07a22eb2a48c16d0411261e4c3898b0059523e376830ea90f0274032806b09c9136635884d898532d6c6148b6ea8f701ac04e546187c64782a1ec71d0ecd509e38e941d8b961eb2a03c7c70f761b72a02c66d0ce641b2616c7e318594eee39587ac82b719c4335906c82ab229442c4135826a36e2002c15b000a055295dc7e925754eb675f84611d852aee1c9837b15754e9633286d0a73f3f84915537784b205ac0de82049fef18bc7fb484d8c4e21326a9c0391aa537ee3188dfa98931f9462453638eee524285ac34321694d1e3a59406a3771adc8dd51fd8e96501227dc77909f547c63a793ba94ff195c9cf44ef883213ba48dc40523f905fe0c1817e8e5301ac9d244f98d921af4176405fa6ee1f3427c805f024a04a40458af5235a1f5409087d3035208e40488edf0e5209bc854827f220648ac3009427123602ec8b4491b894645a2394c7cd09f2017c094808b15ea46b40d7812112361ca453f9427258129fe02f812102521f3427c812501162bd48d681af0faa1f4c0d4823901223b7c3958a7f017647162659169a0c237a253fc7c70f7e471227cc05f024a246c76f87c70f7e1aac9cb872b0f4e50743d283c10b0a13e432c86d922d20bb4364942728be418453f8b9089f3246c02f81291dbe521c27c51c58f4e0d4c1ef88910c2e51ea607d495279929fe877949b14fd1ea63d48383072a303a3d4cc1b06f630ca27cc7c70fa61efc3e69397230624542af91f12776066c3d48651275a46a416f853b09f2073a394c6030e520d5c1a983df11213c168e290369237017c9b1808d012e3b7c3e6847b08fe2bd448a891b283e0dac1818f0529324d1c87482eca8374184901d41b240630f2a0dc39507322b22a05c7e50bd14f963509025084d4cb6996842aa23f092488f538b83864a229b1c47f290d4d1e3e689151236507c1b583031d014c0e7a8829d1e45480e1c98ae2a307005400e809ea2df20c446885e6a2d3191c31a867ca29f13148b751119722523c5835093802e007c04f4fa780d64d1a7abcf431dee0a847c144db8c9e136c9b14f4f80d233da771c59b118621fa066c1d902b2002c066428b80c60a2a750cf031e9a0a847cb472d8c5a0104888870c80bf3a848b4805f1d421b643968f4f1dbe1aec6418ee302e643b2771d4870f9a30842af93ad277624524facfb91f4e1194724472d8aa63a8402f82e919061f1c3e687d50fa642cc396948712291cb63e387cd0faa1f4c85986bf0d76501ca16836f13ea3c143964af3872a2bca53fd0ef072629fa70cc261210d307e771837b072a307a153ce19054e0ab414f8f56a0d3194414a4c1398260e0456648558d1a21544844f598fd2453c3694f4b86de0c3a367c7e90d9e17a2750cf591e963a847d0c6471dff18dc33e4ea19dbe017c3e694871d423bfa7accea118613d3e3e387bf260537a65c8837b16ed378e6f482a51bc53d2e76f87cd1d42017c2a88efe9c3b3d2c72d82a51c393d2e15782a31eb13ce631b94189e0b1f1c3df834328353c067a990691c9d38d671a8f591e660a7c72d4e359c6a383c1508e1c9c6b0ab471a41498a62052277fcc8305da0dbc08189151dcf09640954ee3988e0e0c6094af78cce199457b4ee1a3062e6270cce191c160a8472a4edf84be52a276bc2a31dc50a9e79682a71dbd3a86a5582d904be0bb2700cfe121d9305666e86310086480a363c1330bf318b460a405f8d8e017c08f81270bf21cac3e387bf1c0138d677082a71e6517e639587c70f9a1f543e990b309021af43df941d0f4e1e941ef85f89c370e541c18b7292cf33748e2896680bf509c02f4e0985560a7470d405f8f8e1efc02f872b1c03144c3d2405f8e56017a6fdc6290c463cca6b5c6250c5618c47d04cf78ca20a5a02fc6c70aa2017a567cf2509563c6202fc05f283250743df87c7289a1e9c1f286c709020bb43648ace95eb194416c829691330f9457a4433806e423202fc6c708661efc3e387290f4a4f9417686c9024e047c67b83df283a1b1c02f9051090217e656787d50fa6006c00e8073289a08e42da81ce80bf1efc3e387290f4a145c363949908e618043df87c70e521e949f282ed0d924dbc16281272956047c67b83df258a180c30e845f0f0a0c44280949706b2017c6f98e351c1e38047048dfb1c05017e239861d08be0c446b585f900be3aa4750938b1d3d017e30e845f006610b401984730cb2187484988991dae3c047828ee71dfe3bac134805f082e02ac3708133294535ae14f8ead006a0c4414f940b1e963ce46b58f4e9bf737ec6fe8e051c223bac20986e102661914031804104d202ac8724e35807e38d4a05c42d110a3b7642382788bf321ec440884911e23b7402f828b0bf219143858f169dbb3b744398ee29c6b38f47118d6b1c693d1e371870a959f14fc97648738dc21c2a38bc7171c5e37fc1508e128e2f1c5c77c82a71da91c5e14f82ad1e8d1b1ea1387d50f8e1f4c3df87cd0d8e42cc17482e70d721aec35e906b10e61c5c1f4948d289a505414b8acf281642a43b394af18a60e546174acf8e522b3aa05c6c70f8e1f343ea87d32166) (q (ReplayFast.packedGroup 6 0x93408d958f9042234c98c558d8d92107420f810f09cd562e113821f0411562620e841f0d7a139aac3c6bd09bd48e60e192388f5f043c3d7558584a205ac104558385fe547a98bc62d262d56063a3836b220e50b20efc1b704861f9449f88cd119e2194838904d062e077aabfc25507c60822abec69f1eb14ece9d983569cdb094492f44ad9cda12b2a00c251280155ee79383271f0d55e600a801303de073aabbd39d075e429aabac36f2ae7194c3a792caaae30694103556f8486162c41b556d8cce11a2ab5c5b509494e7e048939ea87b1fbca1e55698176129296fc6530e8a4b2a7d3c5730a4d3c2635e8fa69e0f180496f4d6b9ad637ec784861f1e0d2f86387871b0c350dde1bb8be09a971fd46a5556783fa5092ab2d52b1d290bf6020842a856f0e7417e82b6aac71af49765561820a53e2aafcef72abb0aa4716555b8b9a1342933d3cd11a2223c93346758cca1fa433a53f3849a4fcaaacc18f1e39446688c8004aaaf555c04280871465555e526808115194fa63a793e8aaab096c7ff52a786864072445c88b254d553625c954d1edd4fc69f88a4caaa71a4c2b684a2aaa302f434b82beaa9f1b8459b554d8976144c7b9554b86460cd419c8eb29d733ae419083331ed93ae675e831b1d7155263a391aca90b06dc1e681e0a13b1fe4a8148bba90a40722b3c2430b16427445d8566a9a70aec08494d2a16f1c743d248bd8c16180c33f48a3a3d60c3a2b4c7dd216d084e242876f037646fc2b488bd0426228c26b52b38dc204cc959554785ae0a5aaa2c3a7061d550e13080b309c61f54362932e9b8b094c104411d85a2371445f4117822e084c08e47958dfe1a743ca5541844e0eea666c7e103721644666553f8b0e12142b4c5e9117615a20c4c7e503114bd614a82930c124bd28a6d14d224954f63fc91e0a8ab0aec05a9454aa771acca9cc7e922e24c62a9bc6c5259554d63048611061a50b2a96d52d1d3154ce1c6953187322db2a97c5bf24f51b9e373838915c51b9e1c58397155504de09b86e6aa5b3e6c25c8fc8aa573e5c25c8fc4aa531f347a7836ea55712e479240cb807609e495580caa4d349a45ec55278c12180433d55258c1a181433d55238c1e181c33d55218c12180433c549784e6525a9e0c40303264f04a8fc74706d95476180836888df18d4325846f0cfd015e02b87598c7610e211acceb0faa08d43e18223080a0ffc17686dd20a21d64175551ba0a21d6251ec76322e5092e123824b14794ff635b93fcaa331a2c3535157884e443c8ab551780a63fbaa8ac26b014e200aa89c311050148be917890caa2311e48755317a62e443c43944f78dc213daa87cff3056954363fe86dcaa17165c1219134aa131c84388861aaa0f192c22a41c78396071aa6fc04529bd54160e687810775540e12d840eaa03192c96541c7838e00b2a7fc6bd287153f61299086a97352e430d51b9839a46e2a7dc3e5081d1de63bc877d0c3553e635e8ffca21318b488454f7820a1392a7ac06b29c153ce32487490c3553c61688a7ea9df013c07248b191622412a76c5d90baa02ac3468490a9af0cc48ab44898912535c2cd54eb8fee1b72a74c06b08e2027aa73c04b08e251eaa72c0b301d1538e0ff9232a9c3012404f44f18dc217542eb84f0a65317542eb86e10b364ca4278459b8baa174c2cd54df816600b289ec5d50bae1b8489e842e8b371e342cd513da27a13c2a6ec0ad01663ff2244c5d90baa1a2424444438bb2175c22154db83b21672a6cc5d50bae04cc279448b8916535e7fc88c0a29f07fc8a746e78dce0bea247c689091d485e9e692170a59055607e815490ab09ac42a54d5809201a404e54d3a8864b647fe54d188061d1c3eb4d8d817a3632a63c075298d533e1f487aca99b19c4335861aa9971d143b354c9802e00940744fcf9f9e0a6a52ecaa901022972a63c65708b128d60438085146953163808baaa49b0eb492654c38c12180433f529da3d60c2259bc62f25392b4e62e843d18f11bce21e8b368ddf1bcc37787d694cf193414c46eb95a6020453346e98dd61ba43eb54c18eee0efaa5fd05d0efe1a5c1de519b8496466aa5ec16502ee042a8a2c0fd22891d0e35b828712311d063a187410c3552ee3fc9460a96f1ac436953cf830a4f3a33ad15b20bd19be3378674a6331fa493a46758cea41b28f4c7ef0f4945de226925a8eaf1f8c93a88d111a6242c47b87570f6e1b523accfdf025514de3f886bd13ee45dc29b875923d2173436e84d10c9618d496585410cfd47a635e87f10dba04143ac89f70a6e01ac8bb841d0d7a3ff42f087f10c964b2c8f494b7263218cc33f87450ebe247484887752973009425154b7808e027c0d281bd0c2a3f4298cc25329724c6410394b70f4952e69b287a7296f1dcc7e853198f3a07bc3eb8539047147a67ef8cea8eb3049429bd177020a1af47fe89f70bc21fc4129812b23d2037429b87591fde1b723acc5e10d7a33aca5b45378fa2194c3ac8fd120ba08e429b89ec8eb31f143f886010dba19fc3ac93190f4945de4fb86bd0fe245daa5bc7f1123a1f5c3ba905c8a6f14dc039845aa96b0d2485654b387ba4972991c4b9264552be35980f723f552ae5c78395175552a622a94652947194c3eb549b8c021292a4cc4a50999525e13882e0a51f3a14170406f80de115a613c6b311e9) (ReplayFast.packedGroup 6 0x1ee491f84ca8f73009c20d8019083e03b483089cb140e0de44eb43ef8aa61dbc1f789832a4a063c12d83ff0426033c30b80210032027488091ad0f7a1f3c2078121273208e23b7c3ef0426033c2a984ad0c0a00647f49101242510461f780cf0c0a00647f4829b82da154c25684111306084c010860d2aaa0a6c90944118c2e1814067872f02da106c21085270b921042256c6050c1a19fa208c0270836107c819841087df101c06786170c0a1cbc2a780191fd200ac20f84210ede46e4256830d07de3bd44e89053129d1dbe30b8605019e1cbc20d84210ede16142e1816d0a4d1dbe8778a2707162742067d5b30a9e56cc067876f0aa628023b7c0cf145e56cc2a18a172b4a1f940b987b912d2090c1ca82131306271412d876f13d22844414c6b7286d1ee61ca83830426260c4f2910128c21ef48d6476f88be008400c809d1ffe0e0c4f240cfab4a033c25695b30a8605cc3dc8a15143e16243b7855313fd1dbe3ef876f130643ec46688d3113a23dc4148a2d08be09440108019083a0dec4f18fff013a27dc507843d237653ec4e148298cca44fc36a476f88be101ca3083e30ffa1dbc9e58a2c8f7312b43ef85d32b66150c4148667072a0e0c1098983220251843de87fd235a28844f089bb13b2276c82f86b30e6e1dac3dc4829ab6620560158021004e00642a98986819f252cad287df2b66090c2cb85e911a623dc06783c107a6084c4c185532202096c20787bd0ffa46b4109876f102a0e0c4dd4815902a0e0c4ea48158cce417c1c189e08edf27fcaa091471459033e30b86050c261834a0695b30a8656942a9876f0c1a181433f841b02e6108429385970fbe090c2f488cf120641c446688b9033e0c4450985cf133e129c3b581b920c6522c8b69249206244ec05480390d1204cc0ab882710523fe440a88e9091a033cac990349427106c0b984210a4e16bc4c58993282a199cab2476f8b2e1f7c12185e911a2242c20f84210df2145489a87690eda1dac2bd876f1426287c3339290a2ab107420f9154ab6f1ff4a30523787ba48da879c3cd21e556d612f840eab6724dc30b86050c2618341cc940cab631eec20755afa39a42f242dc41b083a0494719473f8e7e0a1c42d55ad87a63332ad5c10509cd27063318ffa87ef0fdc1fe8213138156a621e91baab4f1ac43598a0d2b1a2702367c6b10d9d567e0b9834caa9700ecaa755418426260c84e89c2aa4b101c109910121cd53ee173809ca92b08b43eb54758e8e0daa9d4c1c1076d49ce1938cdca4af099c315868924e609e291fc02726bd404e3ef9012a4731a2425586a2a39f0bfc1b583690f8a550289fc6b30d62283cac689c2a19318a4351902512193ae63e287a69b97118c7444a2187f60ff44dd49e9883a107ca3449ab8b62372a4b2c24d0231258e07b895b849a24be92b85e8913f107420f95868b87256c51089688ad3106c20f85c70991084e10982e31305159e07093a8895b16cc91c42139306525410985690ace0b944a585bf12561614ac685c309591976aa58eb88b87185c30286130c1a265c4d589a301f21ac41269125247e234c1569174895b227c30280191fd2106c20f85c9095a264a2b3c2e506b2159c49585852b1a24bc2e1895712d2258c3ee89648b8724ac0cf83592b1a008430694bb21920a644d59525220609140cf8585010238d432e85c313d228444bd8a2e93d31a7c4c9465d8c2e1814309860d0cba268a497c94b125e26ce30b86050c261834a07492f87c6095430b802b02d6440c44f834d2b3e08122b3c8f305ca26cc497892b0fea1614ac6856729f525ee3f1897a936723cc013841b0032107420f85cd297603a4864952520c2120471989f892cb03e41228081023625944bfc82111a617a24b2c0f90d6247ec4bd896529760f8c8518a2692cb257c4aa855712c9159e122825504c6255c4af856712c525ee07c86b10cc644fa2b4c983292a084c2b482131296260ca4a892b0b0a563430b86050c261834a5d83e305ca428c4cb89b312fe26aa44fc0270032172407445698ad2252c49585852b1a185c30286130c1a0b9444f91e121461fe44bd8997136625feac989a292f7274c1c78a2c924b09347ac489f8c0a184c12a8617005618340f783d9061a25eca078405031e46dc87387cf05ae08e22b4c38d12e5084e4c1821312560744013801901ca106c20f8569018e227a2b4d58d132e03e44db823f0836107c17289ab0d6215a444fc4cb13251dbe20f842113d246e44fd42139306525417285bd0fea24ac2c2958d0c2e1814309860d0426103c12d89a3047e1972372c38113c1197630b86050c2618344cb89ab281e159e07c91312249084e0e88027003203943c285850836107c1ed95a5042616d4208d0611325084e4d585d3047e10443f49125124a265c4cf897f119a03e435891cf03721dbc1fc88dd1eb2084c32f865d113e159c3729474ab4b185c30286130c1a268aad1c21d081d5686ad08a270fd228b2ad0c7e30fca2892accc6170c0a184c306940ca92b009c00c9599292a03a2acfc1c1061d567612a83e7217928ae2558fae944328ac2c58a20ab37208c08d4dcb883e10846e555998836107c267919d9242264a4adc95b0b22165c50d495b92be16244ad489fa33a227c47c5597804e0064074559582f2149a3ccc3cd0f31564e33191ceab23))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0c830898e927b24f44a5494d8e4a0d3a4a5c26f04e24c0a49ec26f04e21fae15282ab1db507860f089a704ba25ac44f826f04e230c403c8929132a26843f487888b6b3bcc18b8ea283c307842da896b05c624f412e87eb1302251c4da905313411fae4b58103292e1f4c20280e104a616dc0e1812b0fd6134249ec3c10cf216dc9c5492d82f2081a2dac1e107ee25ac08194970f8e1efc171805f0b6a24b43d584d101c20faa496c1e10b6a25ac081949700be0fdc3e387d30f7e0b8c20287ab07d6038412981c302561fae00f80172ae235420f0c96b05c6009430a896b113e12940f084cd0a26132a0f0c96b0206525c12e80c101c219e449681e112c2288a0f0c25d127a07848be895c83c31fac012861512d6227c252825d0482461443a883503c2456450c41e1a2da06e451481e10b0a132428c9234925b27cc4a989ef271a27c212ec96b125a097408194970f7e462249ec947199a267233cc3c10cf22604372c947078a25f212ec25d12d61ffc496893d05e909764b5892d0a96097233cc27504e60edc1dc82290f8e525a12ec93d0c0e183c12e854d0cf116a62d484a484bb461c12e86e504de09c4909493d84e209cc35f87fb05c208848c3492d92d624b44c74937845e0b82496c92d113e24da49dc3c710ad24de30a860729920094250801720c2152c21c492d8c2a227c01284a105ce040ca4b892b291a04942e2892d134e1a7c4da492d84de09c4780492b8f7e45ac493c51320c1227e08786c9292d216e04c80811bfd213ea9186631df1205613a826f0f7305cc1a943f7839a0fda361c6c305c105a600c825902d247440df80d702551dfe00c815b21651dee11e927f0b2e21a446a91da8ec31f143de83d72b460eea372c017003e026a35bc019024a4dda30bc5312331001e37180070e11184e020862d10c5183616882ec8c0b1d6c3b087d68b87318c595859118b115a68cc9573235915960208133215610b2267c04b0139108600c877b0efe533220ec037203d106e73f8f8103b23aea1fbc27504e61e041df421383361d3c61040cf8c5a10b2010c24d23c5006600c802080571d1c20f402781e2139a010c0cf0aaa24da00cc027019e185c015860d00320c341fb87470726084ca1640198836133c365841d00320084302860d053219f48819212883b106c210841c899f106c20e84cf08431594302860d080e0ba433e8420899f133c2b2c3931305133e20e82e90dc912b63b192128843033c3a3860d0426260c3fc825f081e1d9c19f942c8033067c01080190836027a20ec41b0839107e3f79466883b10748819101004200640cf809b186110761c98212804f0e4c013441b8aa2033a013c2131306009c06787f90716106c210841f2372428c2e1841d081e097c10f838d0702440425683fd09aa24b407b84cf13bd13563a3836e899f033c4f289db202615040c289d8895b26ec8e789b8883b033c3fc840f04be08ec851896912be249c8ed894d2261106e1c6898307ae25ca1fbc381071a271a1c5c3d923c1009e06789830ff2084c01386130eee0f6c207821d057e0ef210ac52b042a44ea0efc84f05f5033eacc81df0a86033c4cd429b8b8e149a0efc1df0a7e1814306867f083a077c2108cf30042106c00c841d0d6e24ec1c289d483bf184c30680cf0c0a185c1cc893c819f033c4d5841d083e26cc2a781df14360e2c2b4889f140a28342428fa5087a0a6a1c5c0cf1366153c0ef8a252b4e56841fb89ab14361cdc2eb841f0842154c4fe934f0cc23ec47dc85651ff50a6e2a989fc83bf077c495829b0fca077c06789ab0f0a009c00c824d24ea234c410838b095a172c28a851701ce133c4cf89931296455406389972b1203c408c44cf88be106c20e841f08424d3c99f93ad27be1d541988fb11f2e4c5c7dc44ad8716077c20d841f2b2e46721c5c0cf0836107c2e384cf03be009c00c80e5019e26cc2e384ad12e60e2cace8982895b106c210872b02e6149a14dc98b0aa626ca0efc1df1366185c30286130c1a153c4d141df9366033c3dc881503be26ac14d838b139d0a6e3f2947d07160a6c4dc958d139a135424289b68537093c3f2841d053620a44e689f7185a274a0efc7e51366154c12c8737019e26ac1098983095a25544e1885b03be273c4a789c913720a6c89541df83be252a42dc16d0b960f9c42d820c83bf1f94121895703be26fc41489e91415077e1e4858b03bd255e12189bd105227a44f5495587b642f226ac8cd113a234445b84d48f731f944d5841b08421cac3dc88f302e6017c4c18527049e51f42e3855311a2233445b889d1396275c4e8898712ae255424284d5a7a210f410c84d493a3272c3f282590e6e27ec505843d26fa27444ed49d793961f9412c8737140627e421e937d13ae27467ff80792ad9261e0dc87e528fa233444e88d1116e093c0158021004e00644e8953f0f6a4f244c349d180be265c4e5c41d083e56aa4d9c399136527163f9916a93870fe41fe89bc929b03e407b89572b1a25324dbc56913951ee62e5841b08421cacaca40cf819e26da3b7c3d927511ade04f8e328537107435986b713a627dc4e640cf819e0a6c30b86050c2618344b9893707225032208c24928950fbe01e93228537181400c80cf1fd20fbc208897307aa0a6c4a5441187a225ca1f7c76f0822033c20d841f07de) (ReplayFast.packedGroup 6 0x19d633092908197029c065461992863324381461592d2186430386150c1e0e041c1940f0aaa26ba2e0c4730cf916c62a18750802f007c00b93b48b57017c49e40298052132a204c6f7054a34721fbc22b2929060e121818287871f74430439f8fc224ea1cec2490ce90d563ba8bf285f30aa470442cb82865512164c03b1195092e127824a858f064ca8e42b381624932085c019058a078408540cd8072033214fc243106d060e3ef86d682ff09b40bf402989a216dc2524025804a09bc1388ef7053a3d0a012c18300520d54907898f04ea09cc1aa8f2b12fa09bc012827105660e7479f8f771de6553473e9033053e38aa159c98f0c2a00a40c1825306aa0acc139826f1dda09c479d802520660a7c71242b38b96129c106820b1fa2487c490418387ee00a4ace835480431fa40104029928e00a41aa8183238e523400c8355238e263c30c86070c2a183c15982c7132a52e449584e28567263c13a827306aa3cac4be81e1058e26742c791ee830724a408981830032005c01280e500520d5430c86070c2a183c2e082c724f652e4493898e830709d413983551e5625f41658981056600a40dc85d503c208fc07b83fd0306203410d82c910de2164434897710ae41343d9835b1231060e13a8271030625dc9f48999030a0be20c1c18305f3153c49942cb80520d54163899c8593078407b83fd04ea09c4406886f10ae1f9ca3a89ae858f1fcc2d542b385660b1c1e28980858f09d413983551e560acc37289e68567428c014425d8c32181c30a860f281d00a6014827504e60d5479583c306aa09d41378950805326842e98947048609d413983551e5625f40db82cb03c20ff4137827100523b5477882c9058e0acc4d387e904ba25dc4c1884f135d0ace13a827306aa3cac4be826f1de20e7c0f082711daa0b1c164801f002e0acc4bb82f913020ba44b0892910b624ca17cc5d303c20ff413a82710fda45ec43a886f043621c446e42b3850e0782014c0191342251c13a827306aa3cac4be82cb0c32181c30a82710c1e00a414e8f3d073e0acc17c8f450812171ca46898f297239d47a484b31e8110262d8835485f30d542c2858b12b22672159c94706aa0784138898122f621d4437886d20ee45144ca810512a65584241817b133a448c4c785950b623d120bdc58b11f100a613a827306aa3cac4be82cb03c20acc14e8017004a0394494894704ea09cc1aa8f2b12fa1e1401482711e7a39d40638f490c56463c18882f9064225dc755896102f50b2e20481e112ae0ba44d0892901ee257442c82cb050e25a24aec2e9125225740f080f7128e090cacd495d84ea09cc1aa8f2b0c32181c30a860f12be02041e188f3281d25663ba909e92af10241aa81e1058a0bbc4a0c25f2179102613a827306aa3cac0f082c504e226044d082eb05da1b943f68f370812257c143886f1c4225dc83b93e918d625044fb899492a31cac1a7494b92a2165c4a5495192b216244ae494b8b222862398c7fb23110fde0f082c505d50d7e0e185b323190d561fb835506be0784162894705d60784162944705d90fde1fb835f03c20b141388981136a25f44d087e1078e45ec437895305d61cc47a14941803e183c23a845a8e6341dc0f08275003e09bc138860f04e60a1c4bb93e90e623b944af8c6b054238844ca8f5d1b2627da398c27504e2078414389771342174c16492950e620daa438c731288920d61289490881309d4138840922f6091c4a5894086ab0fdc1af81d112a226d44ab827504de26044be89a10fc2468c3b681b70b2e21d44378871106a2194481911d06aa49fa4abc9b506be0fdc0e8895103c20b1413a826f130225f43f091a30eda21d44378871106a2194481927f12a60bac949858521ea0d563cb814b064a1be41aa896e92a7078416282ec8edf152c2e74679807a4aba1fbc97306be0dec4c0435f83c209d4014827104e6005c4b489b5050e0d7c3b783b9128e1eec1fb895712de067c1ea815102f63aaa1afc1e112d20a1c13a827112fa0fdc1af896f05f23cf21fbc3f70cf2254a4b9c97312ed25a64bb896112d224ca4c1c27504e251d24b9c27504e209cc1dc83b70f8a4f4a4b5c21f081d25a630c82750c0e1854138860f073251d4a06496184ea09c4873495f84de09c41398f37053e3b924abc6190c0e18543079503281d25563ef85ec92a724cc1c289ae929f0b14811494d84b642f24a5c37b21ce277244fc6630da919e613a826f2b3d0fde13a826f12990f0e4b7897d0792251a1afc96f136a0f2c4be435d8e56533a12ec39f06ba0d7c86741e184ba26844a7827104e625ac0f086bf05c203c4137824d12a61fb41e185e91862234c03c9174878709c4173827305ca1afc17080f1113e186430380250c2a183c00b83c30cf203948bd8875128e208c2ca85972336263c4da943b0862252a1e1c58504e209cc35f82e101e21fb41c982290786161430c86070c2a183ca0789b50b1226741fb918d12fa030465543c381e20e4c114861904ea181c30a860f04e653044be940f078645fc060918c87870f041e1958512dd254e4b581e105ca26024a7c96b03c20b9c494494b804a1854265956b09a124f63f886dc83c325ac0f0894f0c2a227c01284a11296185444f8025094209bc13894c920c230c4961893c929f07844c7494b84de09c4618893d024a)) (q (ReplayFast.packedGroup 6 0x13fc64b8d5f0dbe118c0d0862d2036446444081d111e24b3453e4a0d891a129c5068a1110ba27e4509ccad1bba118c0d0949e94231234253882710f6055c80d8a0f834232b2506c48d094e325c6af81a1138d27e637193370c5a406c4e38881070a4a7a446c2330f9e1614214852726120db46708d951aaa0cc409886e313f2283464d81a102ae20b4482888c941b1b8c0988331228634a41ad8fe710ba23fc446cf9f1b2110a6214888d13f3338401f80391a0e414465c488d807a01040218cb120a23342415c82b008200dc647482b99c200cc64d44299b0a1234253888d13f2335c3b185050bb6177c68b8cd1026610a42af819f02ae20ac4408a0c88531234253845f08fe10a464988850342343a4fcc88d1a2612342538631278621fc474832d06221d8c319848d094e161418a8cdb12221e1467a951913f23362506c48d094e40bc3188d12911b1d8c24684a70bb6177c5078a0d142622341a18885105e33a43b185050bb6177c659815702b2067c0d081db0abe11fc64c488d8f82089420787630466459444681b306e5283e3b182330f8208941889165036628342078373111b1d8c319858504661f3c1b6836f0c9a22348714a0d891a1614a5a84d082a727ac6be8a0d1a16283c28e85050ec6338c6ce80410266284450a8885105e055c0a9832903b23594a5a8cba942b27ac6718041091a129c2ed85df142710a422f855f1fbe4332508c9eb0bb6177c0cf81a10abe11fc64e4a0f93d628346858d7d091a129c2c28da30c5a283c2938ce32612406c1988d5710f6220409886e310ba23c44e390d7266d283e31b89eb0a0e36743708a0f142210bc6d04a1193d600dc7ef8c9c941f0c448f34a0d93d6161411985df0f9e177414e82a91a56327423f9359228601a41b68e9b260121e6020931310f1282e1f382f4940f32b43c68ca8940b193433e46f38bbe17843798b3894071c0c6904a01a62a12924ffcc9d1b0a118c65149fd8ac6369a4fdcbf1091927e698884c893cf358c6c8848d094e1e4c804951913cd27ce2ed85dd0b8637542c58589165d27c65b38b690b122dba4f7c48f001613da4f5c5df0bc211cca8349e98c5e0c8c7a349e79afe4c4469f49dd93ba278e28d8cf493bb1234218841504ce1f043e485850f4a177c2ee85e10c56146c2818cf919aa33b43c686450dc227745698c7e93bb33b424684a70ac633949888cd90d1640ea4edc43d18f5274637086e313a2345a4eac62b0c5e37724e8d30919fd271e80d80412625270668d8cd091331cdc3f189c0891b176c4e38bb5138e16143e487c10bba12344ea89db13ba22644e889e30f4a1c741c88c6e93c7271c4ea858b160d22664ea85dd138e12344ee89db0b0a1f2444c839328de2c8a4eed30514f5275624689c70f8217744f189dd071a2754a30839313bd278e24689c72b3a278c4f386e78dce30f4564839117ed279e2c287c90f8242da4f1c5850f921f049e3448d891a278a4f2c04525fa02724efcc370b1230fa346c01b013912364ef819f138e16141198225045a17742f0816d231a06cc104907b008a154c577812501d24db40528ce91b4e350c6cd868d13ca0c441f4800518d2209c7fc92c9091a162421e8c5493cb279419683311a2642b46e049e58bbe17846008bff087a2fea4f1c9df138e2c1a4f0c5530d01277e4e385dd01dd27765728adc93b7271c2ed85dd13b231cc6368591166527664eb8b350b122cc24ebc58b0b2e31c24eac9c70bb617744e9c9af180d27464e385db0bba2c5a4e7c9cd19f233441918cda939b37446af83211a49272e00892fc939318843128d24938f271c6de84af1b4d271e2ee85e120f636f425d8cc09387171c38e90dc937f15b47d34409a5ee10224b5cac314ea0f1c53b45e5a37e22e446685e48ec31d84229836d0f7625aa4dec7f912d6547a389c7230e26186a4ddc2e9122926e637186270f1e1a2c38588ff1fe6217415b49b7827a559a405c33103424aca217c62d096a1e34405842e936b0c3c185833f247926ce2629378935f300c602858d181126ae58d85911811269e359895e9347116c71949a18eea4e8a4cfc7e90da92676a8c8fed2591266e039934489c73864271847528d1138e0828e1909c654dc27049998e3a1fbc1aa48998fea22624cbc25301c217244cac933040d264e12890d30409263e03090e48b7309543fa83e7038627b42dc90fc89df13bc975498b821a00b24c3c5c70f59260606e9364906b16cc0e1883492fb29fc80194c692ef0934899488d804a24443d99214800300040048156888f223422349738ce210843bc81ce92df1dd43d34969815e51424b0d28526de46e20b4c15d02d1257e2c9957c92bb0914041914b11e9193e32794a2803300649cf495980322f824abc0192a11254e00c94de8ef300643bc4951803253ca0e3c019038d24ee00c94bc92670064900466f803219ba0adc01902b51d0600c8740925700648de492980325012493c0192999248600c8e009233006484a48f9803242fa46ec019286921d600c932690e30064915486f80324a0a0dec019037906fe00c81be90db0064938486980324742430c01924a9216e00c91c890b30064740484f8032420241bc01924511fce00c90e88fcf006484847b3803241b2372c0191fc51b5e00c8fe0832b00640ca402d803200b230dc0190c35) (q (ReplayFast.packedGroup 6 0x3360668137033e176c03187cf0f8210a43b385df0abe0bec67480410f91033609b819f0bb6018c3e787c108521d9c2ef855f019a140c17d8ce9034236e464d82a50f0d0bee09b819f0852033498480630f9e1f043b383532a65054e19e89b6826f018c6dc82ab02a6018c24682330f82176c2ef82250f9e04dc68985d105f6326c0d984310a324e9a214c06308510bee03182fb085310a409a42fb80c6344c39985d1026e36e42c282330f9e42a42938d9526120cc41b68d550dc6535c47f885d266e0d6c379413782a6018c6dc848d094e188c09b80410e66324c44982fb1642342c2308427221e204a17dc0630e6636e4311848d094e117c17d8426826f018c6dc862302a61234253902f110223c436f813719262c846858461102610dc09a481380c636e43e085db0f9e17743b38d250eaa274462d8c610b123bf209bc0631b72188c24684a7205e2214417842302a6161411987cf0ba21ccc21b8d33026a149c09b9309192e0db487c46df8dbe1f2621b87c88fa70c9488647c980c61ccc2e8848d0b0a04d46a692770aa628343c3c2330f9e018c2e88585091a04d493b930906da1bce87c8d328dbf018c6dc8623091a129c17d902e886f018c214c2a51b710bee0318db9054a220447880631b7204d4692875513a2280a11bc0630f821f3c116c51d0ecd054e03182af1b7104de098831702ad0336031848d0b0a1f042ed85df0f9e1d9c93b855e80c70334031851b045a04dc11b8ca8826f054c03185190a3603341168429026e0bec21b8619834233a221bc1530dc2176c24680630862177c11282330a3603340d9855f0ea6327c9888787192a18646454429941e33e211bc1a119e908b603185190f821f242c287a5045a04de09b878d1b7908b6031848d0b0a08b428d82250bb608cc06681b30bba29f410384c302a627f45784153844a08cc031851b019a06cc2818519091a10c44f585850f921f042ef85e11b3a33b465281a102a61e945748aeb087a2b6a0a9c0630a0614646e6878d1b9103360318503085203347ef8d16819b10a4066815305f608da214c48d00c610c421b84350b4627ac214829d1a5510a62468063086210dc21a85a30dbe1bcc066842902a51bce0318503053a34d236fc48d00c610c421b84350b4614644ee45a380d243ac2aa809e88530bec03185190f821f242c287a5091a10c425384291b5a3fd419687870d16464466744298266176c2f086e106723fdc7cf81d111fe27cc45484f709ea162c4ed42fb80c614643e087c90b0a1e9428d848d086227ac2ef85dd0bc2158c63c8c5d18fe10f46d18ce306621b8465b88b11f3d08de03185190f821f242c287a5019a3f7c031851b091a10c44f58585044a08b46858d0d0f0e081c4e086f313e5054e06680630a3614642468ddd19ea1b841988fdf1a4218bc7fb887303b223fc66588a9098632dc6d540cd82a61e340668fdf1a41054e06680630a321b7a066c0630a32054c4ea80cc82a7018c28d848d098604dc370878d19ea36ac099803f067232dc45990151a1d04de03185191b8103360318519091a10d421880cd033e155409b829d21d634ea09bc78d121e278c03140cd8bb6123403184310bbe157c3a985dd0b0a08b428d8225040e252c13b82670a3210dc3e9823704661f3c805939723064cac089836f026e054c188835306ae0c3c1cd83d7074a0b8406682fb0d0a249c17640cd91fe4ce4413881300c6146c28c848d094e33e40668cce85f7018c28c89eb1fe60bec6678d4f17f2377217dc4190dc21e3441e8da10c8a34e20a9c0630a3614642ed85dd08520c2c4e74137891a16142ee85e10c225262031c5db0bbe018c28e850702a636246ca86e1111a11fc0d780470abe1d4c17d91651a0e18bc197870911fe217409b92530b461e446b181fd13f5168e031888d035e011c17d81530a0e362428e8d9522ca341c19786e10bb6177c23f855f0ea618bc38488ff10ba04dc92981d1120223a448288c7091a129c2d185631afe4c4469f95191b210bee2ed8063111a06bc2ef847f0abe1d4c28e81531b2a141c6c486e106220bec683862f0e1223fc480885d11d204dc19e89e6826f08cc3e7836d1aaa450c6968136911b054c64d82fb0552341a214c9ab0b2e162458c42fbaa2e018a0a9c15300c6545c689415380c6147414e82a902a60cbc4fd82fb035e049480542fb8a3a054c24684a70c624f0c44088f10a0e3294503887282a732b469d847f00d23a6a031c1530b0a10a42939309111a284450a8063062245944e64063942a010411987cf26120db48a1847f091a129c0318d5f1a760d6c17d902f0c621b7e7ef8d2485f704c42ef85dd10f6221442e882f05f6055c36f819f230613fa031c2330f9e4c241b6914308fe105424684a70bbe1774316901b110223c44fc8d2700c6285c09684ff0c161b7c30187090ea619fa50bc48d094e27e4693826920362214417887b0082200c0ac80a503a207649af8cb493f3406c43d885d026227e250ac2330f9e4c241b6914308fe12342538cf919b63354316831906b628549e18fdf19a1285637185df0bba21ec440885d11e23f9c384812d0ea622f427f4a11911a08cc2c284290a4e4c240a98225036620ac5068cf919b61b8c18c842f19e928369848a0d06620c5c6af4a0da612123425385db0bbe1774506812d0262) (ReplayFast.packedGroup 6 0x144c961847d099e2b0c025809f1442183c4cb851903161924323865d05d22b7232ecac3144219740c58a2707fe19ac572cae516d9289e23e84cf14422b0c025809f0352289a572c39516b92b4e0df802d09fe03640e38499017d2b0e025847d145a027a32ec51300964b0c23e84cf013e2884307865d132f05b44cb465d8a32062c8b28a210c921934323860f0c1611f4267804b013e3a3c2aa868105d22b4c56186d715ba0fd432e83090802289a56ec73b07d61eb2561c2e900462b0a569c2e902c22b0e1858ef507d629f639d83f494f702ec2664a77865a0c5475a4a759e4207647374a2f853a39da0c5c51908fa012c04f818b145b15543404a298b2e16245944a278c92183c12c81210ebe089443890a7144b0724511c1c50059062e961847d099e012c510860f013e05cc4cb86490c9a182c747818b0a2609641748fef0db604841a983570596089420087cb0f4a0fc20c5c23103163fbc3af835306ae0ea41874a21809611f404f855513f5280e31a847d29fe012c50145398a72489250fc0bb0945286e1be8397183928663e0944c942f490c8244a15837e04aa509c22123812846201818f0449283e12985e0941b09240439266940f057c0b7810a940753dca4349ff8252048405e930f0032027c2e881cd1d091d8617f83d70ec127f686c84ca93f718d423e867e93e70e9481c49eb87ae428a4f3c6312785278e08582e093bb0b44aa849db80e201b411249d9845241e47e886c109c9275601c81d9202d2746033808d00ca168a4e7c129044927361d8822493930c9499b49c183ca08924dbc10f216126ae3a3876693371db41e6950a929703e435891fa923b09540e083d90409246e5d48b9f0d3e2eb2480c4a1093e1a4c2bf48e3828621ba031c063133522c603192268c9f018c327477f80c61dfa302c0630c09228e031929c912f018c73646a980c61aa2449c06328a9223603188a2906f018c9e0482b80c64cc2409c06328b91bbe03186ee8dd3018c37447e780c652a23ebc0631f9d1f4e03191528f9f018ca6841a580c606923e0c06326851e1e03193568ebf018c859473b80c6411a363c06323d51786031925e8bbf018c93545dd80c620da2edc0631235174603190f085bf018c16f45a380c640a2285c063123913de03190c2890f018c3f3427380c61d7a11cc063209504e603181388277018c09d423780c61f5a112c0630471035603186ef01a9055e02288968283518413e4137967a2762066c0632aa2040c74292db0d2e02f4139812b04720b5402590f10dae00b404f814108e24a14a7b84a480c7018c2e8850b191236e2031c2370bc2177c112850b08be49b42e88413019a018c6da85db0bba366c67481370082370431685011b621b8409981570abe1d4c59b87091a2623fc48280490c6e22a444185a3272e4ef427b902f1a6610fc2538269107a127c2438da682af08dc67480631b6a14046d88133044a04dc6e086e10ba218b4020850b08be104c06685dd0bc2067c2aa890f138e055c68984a7104e012431b88a90b46530c33f84f71a66127431f826927f6369a317c6ed1ae5142e2e8850b044a11fc6dc862300c636d428b8ce900821454280842d1b8236c444086e10c3323c4a6b450b8ba2108c11280631b6a176c2ef850b0abe06bc28a8501033e1e1a285c1370ea6018c6da85170a0233a42e880cd1b8252843708db089d713ac39d852a891b0a1c0aa4437a06e00ec47142338c16180c33e42258a1618646458813193e123464d8233086e04dc656862f044a033465484ab105610aa30cc50b091a326c1198437026e32b43178225019a32a425c87d28467142c21b80631b6a010c446422580c636d428a80631b6a144c0318db50a2e142c22f82330f82176c2ef82250f9e06cc2af876713d627fa285c2a9086f186464980631b6a1b1c21b81a10a261d4c0668d070a1636e44f587631a16349423189d1294110de30c84368d8f18640318db50d8e145c66846c78c32324c06680631b6a08cc2ed85df044a052c0d081b3026e157c69285130a02117c68386c71a2d22362898c9a8a1703340318db51a0e188c23391171a2e142c9848d250dbe33fa415c885108e3372409c0631b6a17742f093208fa73c1421541b9837255ba3e4c6030cf51b7e31687d28c331b7c09b80cd00c636d43e087cf1946144c2808517105618643e487670aa227ac4098d951b9a33e46d181331425204e3a980cd102633846768ce30dc2118c84648138f9e1f043b386370ea603344098d892566189c6c84813819a18b4309880b1b3a356c8278463198a2aa488c833b03ae35b23e4c13700c636d428985010a2e18642ed86df0bbe157c22f8787819a33a46e08db10d8e361230cc0631b6a145c30c8ca28e670cec80046f38dc60d6c99b900529ad1b7e0318db50a2e43322e8c0631b6a144c6c2448d80c6144c6da4437846e334209ac02305810336066813508530c4480042fb80220a5a09ac0cd062236e4399833105f604d482a82af19590bee066873306620c4409b9055054632b2066c0631b6a04dc28b80cc846f018c28b8db4826f018c28a8db4819b0334692833119a10336196832f19f1018e066851d019a08dc03185d1026e067c6dc848d094e176c2ef89c90a36141c2af845f05f610a46838d171a4a1b848ab442980c64bea17dc38d026d)))) (q (q (ReplayFast.packedGroup 6 0x133421c4bdf81723452405c033101525ce33587f71d1a46945ef89730f9d30ce1cc83931865348e3cd83f09a4318a43c693e49a3f1a4c3c14d1d806e4a1c044446f819a11bc5014d1b8806186c63886c728592bce5798acc9a33393c1548f249a2f0af415f81c908024ffc68acae9272d344e2898206891b0bfc3929580890b12142464aeb80c62bac1124d0f8bfe4ba2686c05302e6217a65cc33b1971342e24e92b7093d342628d83569a0f06443a84d03a426102427b829499ff0cec1b64cfb8022469256dc6490ea12a064b58a8095ab1fc43d34ab98dea0d3a53ccadb158e29e4ad68ad494374b5c50d8ab91591286e50d92d496572cac3c88cf9865e3b4267ac6c7124d33b6638836c98ff11fc5094aa387e2514c1fa4aa181724e0a3ebd0d31ffe1f5a4cbc6e918fd0dde4cb8aa107220dda550caa1154533a611182310365339605c82c099c719344ed8b3c99c333341fa4cdd8cd6126424383f099b70dac48a4c858fca1f6c6424cd981be03644904cd58c5a18c4a4e8f3499a318cc374872e8faf19343eb4969809a25a2667c1a11d9d333617f83f090b703fc42d49518d3225420b3c167005932ee3e28cba986f30dc4494ccb8eaa3e6a662cae926d133061d785712af132f62ef84fe95430de45504cb18d2a32c265dc69918e132e63c093a098db07dc6364cb7902603b261fc01b187d32d6031845c996740748cc4cb1875a0af2656c3bf07e132ae24b8ffc89bb14e426e822493571fe44d54ca988621202652c06308b5328e4ed8292993f094c1034c118f3a304264ec7c507520db264dc3f100be0faa64ccc050449325e06e8b3c992b173c28091b898b709eca1f904f07ba316a649c7ef0f9d2fce42f827d00222fca647d2f928492fbe27b8298955b2ab41c28bee9917013c9b64c89849228e22f2c5930bc931fe377852698f7132c2db930e98231e8411b4a1b94360e146084c798c9e1162638c74d0e96186a202c2c503c2101415c83ab0dae0892637c2c10c220c3a636d2ff01d206744094c6b8d2608da634d11f2725318e389835298b718049624c599d123a0c2308e94987f008c0ce4c37875608920a4c229045e042c0a4907c940f08841178a070365307601287b31791302644683508a7301cc29c44cd8a261332576cf7b1f0611847be415995da0562603c1a7035a0892602c5350901300e352906098032f243e2841e97ff02bc0724bf9804a1fc449487a697eb0704a114bf38bfe0a625f8c5cf0ef24f9a5f0c0af28112f7e14286f7044a1b943eb4bc98e3e1fbc3d34b3d853224cc3728224967315048cc4b37845208841044b358f8a1eec3b34b3183f207b41124b2b8f223a8a4b0c0b10d2e3a144b084a4964706741124b2184a23fc258dc71906ad183e3078f8695e33df471684631ef51d063a0848695df00cc66f4aeb8a6a115a574c1a90362089256ec81301d12b0e49982249563049c08f8224953f2ac496e449b893602fa513c7b30f4928863bc89ee932f2db45ef8a9e925b3f5c5ac8b5d06fe2db240bc3f526ea0d4a069c845007220b440b80d2904f340c41347cb827e06723c8c32d06623c9a31fc7930f223f22307c3391d7511f6363830a886f46b4aa486490cfd033628980198032006c23e92c30c1e04a409289970ba20334a6184cd25a21292066c60f025200644cb85d10f861f2c20083ff024a11f496185410a3213343d28fdf019a24b431f8437197918fe3e587c30f4a100c2028d791ade35d43c6863e925b0fb449683f0886f1f2c3e187a50802100c20283ff0226129c1e09289086e077431f8b03078e2c0221bcdd31a8e373c68c8335014e10da4b9c01d003e006c335897293f715e44f74997845618d423e89ff132e1f1432486a913f527fe36c9438932f08ac23e89970f761b6c3548680932f08ac30781250032006c9618237132e13344f7c6930949265e11582370af213322bbc57707ed236e97387d28c1f11f400c8069009618d446d867f0c923a3ca61860f0db21b6c050801d00364b0c4cb92e71fbe1e1c28c851b03621f4c4f783b5111927be4f783531ce655dc2668775094927be18987ad13de2db41c18bf493df05cc1a84997a5ce1e1423e88db298622f431a867f0c1e1b6436d80a1003201a4033806500364b0c0258787132e0bac17082c1112e1e049279498932f028412d840f0fa639cc1d784cd0af21e0a46dc47d0e071554050465d9386121a31fcbc9175a2f0c5ab93fd16fd183e23e8a2d014112662008421046d09a63708cb6831702a421b40198a0609a4289865d03164594510860f0c1211f4267804b013e09649618d15003109a6289865d031645941348d1909d22884307860908fa133c025809f04b24b0c00cc1250242133400c9569093109a646d84150a26197402592c308fa133c510860f0a32062c31f8609024a13a48b2809f04b2129c26681210032129498780bb09321bdc67d82691a3e1a2c69186e10e0512660d482248033071c2bf84990f96006246dc5130cba012c961847d099e2884307851903164594326863f26e2129c6848f171e263b6413488db1e1a3c542818f1108321b84381868b13fe3ba246dd1651db209a478b92c3094e3c5478985fd0a063c42381c6270f1a236c41e88e911fe1a8438186cb275d17f63138689082e158c37088db0bfa225445789ee8cbb) (ReplayFast.packedGroup 6 0x19dc33886d90fee1854173918300321d1c68d84992a69006609282e90b6e095c20083ed07d6173429b801909a1095e33b9183024204a433586710db21854174865d04ad16de8008ceb0cee460c09081290cd619c436c861505d2095c0ad8741090e1d145918dd507d609cc0f790dc84af1fdc1fa83ed038212643a28b22845b1fdc398840904ae09643b485b70e8e08b47ff4769812204843fb861505d2350c36e87670d721aec57489591a65095e0af87310fee0ba4173855104ae484c53f85b70e8e1d9c3b485191c651da65c7838716bd16de39887f705ce501c68142578aa2057c3fb82e9024a4e5c12b8ce10e8e1d9c3b486dd20fe132c2db84d08ed31fdc17482e70dba41fc35d945f0ed1095e3fb825699c304943fb82e919c2350c36e907f099613443b385b78d7212943d185b707e933863fb86dd20fe517c8b447318fee370c237d3e30db9095e6a192a482bf1cc412b8d7d02be42a4237863521d630c20afc2570c2a0ba40af8d7f19c136f615493849aff057c12b87311afa530c30a82e70252049409091ab1b9e132c6bf82c723e254044fb8dbd1bb3284405d886e9b7b4e5c2d784a49aff095c1748a259c362e6c1bd8b7c93771004512415f8e62185417389bb04b235fc6de8dd908063ffc0b7815f037e35926ecce8d186136f682883471b2535fe4dd825904ae1cc46be94c30c2a0ba40928121011602446bf8a11143e36c68308d9b97220e545dc4d7f8122022c7ef8121024a530c30a82e91bd2418450f8ceb15d135f612b82e91adb154c3f04d5794fe55d2696c55f0e9e4fda670cce10fc11cc6398825705d234b43f085ab05d2063ca278d431b2134b639885ab04ae18541748129024228a43f04d2b9e9e1b72514c0911aad26ee12b82e90fc31f845cd839315351f861ca839915151cc612b86150fc21cc451489bb19c305cc6ca4a2984ae1f8439890a905ce338412c8d4c8e63185417481250242012c2d587311a662ba42008d7f07e11cc68548129024228a4025847b1abe027c03387311a864fda514c519009611ec960851b0c061f0c1a982cb15d228a23f0c2570c2a0ba417387e11a5a26ec69582590b56366c1f884011b2a0d1c0b7815f242606fc53f8ca3025638cc0e680c11b7934ae69687e104ae0ba41738ce104b235346958e330f51353690984090526328c0088d6c9a5b154c6704d2b84b20d1c8768c83209e17fc6a64d13973643bc5ea47e199c21f843e181a90122022c09081290c2a0ba41128a251a6606f464d893c99c3095c4dd4cdd8a2a1342619c9331a591f8612b82e91a55159e5c88b7706fa2a3a12bc61505d20b9c3fb87130db219c4335825708061f3c3a38d1b02b650b466e8693067a55842b380cd10b6094c68945678ace094c3a384030c2a1da46b784d519c230ca3b4c12523524184aa4873f97220e4c547425784ae16b6389855b8c2a056c36c8485846a1aa212bc7130cee1b643fb861505d20b9c242929304c2156c2a387630eba12641f8920d0b5a095c2898d7d025641d4a7e80f101fe1aa424f876920c22d345dd8b9116ee2ebc5d887e10e7d35f694982011bb1121638986d90fee1854174875d09320fc424286150cd619dc2a080e110b6172496584d113ee0332242c54105d21c4c3fb86d90c2a1d7424c83f10aaa1212689d2bf1a251216389867702f2094c3fb86d90c2a1d7424c87630cd619c417482e71bb235f44fb84850b661de48cb8ddd0d51121624290bb22fa36c26bec45b196a35f46eed2b519d5376636c8fdf23060d4c675888c9bab0b9c094812125be4e5c8c189f728822c8c61b81cd093e1a62389c6150fee1c4c36e4dd3971e45f45d347138d721aec38993e29ba30a1414a84f78dee13da02ac12b00aa13426e7c12508de13426e6c4b919ad37269f48a7f19e51d4630486110ea208e26e0c1eb156136c65ca8db116e512165da8b5116f22ef42428bca9b7b2eb45c78b052b5a2e926dcc41724ad36d60438a8a9b632d249fe8b929a2746546894c33845e36746414ac798662b1c1ca8ad89b5b11947034a298ba2027a2e1c5c314522cbc2c58c5c9b570a5c00d8a209b4f09840954a25813e28945744da3838e15f205fc227017e1b926cec0d701ba367222ed4dd08b935966b28c069b430ed43c0c143061d160e3c085828397072c0e487829b3b100c372802d044a050c1b84a1f838e287a6cdc0e11906513a6caccd91b27320c876485b81c2094c83a8c83232a04ac3e0885a8f17188c3c58668996b465483a908719692c8e2e88b229b230fd41f88d8985fe46da6c2c54308ad35fe289918c9afb00446b680629af3163c2c58c4e9aeb23e46414d738e9e066c80e941f0c364d1c18283ec9adf0a5c0088d6d13b533862018011032e35b41b487c119c135b69c391949acb25a48ca4d63808239826afc04b29d1356e8c4855e9aaf34cc5084d559f8a119c7cc4d518e3a47a26a6c04f04de0d1c0d989211a9a02ccab04d4f8a2a1e9a3e1c7c30faa1b726a6c073032211726a3c06b08ea53826a1c7bd1bb134fe008801b204209fa69dc60908b9084e109855e995b0cec6564d398a32120269ac2ad1f89244619f891080ab01540df4d33811606f4696ca2507e10bee13e885f0bfe0bea695c097122934a6252856f09a1349e05d81c7094934967d58f9908c23f1268ac601099b)) (q (ReplayFast.packedGroup 6 0x1bd44764a038fc63212066ca03019935f60c7944e9adf1bd46d04d6588ee540227bc28509ed353601b922e90ab1a2c86447958fc645421fdc7e30f2906261fd8188882f105c42a486da83e21b248cc025123134ce39e940a9a570e645324d298026423a687d28b0221300e2538c028b5316a42654d0d9a52132a681c4cb094a34062d784d085970d4c16583568d1b004c3464ced836e492a624cc490fbe312a61ec36d283e1b92510cce114420e3c61e4ce194422fda661c4790a4d311e304801b052d2b9e1ca839315cd2bce57983930732311a495d41f125532460a182249853361c4779034983b00940df4bf58fee1d9a5cdc6110d2a2b6c11b418b8966062a5cac24915912b560ad8ad4971b4f9c2e74b498fbe4a321c4d3f915360e245cd446996de11a45ae4b23971a30a21e3c3c7151529f6918904c84af095ca088b9c83070f340c14a298b2a179a507c0530682217a149c2951a1e0a4a4fbc35307be0c3a4a8c38f14422e6a476c3a9061120a605d849e8e6300444ed8be1270e1eb235bc9db052d16ae339861a891b1e3c72843ed81ae037401643d38abe141c67942e98e622a2a173c3f5141e0fb2143c39306f62a1a00cc2870a9e0ba41e9848d173600641c78b5c80330f4c246828705ce154c00c42e785d2123451240198a860ba45cb861500320f042d58b0304862e3c5cd87e505ce2d2412c8b95105205cc5c98fff0ad227da2d5c18f0d6e513a1e9c48d144216ac246828704b200641e0861505d20b9c47694c307a625441e08a25072a436c17f8f908b57123451085ab07a5255e1ca8bd487a7123400c8957072a0f4a4abc48d12ae28861c3839516d9255e246828704b200641e0861505d2254635b816b1ffe2892476c553050d0f4e58983d317b91c3e1e28cc2891b1554143446987a62bf2143c2e90fc21534246801907821854174870f050e2e744ab87e0850f0ba43878b970fbe2a2c12482e7169212344768b8f1b6a0a1c5c987df0cb227dc21d84688e1f123400c83c105d2254438749738eee2b524abc15b0ec62b524a8c7e107260e1c338866b183a2a12387c01912a2123400c83c10c2a0ba43f08393070e0dec1e38a85150e10845fa45378eea08da246c2e9091a2a2c387839917350a1e124882927262e5446682870a6d1c3e3fb848d05d22a2c1c0838d16e62d743a392e2891b0ba43f086150e1e12324a8c3930e611c3e3fb8d430ece1c3c38d87f30db912363fb801905ce0e4c1c3837b078e2a142468a8691db0ba444bc5510fc10a1e142828723e22dca3ebca9d0b262a3a1e3ca9d078e2a223e0c16302ea00b2398ca9d07a629c229bd0772289102612980e10255095e1e883cf162905bea0387a682d3558c36e401980320ba417381690812095c12c853702de28943b48fff14fe146c5788553295514de12b8259081205a400c82e9052228946868ffe881305a400c861505d20b9c094812104ae025c045809108121b6436d91ab1fbe289439884371422439c3198143035e26ec1ab882a8813095c04880970242049409481690032185417482e7144a100c0c78a1110e252ac6ab89f715da42a47ab91a90bfe1824ab484cc860b23b4816425785d21f840b4c0190c2a0b9c3fb82570db210240b4825902de14dc3b48e8d234a1f5c3a390ff0022006c00e8101093220ac0b5897282df09648008fef2a3605bc50941698812095c33586710db21fdc00c861505ce0c1485487691d1a46943a38d1b003a12640b495348ed31da415482a31da90c1620482570cee1b643fb80190c2a0ba4173830520a240047f790751906004400a8053234a13543b1875d06a212644464305860a2bc453f8c308ed337fc14e8e128813155412b8409019a357c4fb440984ae19dc8c193971fbe0b9c8d586d90fee006430a873108121d1c49594750932011c415876306ad102600c82571fbe19dc0928731272e19ac33886d90c2a0ba420489f70d5228848e247318dee0a7468045b79f0a39fc25c8f7a8813006412b86771fbe460c36c87f70c2a0ba496f806b0932027c023876306ae0c1c77a8b5d06f62d6212bc55104ae155400c829121520ba4a528305971e0e4c54642578fee006417382571a563d5a148c2911df20aa4717429185560abc6ff42578fee357423741c58f8a25420b4c51b0a320d5a0afcbb522fa2e420aec1c510dd015636e86b90d76255a00cc15f0c2a0ba400c81690db21b6c148815d04ae365402a83f507d61cec3bb86490aa645e433f425782ba09640af816920020a4429b82e704ae3ffc6b28101234a30c2148c1690032057c17482e7025204848d5815d012e22f4496822d94224e64873416982be185417482e702ba09642db87310812484c148822d1b2a063c0b4893d0f9a33dc02a91b713b6326c182939882d30fd41f681690202225a148c7312426102412c861505d20b9c6a68d6f031e3ffc2ff86090c161aec3a6829102d233b453e93248e63096413d885f190647722dbc15d04ae048412c861505d20b9c0c78a292a5224f212bc15f00320ba4496422d85d20b9c149906900e224f41fa83ed03821f020aec2e90fc200660af822d2002006429b825680ab0964070820102ba015229bc6f705460a74648425782be08b436c861504ae1b6430a82e907da10843544019845a057c2aa801884af056c35440198cd6) (q (ReplayFast.packedGroup 6 0x141c2828357041d07ae0a0853f0e3208d43a881eb03ee24d636e848100c6558a3a8c1410a7e1c6400c8cbd1e211c6600c80eb261605a465442898e3232b41a784d10d8e030414441418ce630c413e8ac50676414423986d90a7e24d40a091810ea227f249ac53f0ce630c413e8ac506760c4423986d900321b2c4db875113fa0f941eb90751c5e00643658a97126a24c454e8a890fae29c45188db493fb245456582ea936f19cc82884730cda1b6c36c8615099627f44db84951a362a1a4fed0510996120c55a867304fa0c447f780130db2006436589fd163e0b941eb90c4946309341218a30958b1b6c23990b10ce630c413e83112a2e414411a866d0db214fc562907b0ea2342c3f082e5081e08745f8893920d12fc630a85cf17e248f424190c8a16342c44db8221081e0baa685ccbd29060bac90185b3136e342c83047519fde004c82886db16e6418490182e50ea141ee188861509a2132ca40851509060d44363861b20f6125417f90c905ca1f82864c0190d96431683a8d2f1c5f0e6458989ad13622f545ee91df171534be54b8a9d15062a4450b8a709a572afc7174cad8a2e14541ab4b1fa30215b46564751a5720afc3b0875095a334049874acb926e0da2562c615125251aa4fbc9f706ad1c5638a87270c35039e40980e6947f18ac6978278947328e41c98d2a947328e41ca8a3e878b2b9c56542ed85da0e641e24a81869e4b941ab496b80ea24aa1e2c96b15022b441e28ac485db2c7c176445d9fb60a3c0cd845d0dc9408e00e9022a18719945ec50bf87262e3a85bcbb907062dda386cbb70e1a2eba859d2b907ae4862857c6950f0542b627b86b6a15749343c350958206369a22ad4c708a942463fd91a6a11f096c3fe840ea11b1af400c94dd2465420614682eaa0fb10346588236a0f7186c56d868e994b192c652449b805a126c30d4b7d871e0dd45be50798d921ebc087928ea0eb28cc1cc8a56a0db2a341cc8baaa0d32ee4831c399151d4136272810d2349059e05892c502ce4eca543cef115360e0c543465383fa03aa22ad1f108aa4d34329836e98371b248264ab7956e0e041cc8c1aa0a7378c1704b2d98ae31946308a6924b22cb2826c10f05c1412e985864b215e19fca6e863324660d5a6f1d1f1045e41f43a6836e988f378c15782a31cf12b661688ad905d61d8415e8c470575411e26480b313dd40e63839232a0530b946664ad985a24bd255bcab707062b62811c01b039e276a810c35305960c3c00a8023027e2ac407250158c6e0cec809cc7106d500260048878a0130bac17a810305c14016a168e8c9feb496c1774089806e0222219c6e108653fb662582ee95af2b5c3318ad8995b32b4175822905c13fa61d881ce9fcf02c4076470d810209144bd4707816613220b3c04d02cd17d638685f50e0d3f8e31b90e29fc304f48e64be985ca29fa4bbc58924f225dc4668217117244ea09dc11f02752ad62189204954f0b54a2b4aa5956a2fa4553837b15492fa61c9838117d13f3e542808114893eae4ed91a49f4f469400e953497d72fac1ba838d156d3e96a998ad9071e2aa27ced53315360e3c5424f5d8ff23d7233ec64b0cf93e467b58f71871a0dd45434f6b950a0e045ac4beb97d60e045544f5d8fee0bd265ec7fd23c131d6648830c870f0e1c63a4c4b84be1fe42074abfaa660e3c55f4a2390ea137a1ddc9671e450ee61dc83bb0572288a612c5cf197a149a592cd0d0ba10fbe7bd8f5b1f0a0fbc73f42ed964a30941e68c4a85d70bb41754f499d0a400a7a3cf711ede11847ba49fd93fa340a2b6c4d1099615b44f74f459f3a335c79643219ed60c8475d4f41866a51fa307c60f1ded3cf636e907f28bd3cde28b83568d87182486286c285433ab476682a11d453c4678882f485db00641764f2b8b761342592cb1f16493c5e6e782789e2b363480144f989f24bb269dd0031a753c468d382ea889f113c24a861a93f3089c4fc4f0da00644120fdc1fb03de0892360c4e129ee1b049794f058f361e1a77ec1f703d6089265dc7cd19753be62ff91149c5f38bc5b64ef187320e045be4c91827e3242611c38118453ba626484e52ad138be1cc8e2e97ef2eac3318ba895932b245fb4ee58d1e127263acb5d07262a125fbcaab07262fda5fecb6d0cce198c5fe4c5198ea314276cc68f09452afe1ba8abe870f0e341c38a8a956b0e341c3837515693b5678192ab1cdd3aae3f7876698d70cbc66b4ac9871a0e1c56445378fea14da347c68f18d53a6e4f793490f9d3a067a794f6953f1a2c54f4e75a14a186a6afcd5f019939b65cf8bb5176e2a3c1ce8b4c9cc71c6c2434e6196c20e345474e2f87062a925b9cb732aa1373e0218dce9c433e0474981d71d95386e92d8c029c33517caa982369c271d1c4364e0987262a624fec6090c0218444fe4e018e9a46a26eec6090c0219f26ead397265624aa5b9d25b0d490a1e1438b7307022a2a666c357199a0d4a6b1c03d1ac5373e01d803f1cc536d639e91da9b43549c68145a98b5213423e4c60b0f912d0633286671681365643a84e498a3314c3318c509b0f429c27b4d7f95fa2dbc1e68b5a990b0cd44b349f9843e081224cc7f70931274600d89d082831ff40a046f386621bca192c32513f126e618f89b890ab12e442a49d78b2a275a4dac6ed136919d63f1867491db) (ReplayFast.packedGroup 6 0x1542a786d900aa26fc31083ad02ce30c431b900106960bac33f84371426254432584e502d5064649c8a2082d7300c6f44167875a0064075805502da059c02a8223137e10120b3c0190c2a015436c86db044641441d680eb137e513c6be816b046206340c88167140d2b8e656820882cf2e6c96281670a2a48da1d6c22300aa185455b8055044626fc1d684052666006457144059ffe24b21d6c0550c42088c36c8ae5137e0eb450384cb080a13421d6c0550c42088c36c8ae5137e0eb2571d23301662b8a572d0510c6e3fbc1a5867f0026530c509864b09ca340a202d2db2aa21a5c74282d3195a2a842028c0700b10eb61d68a0785d6254650382e0875b006498586db0db2185495490d503663ffc0c88b9b02ce0eb45be4223844626fc159c95115c9088e36c8221137e0bac1708055035a1884a61825104461b6c60483c105660eb461f86371fde19fc00990aa987f4ecc74284cb17e341840af43ad947a1e1c1d68d228567414496282b317e24eca604c22105d60b840d694c304462df460486371fde10dc33f80130c961e1c2728e1b0ada37a2604c357069a18cc51e84370c961e1c70d83b326c237a25bed051258a0d5c1a683b317e126fe02a8621137e10dc31b8c30937f1b5c31088bd2986015484783ff11e60f5ca58854302e62b6c3af87831a0242dc61890611b8626fa36bcb7d16da0e0c5ac40e381c6036c36b4ab782da213c0d94935834e1f9e40992328c43154c02a45a9827a20aa237d3f1173d0ee63aa86211015050622f940720fe1f0c3f38e3280ab302402a814108de0ee42a2845f0ff641fc3e18aab1c66006c22a8f3d20c242da2a2c45f0ff6132c83f8d430f862aac347801b0b510ee60a080550ff600646a18f1104c60ee41b782270a8a41b21dcc0550ff6050400c8f1104c61f0c61f846f216e0ee455b446f80aa30fc23745458ff615143e18934987f01540a0909124460baa0a0c1411813153402a4141828230168008c3088df00648d080ea828301548d08c0508de01542a594c302820bac61886371fde19fc009864b24b61284a0d4c0588de0064075446f80aa1fec2a586d92986050400c86150b763cac2f8822104464144237930b05d60b84159816717e31e1c51e446f80aa16ec3fd85f104421324795814100321b6482880b30a9648cc175904b06ae0b8492d850512c1050602a854d02810a267f5902c82833e7402a854d00aa428c1eb87fb07ca098c2f883ff0c2a152c29e85a7298622f43c1875f15b64054618405582820a243fb846f02820a243fb861500a92e3628a820c957303ac074801b18d92a061d990ae932f2c141e68b8283331fdc30a8499105501de0cc8076851305043ae86d90fee185411a823705120bac4cb947509aa1b1c113821f045e249c34a85da932f0a1c144c1410ce2185433586d90fee1d7424c876305ca0a24ac084d51a36087c0c99535081e0cec61842899f22050436c86150eba12643fb8235046e19c43358779090e1d8ca5d8a8105123fbca8b833b002a2ae42e7899695731d8c33b8019094e555c6f98e371ca20c94715428982820a24a5d86d90c2a1d743fb8235046e19c43358779090e2ae42e7893916ee0e045474ab98c2a1fdc3ae876309a2132c28b868f19ea0d4a540ca811fde545c00a8c0895032ae45404b1f8d1628fa4cbc541132e48ea144d4bb0db21fdc3ae8235046e006430a84990ec6414407585410512102c58f86f506a6351461f8812963f00640759051046a1b6430a875d09321d8c3fb892720421a3c571c51709910a261448a8095a307fc8da4077821a01da0a0c1410abe47c45434acb9556132c36e907f1a02006c9a44ac58d16482205bc0b709452aaea038e3320fe31e24e6d025085505a62e4934a8293103c6389472817f08bc05f414182922b2c0a08019158a12020a4cacb139a05a40a481411a862aac8304acb939a05a40a4814107fe103420583b9894e350c49c906120fe3b9470c856f07712ad665c83f4939b27340a0801909022ad4562cf1105d624543df9052956b05046a189cd02d2052490184cb15573a141d28cda939b05a4205840d05ca05240a0801920fe08ec4e64a31aa662aac1c78ae293fb2c0c0638a4a939b2a3c5da8bb9175e293c4dbc0810fca1e222c0c21f28e10ee649a80b7193108ee36e86b9099608ec05d8d0c847712043e18019126a018c6028d0f044905a60b481410902006478882eb0f7e08ec1708de3122908ee0b482eb003205047888d43280e0524169823b0772400c7428697017a46040e08fd3094651c42d984fb043e520c3a88d968773300c9018c7b09a108eea0387c3003208ec1c48265090218541dc92128477300c11d92028773114422690031d0a1a5c05e91cf0b020ee4a828053224e14541a845818f96273211dcad1099505a60a08d4302920b943fe840f23c208ec10e821f06de30c40b48d2b280e41fc36e8311123216042418ef11a5d16061de906109962e342c080190d962c1c5da898d177226445dd8b85149e275c69941698ffa0b942408d3f0a7e05a238cc965240e50ca0f5c16503ca018c0164149828200640f587bf0ffa0bac24087192426413c13d8347009e316c19d85ff02920b823a8c4fd26a91c660a081eb09021ff417587bf0f7a24541c491f11bc6473c1b782e11d0a065c69d92c4841f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b04303805700320c6c28c85130a9e155428d8a7b16562ff453b8fbe844b239421a8225012209fa638c30118e129ee0d492d110e10896281851b11ca06a42aa85130122022c28c8259024208d41128c89102a0d4c6488a7b0059322600c80970636025c0cf801918bf2cac5314c0b86aa4e72472cc0b00a22394622c0190aa6155460bc6811951302e12c8c830367146c0d94bb1846a08925d2c2351df92d3ea268da2968308d465b4b3f9796305c5da477d81723fa22bdd2851d0a0b043be857a94c72ff44efcfc71f723c8c4878ecc90df21bc09549238cce198c62f486f82060baa2d2c1d90b491b065d88bb9173e2edc4528bae863718d418d431d820a1b020a3c147063913f65fb866713be2d0218ec2752106096427e892310dd0c6e33e80cc83930c6c779831d1ded05760e4815c88fb2e7c5d2858d1759092e125847d048a298a59dc929280d2b362d9820c88fb092c23e8acc839b07346124991a07203aa4c6cbbb160e293c4c68991170a477c5da418983122c1a3d4d05702361ea45a74b338aea127a573cb0f17ae0f345c349b99f023f0c7e08f7313723d8a0fcc0eb03f22b724efcbd50b162f3a4d7c9df0b2626ba23ec24d19111006200847c94ef2b9c5b443b381d601341d949d3920215f20c4cb7717662ee40c48bb08f5303dc07e8a508b6b29dc2da432186421ea24d7c9df0b0e3112190c9d3135e161c6054137864204dc5998b3f0b1a2cea655c5b32905304e1528f2295772aec6094ca9993239341558e0699330abc1548f2282df05bc72a82ab1c15325e2408a7f00a9286631b8d5493af28644e545fd895e17f2190c9d7064114de1ff85368d230f6c6a542dd8d220b724fdc0bb13f532061298c9698f71fa48ec4c7984e2338a59ec271167931ce1298d9c9133175c44c4447882a111a0e2c7cd038931c612c8dd897bf09c46d540078c5a001a05ac0b517bd1f4625a8d2089bb1f4426e4c0d8d5a1abc41e4aa7954e3032636c6c908a3114422b4c3f96de30fc54e4c5b91e217d2623c30318e20dbc42c893688a311444174c4196de2bf42cb8b68987f0e445ee4177954e08da0b2c17702ca00b260ccd712849076e0ed8e208deb04f437a4581844e160237ad37b0dea0c1a60bc58f161d303609a823698133c5460d4c03a85e2d7216ec2dd27fd2e6e16d82f08e97182c3a5942c972300f48894b7daaf60cac1978ef6965b3c847e18e932a963eda58ecf27182a3e6a58ccccb1f2d297e1ca838314bd2c5e64883068643518c1904ae7962e161c2ca8b188d8b3ff427086c508b5133e03484ce95cb08a450f84e09557400c53f8aaa95c721d47fe441b826238aa0edc1db0835262e11484e51a4d20be4c584e4880310041834457805a262c655406380c6115a199cebf1d9a119c6f94005905e00120f5c1f103d50c86639858f1901076e0ed81dd1cc90c6e190833306363ad2565c7b51eb12ade78684809557138426f810d19ed285e2a58680863b0c7475148df8d66237a4c5c1091315281e7e38f9b08ce39424e6c583264a3bd20facc91111907a60fa81e90449222e370888a937f104c20c8f928deb1bd492e43718dca0dc24c9cd87052d115e2ab854708ad254680c93548f87198c36847a9935e3032352c1c30af91a5606381168c4300f4737460fa4b63f6c60d45838c1e3d0479383371d4515160b690c0880b1a4c83543c595ce31041cc83c4876707c456e423b939a1a8a0b7c2a9055e3cb209ac695076604d444641418d1228fa02ac1410aaa01520b5c6d90931059e3f8816e828301540a0816d00aa05041288fff02d624b402a814102ce1014860845f19d206343fe8aaa82d701540a0825102ce101486090d302d6081c0c686150476484a0b5c58500aa05042a2840519d243040c681670c4214542c18993078205acab2952d0eaa344a0b5c14100aa09442a2816b1ffe37a2310c45f0ff62aaa2c1c14104060154202825121a643040c681670c2a2b8c11dc04f11ba02cc674845f047638ca2a2c3e3211d0c660b6899282830c640a08055211e151447986d6839b48f435281cd0b05151687391ad0e963f84aaa431982820bac3f88167234d08ee8698a1329f22baa0a0c16700aa101411d85490ff6050211dc40504760c640b38055003215143108a2521ce484c6238e1d216a27f425c87c3072a295a2a2c40504760c640b380550032423c2a29213188e38748208dc3097255543d487c3810a031c71e8e390eaa2c4a3d4ca570706291a310cbbb160e2ed48eb8b90880b059c02a86210809151685b90e72aaa283c909423b8632059c02a823b0ab21514202d4ab2426423c820955517560e0c5ba423b82ce0c6411a80551a8646b411d8a2508be1ff4565423b80aa059c6a191ad063208ec2a987a88477132c241805504b61ff4172907f04762e9c5a58ba1160a285c5d643ad868e0fd218cc01901d60c640b384c9016653bc909431980aa0c640b387c3009a00645ff9233015a301a18cc01906324de402a8a13098a53e42a984050032059c98580551a8646b41d687a8880b01540b38ce900320c6498584c5142653e42a98d43235a0f0406087fd1556153c2e385af165a0e0c58e8c191b52305a1d6cd851c650c6602a81671a8646b48478a24846308c419883191d6508c675e83171ed9088e7828a3c82d7094430a8ab682cf) (ReplayFast.packedGroup 6 0x52ec26885850a9a1bc2448c08b00322242378c08b00321bc4448ca9715324aec53846f180321bc45d38b05175a1dec5c146f18de223944488b5325762bea472cb0f17962f5c53e919291230e745ed877b16211bc65a38b87073a2e22127c2cb008e04842728019287218cc7d0823324b604a4127835706a61bc4448424f8242139400c94390c660b2c023808b1f42093a165c08b013e048427287d50252174404581251abe13440338019287218cc7d0823324b654a428b82cb049f2cac7b54247849e30e41238ade849f093c5ca48e39f323e342578f9491bb12d451548719fca045a433c2d115b24862430c015003a02722cccb2f02ea2c9a29ac5350abd04ee045813a8b1b26e477a832084171f9443041e98a2e146c26841758b321634594416384a6082c0b1817503d105467158f7508ce3dba001c151000521863f48bd8887318d421c4829a7122a32408c25310212056289848090234654102418b9d2a3c8c0c58fc48f7339447e384651f591e86587917d160517f613386410bf91e06a0b8b988efb165459f431ba85e0c6c60147398d8e2a0411b46f3a5322e72100c26b0bf907a61008c1d03d11bc61eb82ea8d830da470091b68d4f3394170445b8c9e116a1fbcacf1e0502e605d80b907ed062e0c58fb08ccf3d2430745c39c960ab47904569a7c20d5a27eccd51e1511a669e901087632dfc1c18bdc875f393c153cd351e49096672782af1f89095e71682a31e8506260c48bb4845b02ec25041bd8ec61a0205cc5790945024605c8c91076231ba045c091046a04840458ae90c2a06f2044c06101110246045809101ae03740b6861512410246045816d1b25022e04581250121083e3de87c51a9e47d2048c55500322784048808b02e609ec65441f5a1ce46b43de86f1045a103a048c09104b23ffa048c08b024a02420e6c4631d8506ce31386a7204a406a0c6c84d1c91058612b8468812f1c744c340918122009404581b304b200642a185530a9e155404b817319b2284c67490d325f251343408161009e130413f88dd06a217fc30180b1265e0c3c9b181cc82c3513497c8cad16360d341ab830f041e1cac94294bf026e1b145758e3312363f0204bc1611b3e02440b085550aa606cc00c8681012e154c5af851d16f90586045827b0aaa154c0488025011606cc12c801919d61a0466c90d3012e24b485e82e31236328c78040918116049404883ff031a05840b9808b0366096400c85530a9e15540d385170a3a204c820868103ea0ffc171840d1562302c0e783db075e170c6e882a6812306340b98090831b022c09285550aa643b48698259031a0ffc04581b3003215a41f282e309fa09bc0278cd90d02328c13f85ff273638cc48d8e1c8ad3022c13d84fd8aaa154c0c680190d02434c1ff825905c6328c909418d81160494048808b04b2006487690d3031a3114137804f11ba02c427e827f0bfe3c7480444fd8f8e017c55141f580321a0404bce331fb6484a048c5551259022604480371021022e04b8025011608bc07f810110c20484876408b9dce025c01281a90ad2100c43884fd23fa154c2a180190aaa1a04048808b137606bc2a781b304b207d46ae835118e2132c8308c2518a225348888f8283eb3b9c04b856904b2284427e854f195a4eec0fa456989fa154c7738091012e009404589bb035e08d4574856916361e041a645699aba34dc1a886030f0113f62a985431dce13f42b484030122217c04b8025011626ec0d785550366096400c8667081e0b8c3de8e8f236e46a43058c748ccf0bac92d86670b06145426889390d81199e3408bfd18063e0a27ecee70122217c00c85550aa61a0404b8025011626ec0d481af0a9e06cc0cf823510e224b417184fd0a2a14042c18a6282e3265c5d6409782e2025c09081bf846a2ba20b8c097046a364c0b88161180e18540df415d924631820a3c33125c1025e2a7815d02e6150c00c9195012e15540a3833b069209bc048808b036609fc2ff86012596199c50f8ae520c21b02333c543012e024413f85ff2596180400c868104de022c0d9819f094e132c4c58af50cce3dd47cb8fc7064a3b32333c2a50cce3cfc7aa8ead0dbe3d32333d3ad1e8e4cfc37983251e9905768ca9055028f05740a3919511e607d22e7cbf70aeb199c86141f58032025c1138555062208ac11481b30e72185443881f482bb465430a815d07e6465404b8019145a15548ca85750366173c3d181af012e067c00c850118bd173e49c8b61071e2ee22bad195036648141f9861502b9051e2ba8147232907d634081370b9e24e46288f44828f0244045822b0452089c12c82eb058a07840ae88711866326c39587b9028e050c3d08c110efa278c1b181f4828f05cc2a181b30f72051c29347398366134426585150176205447187b88aeb46541f582eb02ba0b140f044fd927213445b08bb5169a2edc5838bb916ee2e145d986b30fd21ce41e48866886b15bc414431b97020f245814225a3320b8460d9464828b051405d8575140106ce11281b301ae038406e816d04b2154c8068125236106ce12c822503660244045816d0a2618544ca41b382da06cc289934a844b239409288e50242025c1128057086a14640b983112582181c00c831b0a26153c2aa850314f6067c4ef84fd17ee199c596443591ca048411288e5012e)) (q (ReplayFast.packedGroup 6 0x135e522808516bd11ae11f80c723fd10fe5b68a8516d62d7c5a286ab148910f61eb81ce873f0f3c0da439d845207043534375809251ea167c2850dee09c4731421181160bd20dac2cf14e2153c58782cf14e2022c520824d04222c544aa88d310420dd40da82cf14e2022c5208afb01ee2bfc08d8085160a157421f41b5836a2c441cf82e516050dd61678a71011629041268211162a255446c88770bc60dd421e8b130e8e0e743d0443d93760dd61678a71011629041268211162a25544698821036a23945884211836a2c441678a71011629041268211128e1fc41ba839f1606096c20782e515f603dc2018b1327e6234c410889088071fc43e7879b09d50e7e1ca839f16250dd61678a7115fe0dd4479837b16050dd657f837515f906d60da8785073e2c4c1678a710116290412693cd11a623dc4a48945072a1f0c3318b03181e1d5c41488f30d5a1abc313903b0dfa2bf20dac39f16260b3c538808b14822c540da8afd0e020e863318756836b2c542358aff059e29c426b8b0b27da2c043b687e90116290412693cd11b221dc3a7843d04b6407417b8403073e2c4c46988f7119a21948ec87c30cc61d5c4f08afb0f1e2c2408783a1036a3fc226bcb15073e2c4c1678a710116290412693cd11a2242c26b8b050cea1bec37f839f16260b3c538808b148209349e688d311ee2084468888f129225143e18085185a1a7c08b93f5181a00f443d902e89af0b3c491446b873e10fe1c18b12887b0b3c538808b14822c0c1ce8856873f0b3c492439d96060b3c538808b14822c540b0839f1b122c02167c399162624841678b1109ae2c3c21f839d072610f457d443f9482020c26b8b0f087e2c543ef82cf16224e4c46988f710422344447866524161b448b0846b123e03cc34f8b90859f135c00c8a41161e10fc58a87df049217b4469882101020e4c58182e5059d10fe21f8a009037234c10c917489d7324c0ad89aa887f10fc1088947071a0e0457e8aff0056056c649443f94222c1404384d7161e1e14124821112922514588839d141a19949e68afb11a2234c44788b7104223dc1c0846b07262bfc581839916261d1c17185370a8229045868b0b274a045c6078185087e18a425c86ad09d640ea0acc6e302620562355c0f70d66257226bc54d140110f61718b02859f3f7457d421190362c144c58b13059e2c4400c86bd14822c241088a7109ae020c1229057103e22dc9eb853d161508461678b110d7e2bec35e8b09003229044c58b1310362c143558b0f0a922c2c39b843d2b52228445388b7104a14b4108808520ad1aae1678b110d7a2c2400c8a4113162c4c40d8b0506f31f940428788859f262c589881b160a1aac47a88fb11aa0de4520882314e20b3c4528b0b0a924c64587482386f229044c58b130d56206c58288f511f6208c041824512ba415c07b899686f3262c1bc8b129317262c2a68b0e934f19940438e4c9317178c26b89258aaa29c240dc9251316277c0458559161e2c2452080f9049a26e440d8118931729c42a584d7961e262c58984d7162226dc4d38a40936f15444db44d7961e262c58980190d7a154426b498b961e284c58886bd13162c22509c2490d5630b45828a118aa228061cc8b1293c31fa48ad879493bf134c2a58b0f124a277c520837981160e6453842cf96121b2457d80f714e20b3c4ef8b0e859f1b2457d83fd0d7a2c443f186ab0f9a15642a48b051616198416785d70e6e3fec14291ad15fe0dfc1bc8b0315fa27ac4798b010eda2c524efcb090d922bec35e8b110fc609348ec93f2903709344dc90570fca1aac922881b010229c240dc0c110362c1c41489bb872a2c0a4dcc82111a64fca40dc483235d135e0cf8a41161203e412686ab160a020c3c490570fca1f7c40d882116262c5444e88d30e3a50a426b85e7160e03ac25880a11bcd26de00c8b110fd21aac58293930cca45c24d3c2490fd24c6446988210102476482b899795f61b24584498b803226dc52049258aa22c4a491c55314e124862a88b04905320a4588808b148209343f289210bd920a60458829162a23cc1c78afc9243234c410808b14820934472c2e515f603dc448c11b010a154c5824829905229042c987df049a17a446988f70d3e257c36887b50cb22d2437c87c3162642744d58a7107022bfa414c69f0b2620a4520824d078244e43da89249053022c538824900322c4417189a715f51f563f287df17b91bc65b4858716cd14ce04580191cd911de12f85331969005e00b84771aca00642a0868082fb1acc82f80fd20dd005e00c847f1bba022c9cb817d024a357c378906109421a043ae8765046a24e4aa9823724b63d3c8c1801702524bcc2ee8fdf1daa1d8ca96832f09fa3c5c4228883053a28bc7a9891f1e9905de92681768de3006423f817d0d02022c39f82e3176e2a3c5cf8b4d073a15345da42cba0c21cfa0bec01908fe3774045939702fa357c0928d0282fb11fc0be424f9b9e358a0bec2cb008e04940458d5f0242139400c94390c663e84119868128d21f543df925b235650ac094865900f2093ca3a84d502fa1bc463a882907160baa414c54d1052022c54b838d16d120a627284d10b0a1aac92d8891049220a48b781a2905300644148b2b168a0e745b54829811620a45af46f1a8ea0bdc24186ab00be0bfc17583570782) (q (ReplayFast.packedGroup 6 0x11c6035847101391f8e046809c8f671744a7047ab809e03b201ac0351d4600cc70343ffa8860ffa10dc6b30cca090c60741e581ae07943728ab0825f40046e18eaa822b1f8c44f405d8f661eaa018c0a70c52104c34581d503a600c480f823b121a35343ee887b022a3fcc9ad86b30daa23ec10d812f00ba54524e6ce950976144c7df48b38c563b7445949c1867e4c32058c0b1208926ee7d884af1f7e3ec425585131f2d26e680888b3136f211c46b499f81160064932499d8116356a115c2290455027e11a809e932f18a491c41f584b607d209ac7bb0269264631d8a1892a708d44e8409b8096026a4a8c06d2a8d093e211824e927702ec599482f802e02823bec017201507c602680e503e208d44e0413b846a04ea22ec27108b91da61148ee88e2f09c464046f5849a31ea355c275188d1aa67d38e8c84471e7c111423b8c5208ea1ffc3ff20f904d63e381348bf30cc42fc45a387062fb22c6c7e30fba31922bfcf231b5a3c3a29dc94105d500ae56492030056159a27dc51324f510f61f1843c89b3097c1ff808d011634dca7093972152180459244b384a22652228c11b11fa267a01ac035007e37ca08cc24d22be046221fc5c9166d0ede8548352876718dc50243718ac612bc4ce43058c4a3fe447386652069095e2598c28844b12e4314830483d701a404e40cd802e03320b2c04529c9043618a8f7881df254c02a4077836a2cfc3be80ee80df466460d806f0449008628d8517132214740fe941d046a07c40f286150766036c0b289db0a2e07f48fc85dd0a3601542c6823503e2079430a83b301b605944ed804d03d6145c0fe91f90bba05b40bc851d0a36141c4ae80c1099201dc2a88481021a258412b89e30042549c25240218c2a25442bf87c506e200843b442578f8e4d549a4410d846a07c40f2861501b605944ed81fd009a1144636810d18ee24d203bc3b30a36145c264823503e2079430a80db02ca276c02681eb03fa47e42ee816d02f21474283895d00ee095c08685a3032e54f455242578a82185412b928512a213ec2bf89cd0f8a0dc426c4257a69227bc3548e332a7a524c12b40778766146c28b84c90b1a08d40f881e50c2a036c0b289db009a07ac0fe91f90bba05b40bc851d0a0e25742af83d300ee06544b085a30a760edc49d8749139a10fa2c6c23503e2079430a83b301b605944ed804d03d6145c0fe91f90bba146c283895d0a9a152c93d918b0b8a474c3dd87bf26aa20bc2c6952126a116360bc8e3329261c5a1d9c04d01d205b44cb93690166145c30a85071396368c11a83b326da05e40fe851d0a362574a0e86ab23a6163437a836100a91aae28e81fd283a013407480b30a2e185428389cb1b464db411a83b302f22574355853d03361bd42c646ab83fa265c28b816d02f226dc355854d07111aae28e81fd283a0134074816d132e4da405985170c2a141c4e58da302f2146c4ae8b7d06423f047258f9511ba4e04355891a936f54f493d855e932f05b40bc851d0aa207f44ae8b7d01f9264e8d280548fcf1ff41728992821b185411a8221045e02b408681650fcd25764ae92330a2e146c05984c901d5262e69b805492bb05e413d4955832e0da21bbc5ff052d00863d68c3f146e2af41bb8abf16da2ab498e87930041252687195272025251e4a38c2315f1251e1cc83831581251628b85f0926b1dec8f08cbd0f7e24964f182ee8ef70bd417586bf05c1138601e922c89b32d7c5b18a4516b22dac26c8b6489bf4b146728204876f070437a83b685bb137c16e84e082d71d740b5422b844e08ac61b46ef9aea0db20f9c33d03e513ae11a86ee892f177c56941db83b606d222bd25b1a050b1e19d905481fb13ac5b640bf82f20d4a049ced505565592046c5510116225c0468edf1f390236046808b1536022c0468a9d0116023444b82e300323e745438a8315321d841fe86b3151214fc3b68899152502361cc808b1f3a225c76f8bdd0032024c046808b024204a444b83ff05c6249422b8edf0c2a2f641cd823d150e2d5416386b3017e41a44af877a817f022c44b82e3024a2d545438457073624940468093017e2f0407e84970ef7152c5ea44978fba06dc1fc877b05ee44a480e8bc688af54cc0458a87126a225a05fd4d3017d0b1e01182c7032647b443687bd132502fe0168457092e02fca9449358ec22e2a492c125112e04a404680930c2a54cc0da893312470f8c93148978116225a3a5c7a31d550c0e181874a9243423c17748ef804a1c7c56a48e58fca0214928411d85a20474175806d00e2102c61b41f3827a09d40458a1503e6494a15cc02300260ae44f140e7811606b40d380e6914f406c1988c5b110122968548054912301a40258890914301a4448c47b013921de0eb81b490b31a048758054813701ac238809a90af01a467e409f835a027a09dc13b183120a63a38eaa904b07f409d9372813f022c49a409d813a022c04f467d8c6e19f2411c017195d00260048d1c819b539c06647d38242273a091c0451ce61a3409187d2903f53145d647a1a3e229fc45d424b9be6379c7288d531c9d046608c896504951c063de8eb88dff006487586fd8142015237bc77727711aae535808315c11a9e31a8a04840f4b1455082068cf3185442c82f08ceb23bc33c45ed88aa33ca2f1d2af11de5462275c7531f39) (ReplayFast.packedGroup 6 0x14ca080d52f011a005c0248100823b022c0468125002e01a499594e100960406049853281ff032c17180e1011a022c080932b009603fa080c0e101960404092808b09b2351c82a94f70f7e518207fc08b011a4e5c09291a913a2058a065c0ff01c2023400b80cb023a065602b8b08823b032c07f819501c20234092825301160474a708d470f66019c4ec84d52835047606580e10203005c58440cb81fe03840468125002e094c045811303a229f4034932b29c2012c0498ac9294e0c44930809301960aac9ec86651e4a39bc78194f10cea3bb2065c18b01960b4496c40ff832a0384046808b020204748f8855f011a022ca0987bd01fd0476070808d0116490499540cb9ad63a547b280cb1e4504060ca808b01c202343a380ffa4823752070c0ff01c2022c102829124260a1c8548253011604ac641919502020474695921b04fa1fe4a6585ff196a268c2408bea852303fc070825310de0b8c8ca8abc840b0384129886f01fe03841718e8d1906465408e8c0482c71824014411d87c6058c10240ff81c2094c0458019023a0b8c09590871906465407f829113de13541b792c72a4e1ef4014946109424184518429181c204741718ca904a604ac0808c83011642a414891f109aa0dbc3de874d08ee51844d184811f490a468ca825312460bea103c5b326a90476070825310dd038630a808b01ba035c070811d040e1b9449584d50f7a47843f04207823a022c0ca8c4b150d06560458286823b038406b80dd023e1854129808b00322e94372811d032a3fbc618419da7022daa0cac195040607f490993e304f609fc1f183dd0c02081c8044195a96a12b208ec9151a561034a3040e181ae0374070811f0c2a094c0458291270e07f41018ba5023a276c3728195033a1f2c38b8abd0bbe17fc32882e30c1e274c8278aa5122a0d4c1f483dd214e1812148c0d701ba038408f825300320a447f7864d15861c5c0e089690e620d5c58bc6330f831d8c33d47318116006439895b518960b8c3de87c915f2277a398d08115490a46070861504a62c5c58d87c113b607040e181ed12d22c849778731052205bc1ab8583064249ec5914b2181c2094c30a8b1716361f0403a80191c661cc4499c91b04b11f0606b80dd01c2047c045871712660fb42ff865715121f048068e3303262faa58dc4c119512c5e08f8615162e035c06e82530e2e24cc1f68657027212042898dc4962f01d424092ef195127a63c689e8962b208c42c4b13a80e410a104c1c107b20822588c7c72aa63ff2587c04503da236a571c47308f228ac23f805493033fbc1ab47c184a61f044c0835115ca00b23bac2370eea2b8a55fc9db157d0f261e48cec85e30b641784b0b8f5a0fac3bb87a4848306d4120823f14951d662538b090eb22c1c5859565054a2c3673b84b91ea52c2e2538b090eb22c1c5854759809211ec3ac4b0b9e9a0a94ab24b07824a2c1a584cb09053a0aac7a84b0998263b6a582cb05053a0aac73c4b07a06602b405781bf1a512c1673882a51cd12c0e11388b1835222c2386ca8f17721c345274235a6920b8206ac23501a9079611a81e48f6708d43d941f9846a07e2580c2351989125e11a849681cf08d40734825846a2092031c23500c51f4e11a87d2823b08d408e4177846a05da0b1c23502c5116e11a845a812308d40484739846a1ce257fc235162d1ade11a86b6957308d455c4aa7846a2a9a2d4c2350b51088e11a822295fb08d45984add846a2b7209ac23502692bee11a90ac95f308d463a4af5846a3292575c23520452ba611a8ed895cb08d464841fb846a07ea347c2350d1d2b8e11a8ee4816b08d405a4731846a1cc2570c2351b812b4e11a8c10959f08d46684ac3846a31e238bc2350e2d2b0611a8c06957f08d45f74abd846a328a558c2351641197611a865c8e8308d43a049db846a276a4ebc23513ad2ab611a8b3c951308d455848b1846a22c2327c2350c9d1dfe11a877e8c0b08d430248a3846a228a449c2351125223611a888c905708d44154813846a204a374c2350dd1069611a81a48f0f08d43c3475f846a1d7a363c2350d8d177e11a85de8bbb08d42ee45d1846a1742285c2350a15121e11a848684e708d41394139846a04e211bc235046d2a0616c8f4e94fb011c995808d21c1264e89682810022264a53dc06b19f929c62cb8243209241cca424a6b9b3e0d1c2074a63862a0cb475b4a41848a472a387c28f05d51bce0da870f0de528ee90191ad1bd1066611a86d9033128de3588c34945f08d41288ac2824708d40914471809611c2227c49309cd0cde2278ae283670cdc25c878f0365268e22f89a2895323747d984a91f810b7692d955105b928ae35e925b2099287e26194e49433022c00c8949122914ee29d82ee94270b648d24a118e4a5222115c23505a232c4175840b081a08ac85648df87fa237a343c4671f890b3634382cc8ceb18a433a902c941b23a44cb4a018032015433b80a081ab08a40e180d493df4b3c7d549df8c9a40124e8ca7f1d0117e60d085f8939f1fdc8d3490d883204cc5f146eb8dd602140438a3a89bf178426f4469826611a247dd25b05d5081612a82048e173a0c0eb8f7a83671c2c2fd81b2913f023404c41f997c22ac40fc41cd839a37ca385c6270e16443c48f42b78f1e189c345951911ce3fcc42e86e3056d)))) (q (q (ReplayFast.packedGroup 6 0x6b44098615013e07c4036886882c7147428a847f0a321d8c3198a3d117a1bfc2a781930e5e058c188864900321d7c0c490a700321b2c0918d01127250044c6418987821a341ee83d726be24e4268815e82c711fc3b188bd0c66064c39785190dfe153c2828a3d0a8606c49ac84370d760064430851d0a2a088c11c834d061e4a1436d816311b606fc02280f1127213440c442398c661d8c28c93590a2a11fc51e86ff211e1924828893909a228ea111c47f0dfe06c43248835246e429c3af419388fe146431987630dfe4d6421b872b04462534496419186ce20ac01182bb15c903be83c82ee80bb1bb43d1879f0f3609d40c8805d011645ac0778727027e1d3c15988750a0a17b209fcd510abd03be02e81910dda0cfc9cc808d01de2a24093819b027e065c1b295af0566064c27c8d38832700643198763283103be3cf805d00321e6c07786330f0e1f02077c05d011a1e7c3d186ed067e4e643cd80ef068a327c69c864f0a7e064c65a40ef8f461e6c6a8833f0f46017404583db011a34e423684d112721b9a02ec05d03220cfc3768239068a0c341f58015003a03bcaaa8553013903be3d1833f00ba0fac376830d027e1464077893909a24e643cf879b14621d1c26a840b03b108e61ed851901de1e8c2688939067e08e42aa8a2084730f6c28c87a301de24e42688191067e1e7c3cd86ed04ea1b9c38d87cf0fe619e20c8c2db067e4ac41ed87a304721464268819085b71bb419f936727322a2407742398f461e6c6a8419388160faa077c19307b60bd40c9879f04ea03bc15982390d761c52077c05d0f36064c9858d711a861bb419f830b074a09d4319875f06c632ec9ae80ee83271bb419f805d1ae20c32088c4f7052d0176376805d07ce0fa41f08345061a0c24011801d0326111417892ff174a130c08882b306c60bd46a1805502ae31fc091411185b604445cd44458dda01741f483e106120c340c983e7088a0acc1b782d905d5111602e83e10dda0fa418680230612064c1788ba5057609d43938cba85770b4c15d42f180ba0f841a286ed07d21e8c1868015003a09d4259830903260f9c39382f106c60bd486384438a320152178c6ed04ea0acc1b787f305e10176393805c82231af408843ff86c6195414c801d1119017622187f10b961bdc02e93bb256101762e584430fe21bdc1a2958b04ea47d402e83ff0e1e0dba221c2f507ff095485e43878c2a1fca1b3c2d528850cd62e69032815302a446f4031815200c2191c0a9219d0b7e054880c859302a441942b38f3e1e6c11b4291a8622d820eec067248d076616f8afa832b0e1c2aa82b282b3063c517412d94a6022c54b40b18c661ba430d40a9825a02c423980a90c9628f2096cdb7025a0aac688412d815218e4827812c816302c46cc40af815a02bc58040b1815202c4164415390ae1d62058c0b10a3202a2058cd83016253640a98ce6816322ac44480b10522112c05481591b6e4d6428e8cd282b306540a98c8c816322ac4448195194202c44558889089602a469893591b6d04b605481dd19ce148c6dd81d9084636cc1ff81dd19ce32fc054891f110223140ac8d69025a14446d7412d83b232fc48f887b115202a42ea85d709e630ac0968d59138218bc1cd88051a81077605481dd059314146d741dd997e0764a6c88af1102247c6dd41d99b0632fc054851f015214946738db31b76076425d85d50ba6167405488c1115253642868dae82b317542e981dd0f2616820a9c51d015102c623083671af502a60ac80a9197e36ec6df81531b06014426382c91b5e13c445688a9112a23fc2908ce7109a35a405882031a8253b49ae8da4859305640a985091b05054e0ac8dbf1b7602a465f82c91a22122c02185d509e244f498d84a7137222cc6d28ce706460cd40598ad11ab235a40458152859305640548cbf1b7636fc2ea804f0a0236bc27882c92636339c8a78da48593010402785d509e244f4454931b094e23fc6d2884d016641146b441599b7e36ec31380a9197e36cc0ac8d83096a166c4628881205e279c80d80371a22339c650812512b905666d98dbb1b7e02a465f82c919ce05642ea84430c7634444dc85031b5d056625384c302b1110e80692bf08f636dc80685d50bae3284281846d1b5e222c6cc42c9815232fc0288db31b7636fc3c685d50ba6143c6d7932909e2129c25788ad1b4a230c0598be50b3d05662448da4815336fc6dd84771b5e12c46d9878d088a360c22182c91a221e342228d832a2602a46d2878d0976174c2d288c511d6250c6a080bd0d2e231c48281d90072189c7cf81590bf6356484c8dd71ad1034e0ec88d70672034a164c4771b5e12b446488c5118e211c4758905206e0b244a189e9062235a46a089f31ab112c66df8dbb08ee122e2808dae88ef11dc6c1848b0a2636ca245c4bb265111de01e84b92279112e2ec85d7089502a605485d90baa12c42458476895b12ec2cd44778baa174c25894da888b17542e99109096e3b8a221c50f19cd0ffe65f8db3096e360a1b3d03d08850a462308442840b00f43148d04832b17642eb806108c611120b1cadb1ade08da08ec36700a90406552951f071103fe5868f4c81c30af41ff88930c1218440c78d068197038400b808d01960b8ca9780ff023a0654171952f011a04941298101013a01ac2e889d920c2) (ReplayFast.packedGroup 6 0x1e345e88ff70ac63b1a019d00d0c06180402b8051246a1eb44f683e10b8a0fa41f383c103ee034c82e822f09ce2be499d80330de2057a019c2911f5d000680685ff0a06144c28d851900ae4afc0288fe7000248d43d680eb270e51349ae921d0afa2a240198b2b14ee05ba019c01907ca402414c8361076d00069ae900d0c0e140c2898051169e0144084900d0c3a140c289851b0a32015c95f800d0002026c0198e5300fa396401f8e0a8067026c0528033055a3a92019c09b1fce0ab401940a593762e7a019c0331e523cc47968f1b1dde3bac789841902661b8432080ab04d6263a000c109201a187428185130a36146402b92bf00a200344fa8fe7000201f40528e0b1c1a38447028dfd1c06190410040a5807e39647238e5d1c5202ac2578563060a123a01fc03f0dc20ce40528e551c8a088c6dc40a586721b847cf89b7120d01f67688ded1bea37c46fb85fd1bdd00067f380ed014a15fc3dc800100fa3b047628eb10f1a0dc203ec4651d99000620c81330672099c0198279107e2114401882d00fa0002084c057257e042472d82ab1c1d042695f8057054d034e57081f715b9026e04d85990b22163c62a409b989a05d462e400d88da146402b800d0a3610e406980510a26403430e8459013617fc9cd81090961026e04d80d2896312c425d8efb1f120ab471844bb89763b4c75482ad1bf112ee25d8f2f15de383a25dc03f19be3f2c1568e568963397c79a82ad1f99116600685031f75034e2898503001a3eec2368057001a034c2588439233238d2069c46d0872003402b84711e4a034c74e82ad1bd5034e28c800d01a611b428d852908e2015c21c8f251a6a37e472f833902661b8441389d481a7003423680571e5e10e41558fca801b11c423680570a32034c793851301a611b402b8f2108da003480685ff273601440848503001a034c25d846d201a187428d8057006a3a8c66f8ef682134e1c4eb8a8908b203a40758109174912ee23680571e3d034e236800d0872144c28d85030a32034a259ce87120e211c84d88d71be9034e06982ab1f71034e0698fc7055e3942069c05701a61e3425984b5855237ca259cff7242607449ae897c81a712cc7df400d8872144c28d850308da015c28c84b501a605bc00684b7896e3a52006cddf0976189c370878d09863c8c7518a7509ba53c42638edb1e32190c00644dd8bc63bb2263c0bd0af63632261c78d143a37cc1568ecc89773c9c7e382ad1ca1034e28985031f6e146423680570a06146c25a8e911d923c7c0698fbc896b11b402b8439096a273425d84b79cde0ab46f344b588da015c21c89cd0a26170a259c2ad1c95094e129899489634b042ff92ca813711b480685ff2596150c092809a887311b431a864b087219fc008854125410436197810c86f7297c1bd44ada152342224cc8ff120e3fcc42382791e322424776448b80a2287a23bc47908ed12267c2878d1f010ef61de8f4a88ef41442448615019a18d48068051186227fc28d864d21d61a9c1ab865d12a239cc23b80db03ee2b0a23bc64d261611da244c0cd0c6a006482786a7186111de14b902914cd1186575829888b72abc34f8ab288a30934228437b94ca0dec530444b9cca3afc25c8ece888b40b44a7935a813301241758d3f2166248404c420984aa08221c5c64b0b810d1e4769459157d0b2e3258787089e429a0f7c03d006e010c6f041e783264d4c6f64101820232f405f81e720aa0a0402a83630712486c5fa41e782020d040f389f9017e07bc6a1836e83df04041a180bf06c62fd465e87e083cf04041808343197a02fc027904f05d6180435f810b258a0b841b18bf50fc1040608081798032257413d84c106a104062c08cbd020205e45c6835082d33f043c78fc281ab006433986350df902fe05f86db01aa51843f040d5817e1b6436d80dd07122b3c695825507164784172816917d2193435b88bb03de079c06a91d31986157a0b4c0bf071234ac8f881690efa09d623c805482d300642af80a109f6015205fc6db0db219ac22280190c2a126433880bf0cee40040b48275014230c20b4c2e5032902fe06e80190db61b6433884450c2a19ac11b87792976112c05f81690ec60b2c1b083512a2e0d3a165c6db0db2111430a82372976112c05f9347124e1a4c50890512152132c1654169a8ea135439c822f0ef502fe22594bb0c2a19ac33886d90db6111411b877901ba0bac05f947509aa1ce449b40bf8cee112ca5d86150cd619c436c86db088a08dc3bc80dd08b602fc828834704fe33fc854801302d23a6c165445b8456254417586db29f228ac3478d7300dd02fe3b180bf045619ac4a894bb05d60b1418880190cee02841b08ba52aae4cf2225d4bb050d111636c87c5090910de1b383ab8e023aaa1b3c61515a90d764778c0081bb567406e83e9032907b64148aa481bb509c1ae40d783da037406b86e515110d762e5835d2b3a0e221b2c01100364204495434582b61212185c3e52145069605681a482ef400c03780bd02ee3a141d584dc85171914145430997a645f45cc42f1981e45f461d42db803625aa15dc87127e50ace0508123211d09d614a86a91a3508e61468e128447190472041f18f8a1d1422d41dda6d20774923806503e106b611b877915d1069e728878d1c9d064e1968cf8831312a4471406d834e)) (q (ReplayFast.packedGroup 6 0xdf40da43098aaa0e3c5ec420b866e3652104c209173215541ca8bd884130f041048b6b11e62f6c5e9909d17b2082c0458a551352269493a83090e7a2e243b0838316f50c260458a5517a616745e283c1213a2f64105855324ea233445c88d1116e08245b588f317b61cdc0dc81b5106a2f342c4821509da0c24a4190cb018201e415d4309836a2f6c5e9820b17b229542ce8bc50b92144c28a8bb70d022c6493a88d11216296c3c784b925223b446c782ba84130f0412d81b9011642f42078bdb0f760f541e581b517122474104925d0b92322c28a8582837305b40b981b516d60c2412d81b907820f5485e8bda83730c240b98b6b02da06d40a58bd30aaa141c28e8517041606e45e69285171217ac2448bda861305cc0b68b6b17320e7c184459f92fe1a522cec59d0a862a622cec5410b330e645ec4385870a2dea1bfc2f705fe49fc5c4437d935226945b591df07ae2e22113cb99073e2dac770878117320dfc113821115320e5c1be8bd92b062dea1bfcb9927aa2dec1be837f0b31166e2aa8bd88b332f642aa8a988b233c947378eed1e423c9c9ad8feb128508c6086939083fb07f4118458fa4d22ee22c0d0a304c61ffc0bbc17724b515f68548055192e15ce67d8fee891f098c3ff848f0be112be94b84010a1d123e2de85a70b7e123c91180190ede47ca247d52f04c61ffc2f885bd0b4e428c131854f0a9a13ec02a848f07ae3e72247caeb0fcd0a06140905505f6015210bc21724f912263fa835487bb1c74821815b16250c7e15b80190d023f1215bc08b20d200644cf839924d105e62448f86820312bc24740db863e0ada069c61115b61a3a056d0dd0e75028e00c804f01b603a405680b326da272c828827b0e26028cadb8615280e52cc0bc87fb25de413c175877b0bfe0a640ac8d2907ba066c069810087bb2adc2af4179803209ec05190512b6e3c4206dd05104f61c4c1ee904f0c0617fc00c895d04f605e4260835121521afc05180db2b6e41440278d43280e15cc02a8ad9296615ec663830e8af70d944364573a09e1804854804f0ae609442a988db14f62c3c0e187688ae7013c156836512290f76051827b2b6e0baa0bcd2ef02f107de3f68c4882f309ec051833b07ba07dc101804f003239cc06d95b720a2413c17585ff0c021afc160817913c60bac6a19407099230f43338751094905e616b89db1559028e0278019261603945ff80ad01460b9482790a906ee01540df8438814741440bc804f00322ffc051857315461eec7884573803241443f88f1082f309ec8288179123224f20bcc04f00320394056930b17fe028c13d905102f2413c175877b0bfe1afc14c82ff0bb61bcc84882650362158e7c182af1c590cd619a924e885f1f442fd842e80db022c03643ff8f7a0ffa236c21f1605089601e822481731a3c05c4439824a4282127c24f087106f623f81bc88bb19dc236405d80ba244216dc01105b502461148090875f00641d7407380e61172290d5231291147e37f86808a2309344bb44039306100a287c18f0d81039e02680e6824704940914091843a0242286c389122a0bfc1b4440188020d8c03e45099d460aac76644f9a7b64cfc9d682ab27623e5a176cac705da2bb227bca4f16ee2d345d78085047e1d0c8e187a889e7031c52b44f18b2651b2273c7df2891137657b8ad6899f28d452e44c7a72e1772261d097056112eeaae8dfe89671544901420d995205bc61841db841a076a258ccb328e912b63e28c9d06da0cf42d444958ffe098c4a2447d8cda16aa236c0170e0502c636c80b088b31164021803b1d0511663108f02864305841fa83208873373c73580391d3d106628a93e287530f9c1d44405a34a33dc36e43e195be0e4c61c43b98e8e24aa1d7c6bf0d7a4fba167cb990032292a0f8c7ef233207c416794ca8753009459d909e86e3022c490432188f642a4066804b013a01a47ab430d9f060aac77b4305892a288a0dec16303790b2e153808b29a904263258108857318dc8a042ad913e0272153c04921a201a43f1401f8022007c00e944d14290a46242952684d7010caa740c7818e06d2117c6d111fa1a52111c02305720c32100c08b122907f619583291da107b699d835316d906b6a8682ea82eb0074533416f8c6a5442084c473273503b632382ca81572d145b48a452a762daa052c7870cfd01de3b2875d0359014625195530ae615ec803403383da0e22000c1750a320424854807703fa2cac10192bf000200cc028801901160ebc0b7854b04020f041f183e901550146028936d0066000428c8109215201dc0fe8b2b0406034c95f85030aa6152c29f80a5157203b4100c0dd0641042628c810902eb42a495f847b024a133c5844109895a146c8548b7d257e000401985130a96140c05287ad064103b611783e306a60d843bd40aba11645f44d740a59d963edc7258fbf07723f0a03bd0a900ed026e23d80ae80fb08dc1d4882a80ef03ac09280770a96000203bc51300664afc03b816e8067144c00680330a064d5435287c700fa1012019c051291a51349ae85031b4500060068513201a140c300800100661a949aa80b309421f1c03ed4f7091500ce28992bf0066015c0b7403f9f023edc7908fc30dc212ca019d00d0c02417400685190a36144c28180010066042402b92bf03a211f44fa857f0f72) (q (ReplayFast.packedGroup 6 0x1f1436c82730032185415b805700aa24e428f8b1510c23f7c8d6877113ee2cac2d181ec80af117c0668057041909ce3f8863302b61e6c05241fd83fa058e0b1844282b718540ad827283fb261c22f836729861c043d687f10f4e25bc00c851300aa1a3443080a11046128c84791ad20c21dc40fe835119c10c264ac9172860f0f7c4b942b78c161844301874111790a561269393103631a2127c7df0b2624ba124c7b10f6a1b5211ac5031e3d058618d877702c1052685480250c6a146c24283570b0608d40a48555099e0654a9e84bb1afe10840c14235a152146c1ab8f5d18621a9c883829505ca155455241498c6a3d7401283670ee60bd4353814881631b6c05842298b96050c38e8a0b0f59050e30a85cb07b904e6114821d0272050c1a841a7834e392a116d0eb1d1a1fdc18183870f9d089e55a83f0838b071465d8ada842703e4358845084231df423f8a2c8383084445141bb8022006c146892a815f02bc62c41a98d621fa4922414181de02ec17a814101de23ea0a0ce331a86117c05d80a1036203bc0a088db037e516c4e782d7235a28920a0c1bb1c6602ec05780ef08be02840d481c1045a0bb436581af275a4f6c196824f1a4a0aac0a08fb083830bb46a186b90a1653ac36e81c114421fec6c4815fa6d6057a0ddce330d96117c05d80a1035e4eb40d493db065a02bc127868d094e34343428a3f1a4906a67198d5d017603bc17a81a9267e02ec22f8e33014206c402488db05961a3407780af0e26350c8d681bb0d7a1ae468681c185da37a20ddc0ef08be38cc05d80a10596350c8d6837b009206bc9d68079290e1b7449e87d90ff6307c3c48d2504262bb43c78c43072a31f20d4d0551c6503be05d8e3308be02840d793ad035203bc1968331213a4f6c6e1933e8353117c05780bb1c6602840d793ad0382084c576908f059606c420787bd235a1efc024809d00ca139484e81a910c21a342ba8e952aca075c0da81bb216d07069ed80af01260aac66b8f9681df0cb41988329062e4f6c99f8aed1e8e039631c805c815f089c22f80bb1c662794057804501ca09240d8886110ae2c3c46d84c90382070c74282ef021603bc11a424988be38cc05d80a083bb06bc0ee42278146117c71988571611084e05d8e3308be012416580a11a920b1c0d481b11a6e415434688610246027446d933f06d23d1c692860100ca2a843bd88f3081a0f5c1f18213234e41fc68682ed09ee06d2109c2ef01de278c68693e305da163c1928b188317205c1ab40bb9c66049422f82270492084c0c584a70996134415b80bb0252022c30a8b0923064e5c2638a810ada181427c40bb817627ec2b793490c0a145c27c42b79c6604940c584d10996117c00c82270252022c15387b309b202ec2b7930f269240220c5ce3308be089c1248125042604a404582b703160a9c02487b307720bb42b382f785c614ca176c939086a41820c5ce33024a024c15b8e33044e092409282130116062c250945f0d26181427c8a7d1611062e0458a8f27b638cc092811305560e340c542b79c66117c04593968493153412442279c660494a7b8a81161238cc1138d5d27c5092671981250426487479582490032163c69242499e56022c83189392aca14543aa933e847b022c3f042278426022c719845f054e012410b921d29c2375403389550f7a0b1c8b595b50b7e14341764213811638cc22f855f04260a9ca7091f1122a019c0dc8edf044e30843e694f709b20adc6924227803224e42688c51063d084e109821781162a1a109d3db0116117c2af8019022638cc8f8821319e6066c93783d315021f4c0c9893909a253dc49d8c510315084618383af15fd082653f8a2a840f143c94b41bb80920bbc0858d370c02282412a8029126a1784962418399522814618413f8116060c393872b0a0a14548fa805d027e0b8c93d81b91b92157a09fc1830a2a1f14395808b06e61d3c4e2813e83074874380808b0306157a0dcc08b1a55060e3a7808b122a022c1f28d2a812f1b6c3b290e2804f06e454c8599004e025c0c18a5503722a6411e8bb70aa22ea404186951042234c2a68a2917a5060e0dc8a990b32025c5db802703062f4c2ca81b9153208f42f388cd10ca074410b87f918960b8c1848b6b07021c941f28b7b17b60dfcac0418383060822013c1b5004e0cdc5ec402783722a6401383971731009e0da80272a5e2f4a013c1b9044e06e454c838503722a6404b8bb708220e5c5cc859d178a23441c88b6b116e4f3c21d88cd1172164c12481850ec251845c487bf07f2081c5e685e5221606ec5df8483004e0b7a103c59d178a06e454c8097176e1044468839116d60e5c5cc94610f7622dc47084e9040d025e04b818383720e6454c409783062f6c5ec82f706122dac1f2809683072f6419b81b505ee06e454c821117a6129c3ef90490b2e2334467886520e2240c1be83c9079a1db493f899b0306475481886e30e123324816437d83722a645c4830916d61d841c08b7a866f0bdca5d8b6b061306e41c68a9885ef2e640dc8e08844f03745ed42179732089c877421183722a649118b99072e08262a68bd88373153c2cd821106122dac4798bdb04b608240dc808b14aa2f4c12693f3119a234c4328821066e103c3de838316f6063caaa876106da01e45c482f7042e046a19bcb6b07c6) (ReplayFast.packedGroup 6 0xf0443b878f1d7e2964a8b816682eb0cac1948f9b21123afa0b1c081153a02142a98bac82c30a3c180849a8137026c92741498116267c5474015a0023f7c0128fe30c6e4144a8b8fef06a2549c3e48f390cf60054324814902c20bbcada919519061eec1de41618d560b8418782212b621a0a0a4c637004a3fbc009838b2152549ca8b905121460b0416e891d0d2205245b98c9503b505260128da0826b38b46f988771bcd00963fc805d004a103c10f82210aa20524172816120020ecc77f8fa106a2135417081350f0d05860a4909d0aa2312c172882f2a7a428c012805d06ae160c2678b5f004e06d45228b69150a1fa414a84bb03ae45820a4c7f9081e087c012805d02921354a8f87470c9a0a5c008801d1fda26040cc4149a13a15444178c4b029204ee746805505dd00c675d8af11ef63e142db8d671c5a3d6c73f803107dd04de5338aa705c10096a8b805d027652ec8518311029242743a9802502c60584500835d0ce219dc33582e5045a1de405c8507195a04dc5964163989600820b0c05d02c2145c3d6416180ba312c0a4909d0a2e24e42688a8f149e2eec1088081034d04ee84e953d02762df40a48517127213445b041498c6a312c02e80cd08f227fc0a4411d88b62a3a08cc24b1c9103a6a6182be81a7006c00982ac81630c447ce40ad951e0e341c08bec80bb14140b084730a3202b402e85150992134416e8960815b18543b180ad0c16184405887c8815b06f430a87630c6603a43978163069202b430d864d186102b6319876301d2058c0b0854b0aa614fc239851500ba146426880c1099206f405686150c120c14a93869300aa1b6c3af895101a604745d2930b052e0b9451c8af303ee0f1407c811882c71d8c0b0853f0a2a017428c84c9037a058c0ba952700aa1a4c36d875f06c6034a0bac51500ba146426881630c661d8c074872f02c211cc26480b30a3a02b430a861b08fa193432382ef24b61aac17084a5087e35c44da416381d218cc3b1872f0a2a017428c84d10a3a41441a641618a32058a074c51500ba1464268872b099202cc0de80ad0ec618cc0b184730a7e154c0b080e90c9a438c4a8820f15b604745d2930b052e0b941c44163837a1d8c319885882c3145402e851909a2132405981bd015a1d8c319847301d2192413a906481d3185407489290ebd03a6a0c952705de0bd492d8537094902b600c80170ec618cc87180ad209e30c2056c01900ba1d8c9638cdc80bb01743b1868100ba28f4326816280bb1454056805d08f2141449c817508f201740b08939015a1d8c239818901d602cc4ec80e9038a0134abf41c5a2423c1c82d417588e611e417580eb24b6062405989d91201058605681610c2a24a423c805d127205d490a876301d60fa42a9838882eb0ea4075416180ba11e43b1863302c21fd458b9419127219240c4853701662ba20b0c0ad00ba11cc23c87632a4e24e4179925b20d606220a1cfd51c9d03566678e4e815b006402e847f08e611e43b1863321c65064a93851529ee24e483590670952413c7d1405d80ba41448448dc30159017602e847f0ec618cc57190e3186101763b1847f08be18cc02e8025028603540b086290a3a00d4215887f11d230c432690e301621b2c34286a282c3035423f84791c6e056e1548f0281ab017406a414380ba11fc72782a91e4a03568289089015b14540ed405d9b861d8c23f863300ba30c414290e30aa62a3c901839905ca319c0aa8be680bb370c23f848318621d8c319805d04e21934871822b016218440e289df05ca154c259405788be015c32680ad0c2a0c248b986b902b502b602b864d08be156c4a880ad043e3c74aac819b22ce157a056c0570032035405687f101d6117c8758635028628ac84686170535050e4d085c7208e1e92056c05708be43ac31a9205015902e68d28209003615b2056c05708be02b45d881430e021eb405c8be904b6098c61040b98f5a1fc438087a700ae117c87586350db2035405680b902c228ac6cd877520c1058622f90eb0c6a18dc00c94c716221a340ba85b71e6e05820baca4f2222021425d414380ae117c87586350db2102c0a18ad31272366a0a1c05701aa117c87586d9015a02e420583eb003218dc1ff90dd06a617bc560826481731fc43bb873b060e25cc11583bf06c605d420040ad80ae117c87586350db2530c05c8691015a4bcc6d840b9843a1fc402b845f21d618d436c94c301aa006467280b922ce050a05cc2091456400c30791990e9e02e20a1c2ed036a293c5d78bb9176a08fc07c88e481ab015c326801908be050c2e294c321d645cc4a8863503da035405f8251176207f4aad8fd11556293c5d78bb906f22ed20fec4a71fa241820f6c64d2ab202fa06acba515fa1eb2052c5c5250203aa02bc0570032117c052868d037a048c19a87ac814b015c36c8615068a4144106805480af185436c83450032117c02b863500aa218406a86d903fa09cc30a82b70fe202941aa854309fd029602b863500aa208c22f86d903fa09cc29380570c6a015422f86d9003207f413994c3240a1a34052830707ca0b0417590071b61029636c81fd15a6015c31a80d508be1b6430a82b70bfe01540d8801908be218405295af0329029687385b080af07f43f8845f014a1e7402b84d121520334618405788be07f43f880a50f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x18422f93dd0282099c04594f480c309b474c8273012e4f7c74a8251006a018415290551cee3a5c87c82cb054e02340d58e650dbe1cb473e878f067639fa0d5ca0f236e06ac3de8d4314d60bd2139c3110662367c732426d806a025c74a862304a2422490d8e650622445c2828e9084cf025c01a842308be4f74067c3750281025e7ef8de704da15cc13688671cf6017474c82671d2200d4a8b8e650c9a010431b826f058a0b6413f8011012e4a8c2758e890c36118c34280cf0bf221ec005950e84db39dc31b82a31a6e379a133d5171cca0cc401a862d04a2202c88b875308be0ae46e5426580ba3a54130c2ab1cdd0946128819f0efa3a54128819f055639bc15382a51ced09466f38251055239ba128cde703423994a8b80608497145c7324247884600d2110c6af204d087e3c48c56843b0c44595823116fa04f4200406180c23a52106c25115622bd20fec29d1c3d07ce01a842300f236f20efc423210a18a4311805d1f89076e01e932c80c741840318c2f03b645f462741db81162a3c617854d2755018e830806303b600641088c830cb2022c123801907c2159c90182f109aa45f45558a371875076e1308019042221ba031c06317e107563438e4e80c74184031853d09c5018e130814100c6050422a808b1435018e2a3806324da46520e9cacb169107162938541210506f6a3a8520831b13f402e8d6a8107020c14a41698c7e05a20c0c61f1e4900d601a81758a3600b20b7ce4f091a38b201ac02d215200d205acdf3055e3b32030c2af1bcd00d601680350096228401680b5006b00d4162802d186232a4168805d165601840b7817500ba11dc0ca417585524cf20b7cca91862017416882c502de11dc289859082df0654030cca90c6a0b9423c8182806b00b40308034816b0334584403f84562c2201ac02d006a02d4854803f02b732a402e80e4807f42a401f8ca913be3a343a3820c807f1be48548615195218d432691a51d1a004400e836302b611dc181803f0c35056e1b1863502b611e4502415b8db21b6c03e40b5805a42a46184035816a00b401a805d215232a2099cf65055e389201ad0a90069048ea568e17054a393201fc47902de1d9434784cc806b3464aaf80e5006a00fc6f98e071196210c4788503031900fe07282a90a063a8c31380351e3e337c289803e81cb3c9c1548e50816b00b4030c0cd21522244584402d80463c0c01d80231e0600b47af80b501ca018407dc22b004a1832072c0b508ba039205ac0e500ba00b47af802308fe208c34094c31a2e02d417282c127660652072c0e51c6d00b60168f9881cb008c0ad40c98032009a030c29d1e9900b60118f03005a3a0c154829d1c6e35dc7a6405388fe048a016c02d1f36008c781805d00770aac7cb402d805a3afc0118f03007618ac1978279108223a44a185171f2900b60118f030c561a2c01d80a70672425c01681d303aa014c46b884111d2250c2808f9480a7008c78188d7108623c441f88a9108e211419c82671b0226fc7c986e1121e04cc80893391076003c439876b0fb61cd435a818101f60c8a016c0231e060ce446b884111d2250c7ca803b108a20b480b81fc8047008c7a682a31c6e3f7c1528f96804700b40ba8023011603241538c8300a63f8ca8f90f680a7008c04582a7037900b60118175005a0b1c19d8c8320023e5c0298ebf00c2039417d8bf305ae370c171882905cd039601682c71c6e0a8c7a6405380a607ca011c02d0046410475f4061805a0cec0a380e51f35008e0ba8e83007200b406482f505de0b140118fef20023f7c31b87330716004c1eb8e371ede3e647c5826d0262105403081671ebe0b54160924d0521059e053885326b5008e7cb8167005a370c7cd8f971632032417a840b05de05d47418d3720aa01241638f990c020f5c1f28f6f0dc611b40e28023218e21842ae847508ae163a0e2c2c502162ec46728f5f26b618644284175805a0324828804f02ea39cc13d82f507c6102ca778813116206f20bac125038a38da016c1751d0641447cb802d1d7e25740928166805b05d474190511f2e013c064826f0296076c71b9055024a35741a882f5054a3d3487c8069054e0d84180802d04b6204a0edc1751d06071682882af1f2d05d67cc8f7b02ea07140ed8ebf2a2e0d2c50790891f2e2c6430e8f6f1f361b8c3c7870511fe3fcc15292ad1e9a2b647af41db9ef603040a5887703b6077c71b8d5d1f36354c0fec5011f25077e0a580c900f2204417a82af1f2e017400a41c5a00241540de40c9819201746ae81bd9f2e059e1578e3681933e6c05186cb1f3242140648f8d20c2071481a82eb0502239cadb885d036a06f43858f7b1d7e1e3ca8b8166819303240e2cf9b038a3dec8208ebf06620b947cc819506763dbc371813103be350c5fa87e1236e28920efc2c501463a0c7f78fdf0022229456c864d05323d7c1ac81df26b507161728f991f36028c74183c10f1e06540b38fef2a2e3f7c0088ebf06a2229443b864d05320d842a280be82cf350c5fa816716322f72064d0851f323e6c05186cb2aa20bac1408f5f2b6e1a2c0da80c90d46239c42e81bd1ef61c2c06d8ebf141e3dba0ded04106763afc7b789c906b20d6c1498f4c819306d48428f9b01463a0c06380c9037a3dec820833b1d7e218c7b741bd9f323e6c0518e830032) (ReplayFast.packedGroup 6 0x3a8c00085190a26026c0388f271e42410c906878d0eaa051c63e8a6f190e56dc0fb87888063023c014c0a30051007601f80291952007402e803f0052039200ec423007e00a4018806100aa469400e8099014e12e468c40a78df23214211805512ce557c188810d0db21b6c20040998062108c01f805514fe1be40148061276e51e46e6403f807e208c0538019007e026422f80a1033e1174a61868d0052033422c802d00ba00c403080b7017a335c75140bd8d96335c7928f270366271c77b8ac502623bb477983a5058502de01f805d00522caa053c019007e026422f80a1033e1174a61868d0052033422c802d00ba018425392ab09723a2c49c952d094215ac25186bd290e3eec2b0804708960ce42344099813200fc066802d006246ac053832f12ce0a7458640a7813200fc01891ab00ba0a747aa4099807e0334016805d210a1174014803100321b2c0308f251daa081443f88e9205a3bb423f868d01d102563128180807f00fc01a40718fee4a9201fc031007e108c0a0845f1e1206b201fc02900c20664014803100c201c46a194070d9600d401e8dfb0856221443f884711d2025404c8f250476265c2f985f71e321e143c58e85007e2c243a98755252e46a479384531df102664b3803f16120c445be8a81235224f4a758ef8812b3c8c939803f061901c601486cb00c201c401e803480e300d46fd842b10fe23a4038902d1f8a023e1558f2480e33bb41558f64805300c400c86cb00c200a40478071215200b401e81df0972029c102887f11d240b404c90a9005a025405b8283040e0a9a05bc0b71ec9029e854801908be033a04ac23b0bee1a2c7b28f690eaa1e2a038c031050200a401880951a8642a417580550ffa0a4c202807119fe158a04ac061078200a438980310032025424787fd2b6e423c2be907f10ee2a1c22a955707a637ca04ac03105d5023e01480311f8a0bac3fe86dd04b22a0405e4031803600a4854802d00c2023c49c84b90062145452d4031803600a4854808f00c200b425c8031139e006430a84f3054a096407f804921f201a415382d702b1023e018801b005242a401681df00c200f46a182c50d96023c22f842b10f621fc7f988e9012a219c053935b020e3da48158f5b02660b1c87c91b7054d041e6ae8132814f006c0148095215200b40ef8061007a00c4047845f085621f4403887b1fe6029c52d8d5d04b1029e030801b10ce3d9c0538031215200b40ef82c50d9619a42fb82b4812b00c404a80bd854a3d4a04ac01b005242a402a802d03be018401e8031011e117c215887b1fe6273c6a182e5058a4d6c51d84cb012a02de1528f3a812b415402480bd0af62892047c9cf05ca52ac854802d03be0b1400c86cb08ce05041ba88a51c9e219c9f5828926b500c600d8029215200b44e782e500321b2c0308fc5006252ac0a083751c9a22944338f65010a0892018cfc5215200b48d387d92122273c17282c508be081443d8ff3110e4d6c7b288671ea2117c6a1801900aa52b4024847508da3ea41b7931f06f61e2460f40298cb200c200dc01b011e11e4014408f812a00a436d805d210a1164016801b08be1afc1628061016e09d4083842d10f622147f98847011e3b5410e8278823312e442a89671dd9041e3658fc91ca221547b440b78052006c04a82d104e90256014847f0035023e0478f2526b63bb2047c02d08be0cbc4b3402999521afc49e8d43003600a417286150fc20654512808f012a063c4368d89020e28bc6c886f3061900a633b89ce803700a40d58247003500a60d580190232028434680350846017405b82e51046366c26894c305ca52ac0ca8a2500ae0d5c0c78ccd0052043c0fd4119806a108c0d5805d0cb21afc00c8c310db608740b784d7023106ae35f893d139e350c05b82e5003200d42118d9b09a22c2465480a100d2027402381ab0b92364451241ab8a12018418681d7032a52040da40b7816e01840ccc03508464aac155952a816f091c83084a70036530c49c92f300c20b9400c81990b66128c05b849d0d1a496c82c820d2aad0666279839513f905be188803102de046608c802c82df00c400c955705ca006c02e80550c9a5564a278a250032555c17294ab00ae05cc666401b80ba006422e87f700360b1435f805505a2087499e85552aad046682c80b88037117400d8e8d00a902e666b8e0680371d1c338845d00ba015412591a5003a066422e8055234a006c02e8671049629fc104866b08b200b430a86cb060608b417f861b23ca2f7c34290611a3207b411d403180ba006430a86371fbe05bc0d5899304a242a402a8859049608243268a7f1d1a4694116834105fe006c8f28bdf01721de483085550a82420c01886eb023109467ef89930c6e017419d90a90497015442c8e8d0fee56020f6c02d158a3d820d5c16f1fbe15f20b7c2e502de19dc6b6416f8c6e42a44c5864d21ee0d2c8008fdf0c2a19fc3a9816b0aaa1d743bf816f19fe07b41f8416f805a017400c955720b205bc6f988a71ca101860d58e9900c209920d5c0611cde0cbc01a80611cde094421181ab108a220c4f389390a023a44487824a835700d40308e6f0c62108c22c8278812f025c0308e6f03560aa46f385550ef9025e0308e6f012e06ac23f82a91bcd06ae74a806104c1025e34085cf1d29018604b80350846)) (q (ReplayFast.packedGroup 6 0x23404580491a8e37543e694f68097085c046800d002e022c22a814120d90036006805500960234045855f0a0604fc39482ac801b01540388125009642a4046808b0032200402b85190abe47c428d851304e201a41298ccd0019015e038820080ab48740388125215202340458cef07120bac02b812100aa01b4170407189f6012c854808d0116460c23882ad00ce14642af8d2d27ee146c0dc87490ad101b628c851b0315015e094805680ab022c094804b055a17440338121011a33bc2f0805500af1efc969405585c60064804839d1d0a3452029c08b0e7d011613d8060807f022cac19475054e320a01bc2fb20aa048a018c047024a01c2014c09115420d4200dc3a503210036585832080030064000802900ba00c4006801b007e030401b8b7d003a2914022835703fe538c21c8bff034900fe00d800d005200fc00e40378062161400d808f049a476c4698821001a00a408b8079003b557c0ad878f1a31006e00680010062161404a808f00ba00a400c8a590036030400e8b9d0fda256c0ca80f906ae2f0c0ff908c803b006452c82e5004a2d5c3ea8962803700640188585012a296401a802902c60072006c0010062161404a808f006a108c36d86d900ba00a400c86cb00360b9401b8a5916ae03dc02982e50b0a0064060820312b64c2c3ea91a50cee003402a4037800200c400d83c10b0a023c02e8029003200dc02b80c1040606d40f18a710f2229241eb8a4480af000400d82e50032290c01a81df084600a43658061007e07bc00e80551a320a8c104825702aa294201bc0010062161404787df006a108c36d86d900ba00a4365824d23b6234c410803700a7018401f801d00aa3464042822b043a046201bc01b05ca00c42c2808f003203044d9895b0e3203c4a7c401b8062161404783c121de025401480190d960bac5ce82cf00361f7c06089b312b6400c07c8b928063000402e80190c2a00c401b83c100a6410c02b89292aae153c0368dd280a700dc1e080310132006452c8081153a153c0368bd722fa2e7201bc035006200dc03c80990002017401480190d961eb452c808502b634645be842f244100c60008029006a007404c842300ba0064018809b00a62cac07580a317760fa45b040a3884600640c48165028500c601880010052026402e87ad16fa2dbc5ce80d107262a72018c001005200d400e809900ba0064172927b01461eb4847802514b22d5c5eb8a9d00622f7200ec03f003a381a051c099006a108c000805d0052006404d8b2b00a603ac1f395b716dd014e000802900ba00d4211809b1656129c02980b8813700646a287070ca50266000805d008602640d38053007d02660148079013101b603c80350846000436d86d900ba00a400c86cb05ca096c09d80551a323ffc53f822b043a01b40f9811900c102660ad8d190f1a4842021c16902f100c612280f7084600a43659395119a234c83b88210236259452080370182007476a8f250476215416640018062000400c8fc5008626ec014801b094e059464c8e4c808700c44e782e5000200a47918fc51a861b2c0ca8a250fc20c448d682d11eca2c7c0218034812b02643f88094806300a401840998fe21e1404780290032185402e86d900ae026417586912b3a06d4121809b014619b4339847912522fe4513802d08160f947ce86d701c2346c34c8685136600fc00e8ed51a32107470340a38032023c01486cb16962eaca618a4d006a1f9415e80f70bd2256c46980c1104200fc00e811b1a322154776409b80ba1a4402b86d90fe200a433b84370806102c1f281c104622d7a04cc6d90c2a0d14172805700ba185404c9043125252aa04cc0290036017404c82032839026600c85c701d5023e04c808f0fe200a400c861505d63c4435f801b013602941a287e08137015c5cb8ba70cee255a018c0311951023e04780998132123c01a842305ca2d4436c805d0ffa00a400c809b186234641428209234a08745de8b6902aa518424184ab2616132c5da409b807e11fc00640998ffa025601486dd16122a04654408f85d6023c04a839507262f542aa8a96812b153c2a687e0811f023c014801b0182006430a86cb059e2e5c5ce8099036a090404a8117103a41c4a428b810a9e05ac3f040998a9e02fa04ac08501022e3c2ac8a8a811f273c8488bd5072a2e5a000c2ab000101c60ee89530aa60ab2018c02905d61ff436e8a811611003600c82b28003000432c8029007e32a2000c02900023a8c00c8020800300340008513005900060388029001a000401880950d96010404784a7098a0bf478c8a0d10fd023e2118045000200c401480190d9605949b683f71dd608ea038c659005232a2006c0291e42003437c815b0cb200a43f5940700e201a417287fd022101c632c8029000201c40168045011e3c7c04a8d4300323c443f887f70132067c88b856506523f5c0e88d911ded02661c489151a5215ea047c0291e421414006407180523c8428c800d800200c401480190d963c9c038802d0916003478c40719e4e052c0208b2b085d003634487d10069000601886590052025400c86cb000201c470393c508ce122c0ba8f191d46003428985190d12129c7908f270f1a1a8447388a904d208d2038c00108be29ea000c0c1006219640148d43280e0064057857f2682122c03c81752b0e) (q (ReplayFast.packedGroup 6 0x370c019833b07be017c82082eb0206037413789a1009a049c06f904f0bfe180430192c505c21184575901d092e0a6a026c24724090106001825f12823b7c3fa8dc310be09ec13e8013210e132c4d0949a807f0024123803f0192000c4d3403f88be022c00c8fef20a218dc28f8fa1090a004c1c594f70ad90026123802d0006022c00c804d0012117c01f8041080e0bac081806d094e1024174807300e219f4578406d88be00b4001801902924edc33e806c80e7000c04582e9294a0eb41fa833b069205441998325140d01b600181d4808300fc004804d048e00b40018019008205249db8e4f08ce26441c58fc480830134137800310b60024064808b022601041718913025a06d410d8a828083022c545403f81160104545921d007d010602682e3006f3b7c8008036807f044c096917d080e022c06e81b507820f3c7c78a850eee2f243f04009848e00b40ef804d04de091c01680030226032c004806d208201cc09180b510ce0104099807d07e20fd4113839b067600fc24082591fb601d44cf8149153e35d40308a8901be30ca01fc0cb01162b1c85d8a79018200fa03ec00300e6048c123808b05c629fc2408a8c80e701b4004800301960134045801920a218dc399919500e2097c17189ef151a06f42a88a8680e3000c026905119061ccc31b9001078209bc04582eb07e2286484a9583157645f4545406d8012000c065804d048e00b40458019022601b402e951720a218dc00a838b026a0ba40448f7c80db0024065804d048e000c04581230ac60ba417182fb14fe0a4c3b0848102e10026026808b0012250401e87e100d70eac38f921a807b006429d8103128209bc001805d1fde545c82890010c6e1c0400880131906017c1a8803d0fde121c09b864d09a900f60019051190618dc0458019122a438c1b74009811600f45478247240a01348208247005a000c089905104f602d4188833b10f2002420d403d809a032c123802d0006022c253803d024e41440278b41289a1eac13d904f02460964059805f06ee23740398815151900f60268dc32082091c01680030032025c01e84b904b2112ca96873310c63dda026c0031952032c001804d1862437c0358003048e3464045825d0fc20a1c2428057029200343378a8c80af037c02b404d80ba01ac0268127048e00b400182e31862063453f91a500b6007c25380b9048e00b408981f3201d01ae0658003232a01ac12f82e313de30c2035c0031906022c08982eb212a2a2c0da812d032a1f84143917d2b063e3a031cea3000612d202bc0d901160bac0ca82870fc223e411c84d480ab000c06a404d81160c44595882516f9012e3588898802f0bac1498c4b1b8626aa006c01908be00343408017024e005c08f8003009615040068747283e005c828845f0116015402681e5191e25a41888af5270a335c01640558006012c2a0800d0e8e507c00b805d08be1d4c02a852701ae5134950947700ae1e1401688a70399015e006805d0096005c3a3941f00aa149c06b90510a9a015a02ac837009615040068747283e005c2a6876500ba414422f8019046613fc4cc805509aa065c1f680578116117c17b8ccd1591015602e90510116193402a8a890d6e0d841718353159101560e18577289a284a025c017001a049c025864d00aa0b8c62591a5271e1ada02ac45f0032377445f802d084a0324828800300ba13f43b2875305d6437c162821d0a824664a3b93b724b61a7c83584990be9012e006801720a2000c6184017801a000c64184d5000619344a8812b04be006422f83b300ba022c86f80fb05d61d94162873f043a4cf41548ed4801b117c05d800d1672003422f800301761d1c16d941f08aa04148f884d50d8a320c0598c730f56484a006c45f0176022c006855f23e2022c036400d88be02ec22a81050006369caa180cb0f5632a4001c00d011a005c04581252306424c090824700064b7c0358d47055a011c025805500e218f43b38eab0ff2018c02b807d0c164e6c173406385d60d4c1ab83c100c6376c2a0806e80fb160c5b0407180aa012c045800d0e4a398202bc08b159202b4625840d0962115443a807c80ab000c046800d1672000c0468125048e132c26d84d1011601ac15680471a8e003496f801700322c1415080cb10ee3d5c3a585150ece1fe440b90088097022c0018d47048e049400b80928007091c0458129024a023400b804b0006559402a87b305563b5202ac4a7063a0bb2001c04b001a005c20c804b002e091c0a0808b01a604940068753011a53dc00185170a02015469b86011a062e7a02ac02d03be109c44088f11656259c58e93391e3d000e00b82470282022c01681df084e221440c8019024a025c025800d011a044c6ae87250a461424546800316bd012e00b824702820234092893909a22e7a006c08d002e0064025800d00ae246c2e78fc4801b005c00680bb024a0324332956500a9012e092804b001a3caa02ac04b011a022c3f08a8720d20b8c3ff8d5703362672025c04b001a023400b808b00ae050402a806d94fe0b8c3f04057811652ac76f8fa480ab022c00b81411a8e2c22025c2170096023400b808b0032424c02a80572ae601b417190030d92200434782371612195c8cc819b203a1f4c36383b50af239d2036c08d011614d46ab4057802e496c4e88b0880ab) (ReplayFast.packedGroup 6 0xeda065c04100c201b401a80bd8846050205cc0b705ae098c5d882d921461d84185848f0ffe33fc11b927b198215c40f590a50305027604e874f033640748f8813d017a1ffc13190a301720cf40ec80a7074e1e8205ec09d0a8202748f8901d141e02f400b83d317d2305a05ec09d203a283c0d78001182d02760008495013a155400b81750846145c28e89ab004a0254a8b893900be381c6358e50813b05d42118681013a05042af80bd0a2e05cc49c8c53071e2fea04ec0bf009f466422a806f05a6400c2af81f50ec23a12005c53f000200d42118017203a066c2a086811952002c12c92a7068212e4030804f209e07e4300809c8017150c005853f002e314465487f9254e532a005c00b0a862a3c04091f1062200d47268017054e117c1dd400b8016150c547400b8a820e6400540ab83464a6c29540a38e6e485c10c80ac812f165c89288cf120641c4466886511b21f7c1fc879924fe06dca42876d10d6030c3cb86e302fe028c16f80f502cd0246020806080e302ac2a8809700260f045af8b69007a06d4038824322fa2d7400083db004e2d6c9e687e90cca499c10981b711a2233446994af012254e421d8b631096219441088f70f6a41e41d18117274a0a1426140ab8b5a02ac009c0cb019a009400940cd8e3a0eaa065c71d086d032637a85e880a31f1c02840b98f7602e205fc001007d02f60b680e6813f05b404f40bb8cae07c2028c69300a102e63e384ac816f123c01f40b5aaca00b423390588167000400940af848608fc01940adab1e2592055c3e50025029e20682d90801024e0498bb8814b000410840a387fa03dc164405b974a016a023c0470559028635888f4813b062429393bf20b9001e00387028137001c7e74099800e133a04bc0070451025600386528127001c2794091800e02aa047c00708890236003870c8117001c23640898c2a318a03ec615145d01de30a820a8043001c0104075800e24d2039c00710c101c600384d680db001c237406b8c2a038a031c0071395017e00386ea80b7001c9854057800e431a02ac0070d19014e0039556809b18540e34045800e39ca021c615109d010600380ea807f001c177403d800e2912019c00714a500ae0038a328053001c52b4023800e291a00fc0071499002e0038a6c800b484c02e800503fa3842002c2a91dad000e00b804910be000401483110092027402d81b10006236c1ba8fdf035e067c165801f11e6153c3ac90a901de2ea42c680330046077c01b802b1f8a3b3429482fd222e21ec4428fb91ff200140a2850110f23ec47df84c9001635e408040379752000c03c815d0cc6087c534403380060dd47fa402b80463ea47668f5103be0bf43228448805306c4001804911b621847ef81af0596552400092bd04fe4f8c30080291249007e00182f48033104c8978204802f001c0504013800e0bd2008c4311a0500362a88b388013153450b40078012001c00180111c0e021c0ad838d07320034123802d0a0e10cc78f40118006001c0ad8009071a0e640068247005a0aa413585071c9100360038009048e00b4001800d094e0e3400881a1017100460038062801b003400182e304be001c0658ca91862007c8d2400d8012091c008889701160a1c00690be8023022c3f08551002200241238013002e01743ad943c802f0044123800900261fbc003808b01ba005c2e38b0a802f1fbc4d0805f06ae0d4c00b875d15a6071200bc9c3083d004e8e3808b003254cc34094ab0abe1cac05d85310535004600480c900aa00cc17582c503c2040c00382470006022c20487e1050e015c0ca87471aea465402c84cb199a4d1c26a836506da27743918160800f0024064808b000e004c00b801100aa0e4c9bf873e8023004c00480550022022c00b80070056091c01684b900c21f8414384c11051005e17180370026004400180070012006402a83990246005c2c74013811641048448a0f069617fc00982e3128256d462587bd285a251c28b80428027410400880070012032411e806b002600ce1c9937f00a5004e008800304b1004631b9001000e09bc1238003003241447f78c830022004c01983b30c9a43dc7f191a5142601dc24282e32b06155c830866f02bd00ce00195170082000c02e8009034239448289517048e00b482c8325019638ac3998134800f0024123802d0192000c00c803f0066001c32c90010c6e0c44a8b90511fde0e2c02e80551906025c2658011040a120c43d8887109200f402281a11c7e394470b839907021cb498f828b0fba05f2022c003008337cc1518eac807b18dc800826f0032193487b8fe3142612149a395830ef2347a003c009000600f40d080b5007a00fc8209089141e001c1578fc6800f0c4c1238009005a0e641578381000e3dd201ec003094e393c09188671c4a00f48209089141e38b472880db1c5500f60018e4f0d1600fc0658247005a077c2538df305fa21fc474803d1c5a04d426090991ca100f601f8003048e00b40ef84a70226370c72886131c56076c19d8044806700cc01e80332002017c123833b008212143ce905109a101060198637048e01041378a188067091c020808b04de0024001803300d654cc48a8d75009a0d0c4c3404d841e0db2019c247008209bc0458dc300660cec026800301161ef43f786ef1229013604582470082)))) (q (q (ReplayFast.packedGroup 6 0x18c6538a911c864c1c23286ce80a30374026c02b008f129c0638090807b0f8c05940158166005493d85bf008e02cc00a927b007a00c42a585bb0a9e032c5478aa914e611ac0284047802a1534a9840438086053414f4043a24a233c838824d012e053c8794015802a2a14a988015150a2da401e802700ae44944698821049a1fa402181b500e22dbc03480bb009a026c023811b022e415c390871101e2075c5b1807700f9011e00a804d078202cc0128046809b01c45b780690176010c0da8753002a2a145b4803d004e015c89288cf20e22334432824d12da25c403a8b67009a2d6c93f90f30262521401c8096809b16bc01e802716d240fc48b804d16c501d634f869b0d3a4494467890320e2233445c889d2916446c3b58b43232600e40a680c321724ce437088ff1ff222a441e88031ac213d4220930680d3010c0da8015150a2da401e802700ae449446988f71042234445b8831049a25b44b887e901361b4c36881d3006e482c08b87b70d5e1ab432f821901e603142a080ab16c9010e059801516d200f40138057224a234c47b8821049a074403d8b6f0136045c02186d103a6196437c804793563daa021c03d002a2a140138b6900ae44944698821241603cc5b7869d0d3e138401a40158aaa02cc01e802716d22db400a8b670aa62d7c33087570df2122402181b516da01d45b4803d004e154c5af86610eae189c02b912511a623dc0508b63002a2d9c4b6897116de02ec37d878f0b5e40fc249806907e63dfa021c04716da009c5b4803d00ae449446988f70aa62d7c0508b63021e00545b380750166096c06781c30176010c5d8404796d200f40138057224a09343f491d9168900565b4803d004e011c0da8083002a2d12041cb6d008e06d45b4803d004e015c89288d311ee233445c86630f2a09245b1880902f501d65b4803d004e015c89288d311ee1f0a034c69f0d3601d43f48839101e01a492c895b01e63582034d12511a623dc3ca92f0808f2db45b4803d004e015c89288d311ee233c48188cd11722194059824d02da033c5b7876b07f6011c1e083d91f6a42e45ad80bb0df21beca01910b23661724274927716be23d461386af082d011e0678b6f0ed605b45b680b316d200f40138057224a234c47b88d5119a1fa42a191e116ca1ef439b8047015213a45a286630f861b5c3ab80bb0376555437c85c9284249dc67e40578166015c034959d13e101a60418057016600f40138b690b7220d41af8b6f0182164c0568b6101e201a2041c057016609540e8858516d200f41268027150a03f403d89f1038615045b281852632234446988311042026c08b81a30182457202bcb69036a31042ca858b16ce2d8405987f500ae2db41aa86f9007a009c1d08b6880fb020c5af407b80260f9c0da403780f600da03ac65b0d5e4aea035c4ef23ee1242034c06b1749015e38e89a0809b120c0d440078022001a024c011002d011e45a88b90429000e0088002806316f4018404580060d5a018d27b0165006e1f289868023023423a80bf24b6006c69b86010062154c00840318036012404590551aba02cc05f8031054e01a487c82d703621d840df807d102601340e78045027100c600d8d370c020124045847b011a00c42a980b3017e015c0ab84390216016c12a84df00e9006e23f801b161100c60189332803701a400d81af008d006e2a980bf05ae006c540847524b602cc2a8808d08f6034c6c584d10ada145468186c30126103411b836306a64cec07e4093995a3e72046c553160e11ec23a80bf24b6024c49c85510119024e23a80bf24b6154c0698b0708f611fc2a88515012616cc24f90610119024e030802d0126023425c8a5a819f567405940cd8a92160200ac7e9127e09348ec400180020052065c0010239009e0008026817700040ce408d8002023205cc0011dfd02de0008520816b00042e7409d800208ca04cc0011bb9022600087c880df0004501405f80021a02028c001155d00460698010809f14745c6403f8b2a167a01bc0f50235006e03482d10456371c175837101a5003611582f8801712e40304009848e000400d802d006e002499a80cb2b3a24ca004c09d006e55540048001007e006c22a86c9001a5674020806100da02d40918a8f051a466405d800b2a650036000803f08aa400c364801b009e1d1c3fc87670f9e12c4363800d0e4a088c028404f806e000400d804f126601660008574809f002404e95550abe000400d8fc51c9a246c2c7805f010e002c1c7845a806f0024000803f0036005c2aa80370a86013a01bc03f24b605040658bab2b3a280c48d80371f89006e000809d00ba002401f82110d0208cc6ee95550e8e00940dd840b003608ac35383b314260b5c5958485106e01c402c83530132067472740598ff210042ed83e30396010402c823880371a04012821128ea1ccc6184009891e0024851801b07c6032c85180b7011247c413187ff02ee115200dc08904c647c4851848f0ffe00fc2a6868100de006c1b583690a7217c42df80ca80df01bca9780ca811302242a7854d1f39022629e91992146123c04e830b07c602dc14780b9031e0d8406680cf00da05043408ddd07660222067d0a307c6123c2a6801700821a040a0891b1cce3a746f581a109b902e685183e30a7a466424780b90e8e1a0406540cd8a32) (ReplayFast.packedGroup 6 0xc00a8555016601bc0da80af000e1544013805322922a32003c0b3004e4c64469882111a220c403781b50102018408b81d70702158c0468091135625d44bc8b7f00862dc2002c015000e008c0028ca8801f154c0598bab07062dd40229554800b009c03c8049002206bc5d680b51756007c4c28989000a54e401d821327e61d5c15d85432b221a7434d87b70d5e00e446886fb174603cc07a88b7001d001e003807d0aaa009c0208551151901f60cf80491951005603e801500fd0196059825b00060194aaa87bd14d50056059838107322de45ea89ab1b86005203ec07d00ff2a5c2aa80230aa62e9a03ec027033e01240208399174e15445ea40658006555403291b68083021c332804080b7068402d40558622015203dc0cd017d005603f801480eb0c4409740738622486a034d177017d019e479801480cb0d0400a4005800a3cca02dc0051d45016600282b080830014706403d800a383a01dc0051d4d008636480be801b0014703400b800a3c9c790878d1e4900260028e110f1a382a002c0050622002c13b80550b690016004800d048e001413b800b00ba01ec045809519e213f413c884111d220fc7f98065000a09dc005805d00f6022c04a82470012019a006c015004200342928040801b0054002800b04ee01f405f82c5007a0032010c277001601ec0458005012a02fc162800c800b002c0048277017e0b1401d807d0116008402a86f900ba0c4400282d100b100ee253800b04ee091c034802100f60174155803b00b6335a034c247001202fc16284a704ee33c415580730622003402e8068801b0024006805880e7005402a805a80d313f413c883f10823fcc474806599ae019202cc00904ee016202dc00b04ee4cec02e8a628017091c0054059896e002415582a91c4e425c72d400b80d2016c005827700b101a613b805b00ba002c068805b0016017413b83570a2e002403485510f5a0074028406980b6002c03480b280b709dc0048ca880b3017402c404180760c44392805a805b02242a8809c8017002c19e80548017002c19f86ed27321be40048277000a02cc205840d068e0d8403a8bb08017002c0168193002a335c253803d807a0102033c2a920b1002e0c9827709fa3c5c41f884510823fcc44188e90016002403282a9015238ea032c2a90012379471d829d011e38541158e228017019400589e680cb09dc68c800981660aac02481af002201cc004831100920a741938315065a064c75d805d081a3abc75b8a81014e12ba004c2ab014a00d4024824700121554027956512cd016e0278c14801302cc05282ab002233f4032885700ce016c7c18327002e09dc84e90a3048e054c00489671d41003e41c8447001e061c296408587c60052021c3cd008501bea5d801480db154c02f4063804e2a5c54d89e1152101860409163241501560308055013e07a2030c06300aa027c0b6854f00c201b42aa800880c7154c02a405996fa005202ac5170042146c26889391cc1013e027854f0045013e22f805308be017c00b80591c99008e22f80bb001302cc056838f002a05cc0049555015a0e0c049845f00be008c0428e4c808b05cc00a4009835e117c02f80ad012601141c1838f002a030c4798073000601e4027800900aa3e0c0318ae680ab0054479845f00e6015403c8027017e06d40578063006625ec5de810f0d9206fc7ec843c80c706d4057802700de01e48cf926711a210ec44780bd27e9013e1c180630782009c05f81b500462de45b883b112f2013c16282bb2a7221ac3b691370d3a1bec11040638142018a061c00307ae1d8403186f9009f009c011875716f1011622f80b3018605b405680c7008a0e3c1c1801516f251841f18d7d031e00243de836f10ae5082022c45f004e05b4049838f070600541f1804f00460aec3ab80c10df2011418c404f88be0f8ca3087bd02da35f48d6804510ae013a063c16d00f2555404280c58706008a043c085010e00aa061c45f0177005c056809300be014c72640ad817e009c05d8bd500521fa4056894b0876496c5e040bb97aa0934014405180a22a72056c08524cd02ae32f869d0da102a60058034807f093401f40a1a91e01f204dc69f045d010e0db87dd0b2e17ac021409787ca0052049c75300b102461eb8014811b1c9400a408b869e3bd400a401b802a1cac00d408393d6005203fc9ab068626f203ec34d0392005203dc3532676005203bd25b017d01d616b80be808f011c547406b821e02fa034c02500bd018e2c1805786ae0052028c39917b901363b08014808f009c0158047009a2a5c028854d153501463a980b300a20f8c7ce4051809a2a5c85180b2809b018c01580570182013412684a700a22a743eb869f03a6257c8a687b50d6213c41e080690cc654f454d406995220f0432c86f9094e2a7454583c707a21d5400a8a9b166a52cc1688cab1811018e015804d049a1fa454186b312be2a7417585b9152a161c064405780560934253893100a22a743eb869f09ce0f0c46888cf150622dc44d84bf097a120c02b845f00c6134c3d7843b089a2a4c12781d312be086407980f50c5a1edc35786ad0a5e1b3403f806a80c700ac1268051153a139c46988f70d3e1fa4a5b8a9080af129c02887d7153a1a7c015824d09ce233c44d84bd090612fc466889d07862a0c54680612006)) (q (ReplayFast.packedGroup 4 0xe2a88555004e0004029801700aa079c1c6805d00822a32000c0b30002020c2a5854d009e00c45d68b8307f21db42a6906d016615345d580270a9201ec5d1804b17410006001805d000200142aa806c800302cc04b87ad0002145c02b40058166000c002805d00a2001c00086370e6602dc54340078166000c002805f08e601dc3be805d003a00340058085036a02bc031851700b5001605980030efa00b402e82470cb2009c2a8802500de01c404c8053012206d400287e9233e23444258059050a30c48428e512a2e3fbc3998df3005e218c7154005816602bc012840b0eca154402e8659004e00cc5eb8ba701361f744a58bb5177a008403580ed090a02e43c1803d089e002408485711761000e0598015000601c4ace81b5000a001c1cc8028800f02cc00280270fd202041cc803f00362ee2002c0b300ce006c0234003802a001400380030052003c03280c4801f00a41cc802a8007008c001800f004e4c6446988f7049a0144055906d00222a6c49880630cc61f0c08a807700d21d5c34d8a930d5e10ec01a86fb0032028a008c0b3049a009c98c88d3104200dc4688831010201849058399022e052c01c80f3135a26c454380c1009a2e2c02181b5121a02145668511179d001e0028003000e15542a8802700a6452400f4007800a) (q (ReplayFast.packedGroup 2 0x1534000854f0161000e002800100060e3c01440058012001c00240098aa200160028001001215540008053002e01541c68f71153a1d1c009871d00ea079a004c04f071e2eaa002c0050006001e2a980b1000100160018785004e000402780b5103e2e9c3ab8baa800715540598001000610a403989ab1ee1) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33334 : (runProg 6 (evenMask 217) (s33334,get4 s33334 0) p33334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h28 h40 h84 h86 h88 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z716,Z4588,Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5553,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6754,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3637,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z914 u84 84),Z4920,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1867 u104 104),Z5865,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2698 u84 84),Z6993,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3845,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1264,(R (R Z5076 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6190,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2978,Z7249,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4270 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R Z5352 u22 22) u86 86),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2345,(R (R Z6541 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3395,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5650,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6782,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3683,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z974 20),Z4953,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1920,(R (R Z6003 u40 40) u104 104),Z1920,Z1920⟩,⟨Z2774,Z7045,Z2774,Z2774⟩⟩,⟨⟨(R u88 Z385 88),Z3885,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1296,Z5137,Z1296,Z1296⟩,⟨(R u106 Z2180 106),(R Z6228 u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3005 106),(R (R Z7274 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4298 u22 22) u86 86),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1470,(R (R Z5374 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2372,(R Z6596 u118 118),Z2372,Z2372⟩,⟨Z3219,(R Z7766 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R (R Z4752 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1785,Z5730,Z1785,Z1785⟩,⟨(R u49 Z2597 49),Z6852,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3742,Z247,Z247⟩,⟨(R Z1074 u86 86),Z4990,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1955,(R (R Z6076 u40 40) u104 104),Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z7137,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5190,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6323 u40 40) u104 104),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3045 127),Z7345,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4356,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,(R (R Z5395 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2388,(R (R Z6652 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u127 Z3251 127),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4836,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨Z2664,Z6884,Z2664,Z2664⟩⟩,⟨⟨Z288,Z3773,Z288,Z288⟩,⟨Z1181,Z5026,Z1181,Z1181⟩,⟨(R Z2025 u104 104),Z6132,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7186 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4178,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1381,(R (R Z5331 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2295,Z6494,Z2295,Z2295⟩,⟨(R u108 Z3109 108),(R (R Z7454 u40 40) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z695,Z4460,Z695,Z695⟩,⟨Z1536,Z5441,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6714,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z720,Z4617,Z720,Z720⟩,⟨(R Z1630 u24 24),Z5577,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),Z6758,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z163,Z3644,Z163,Z163⟩,⟨Z935,(R (R Z4940 u22 22) u86 86),Z935,Z935⟩,⟨Z1892,(R Z5946 u118 118),Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,(R (R Z5080 u22 22) u86 86),Z1283,Z1283⟩,⟨(R u106 Z2167 106),Z6198,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2989 u42 42),(R Z7255 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4275 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1406 28),(R (R Z5360 u22 22) u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2351,Z6548,Z2351,Z2351⟩,⟨Z3189,(R Z7730 u118 118),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z4718,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1734 u42 42),Z5701,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2547 49),Z6792,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4969,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1929,(R Z6024 u118 118),Z1929,Z1929⟩,⟨(R Z2779 u22 22),(R Z7051 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z3986 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u28 Z1300 28),Z5152,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨Z3009,Z7279,Z3009,Z3009⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4303 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1480,(R (R Z5379 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2376,Z6608,Z2376,Z2376⟩,⟨Z3226,(R (R Z7779 u40 40) u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z765 15),(R (R Z4787 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,Z5749,Z1789,Z1789⟩,⟨(R u113 Z2622 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z265,Z3749,Z265,Z265⟩,⟨Z1142,Z5003,Z1142,Z1142⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6094 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R Z7152 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,(R (R Z4127 u22 22) u86 86),Z455,Z455⟩,⟨Z1332,(R (R Z5316 u22 22) u86 86),Z1332,Z1332⟩,⟨(R u108 Z2275 108),Z6336,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3056 127),(R Z7351 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4376,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R (R Z5407 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u106 Z2392 106),(R Z6668 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3255 127),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4866,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5802,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2668,Z6901,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u86 86),Z3813,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 Z1228 88),Z5035,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2083,(R (R Z6144 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z7193,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,Z4188,Z496,Z496⟩,⟨(R Z1388 u92 92),(R (R Z5336 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2319,(R (R Z6507 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3124,(R (R Z7473 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z704,Z4476,Z704,Z704⟩,⟨Z1545,Z5510,Z1545,Z1545⟩,⟨(R Z2477 u44 44),Z6728,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5599,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6763,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z178,Z3656,Z178,Z178⟩,⟨Z963,(R (R Z4944 u22 22) u86 86),Z963,Z963⟩,⟨Z1897,Z5962,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨Z1288,(R (R Z5085 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u106 Z2172 106),(R (R Z6207 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2994 106),Z7259,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4279 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u28 Z1410 28),(R (R Z5364 u22 22) u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2358,(R Z6564 u118 118),Z2358,Z2358⟩,⟨Z3196,(R Z7746 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),Z4733,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1749 106),Z5713,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2551 49),(R Z6837 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z4977,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1933,Z6032,Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z7073,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4057 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1304 28),Z5160,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 Z2217 108),(R (R Z6267 u40 40) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z7289,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4307 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1490,(R (R Z5384 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u106 Z2380 106),(R (R Z6632 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3232 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),(R (R Z4791 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1798,Z5758,Z1798,Z1798⟩,⟨(R u113 Z2633 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3760,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 Z1156 88),Z5011,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6104,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7157 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,⟨(R Z1337 u92 92),(R (R Z5323 u22 22) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6408,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3068,(R (R Z7380 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z671,Z4408,Z671,Z671⟩,⟨Z1513,(R (R Z5411 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2401,(R Z6696 u118 118),Z2401,Z2401⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4905 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,Z5810,Z1848,Z1848⟩,⟨Z2684,Z6914,Z2684,Z2684⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5050,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2104 u42 42),Z6158,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2953 113),Z7216,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4259 u22 22) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1393,(R (R Z5340 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2331,Z6520,Z2331,Z2331⟩,⟨(R u127 Z3151 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,Z4538,Z708,Z708⟩,⟨(R Z1550 u86 86),Z5518,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2504 u104 104),Z6740,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4694,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5613,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6775,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3668,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R (R Z4949 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,Z5988,Z1906,Z1906⟩,⟨(R Z2750 u118 118),(R (R Z7021 u40 40) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 Z1292 28),Z5110,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6218,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3001 106),(R (R Z7265 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4290 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5370 u22 22) u86 86),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2368,(R (R Z6575 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3201,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),Z4740,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1761,Z5721,Z1761,Z1761⟩,⟨(R u113 Z2576 113),Z6845,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,Z4982,Z1063,Z1063⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z7106,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1308,Z5182,Z1308,Z1308⟩,⟨Z2235,(R Z6288 u118 118),Z2235,Z2235⟩,⟨(R u63 Z3025 63),Z7297,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4316,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5388 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2384,(R (R Z6644 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R (R Z7820 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z87,Z3542,Z87,Z87⟩,⟨(R u79 Z789 79),(R (R Z4798 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1814,Z5779,Z1814,Z1814⟩,⟨Z2647,Z6880,Z2647,Z2647⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨(R u88 Z1162 88),Z5019,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2002 u40 40),Z6112,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),Z7179,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z484 u42 42),Z4170,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1341,(R (R Z5327 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u108 Z2286 108),(R (R Z6423 u40 40) u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3099,(R Z7395 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨Z1529,(R (R Z5415 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6706,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨(R Z889 u22 22),Z4911,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 Z1858 108),Z5831,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2694,Z6929,Z2694,Z2694⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,Z5056,Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z6168,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2965,Z7245,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4263 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u28 Z1398 28),(R (R Z5348 u22 22) u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2341,Z6530,Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,Z4556,Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5540,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6746 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z717,Z4592,Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5554,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6755,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z159,Z3639,Z159,Z159⟩,⟨(R Z915 u86 86),(R (R Z4937 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨(R Z2699 u84 84),(R (R Z6994 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1265,(R (R Z5077 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6192,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2986 u42 42),(R (R Z7250 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4272 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R Z5353 u22 22) u86 86),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2347,(R (R Z6543 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3175,(R (R Z7715 u40 40) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4710,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6783,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3684,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4964,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1922,(R (R Z6004 u40 40) u104 104),Z1922,Z1922⟩,⟨(R Z2776 u22 22),(R (R Z7046 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨Z1297,Z5139,Z1297,Z1297⟩,⟨(R u106 Z2181 106),Z6230,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3006,(R (R Z7275 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4300 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1471,(R (R Z5376 u22 22) u86 86),Z1471,Z1471⟩,⟨(R Z2373 u42 42),Z6600,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3222,(R Z7768 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z762 15),(R (R Z4784 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,Z5731,Z1786,Z1786⟩,⟨(R u49 Z2598 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3745,Z249,Z249⟩,⟨Z1075,Z4991,Z1075,Z1075⟩,⟨Z1957,Z6078,Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,Z5192,Z1323,Z1323⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6324 u40 40) u104 104),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3049 127),(R (R Z7346 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4364,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,(R (R Z5396 u22 22) u86 86),Z1501,Z1501⟩,⟨Z2389,Z6660,Z2389,Z2389⟩,⟨(R u127 Z3252 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨(R u20 Z2665 20),Z6891,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z291,Z3774,Z291,Z291⟩,⟨(R u88 Z1216 88),Z5027,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2027 u104 104),Z6136,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z7187,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z491,Z4180,Z491,Z491⟩,⟨Z1382,(R (R Z5332 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2300,Z6496,Z2300,Z2300⟩,⟨(R u108 Z3111 108),(R (R Z7470 u40 40) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z697,Z4464,Z697,Z697⟩,⟨Z1538,Z5442,Z1538,Z1538⟩,⟨Z2454,Z6715,Z2454,Z2454⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z721,Z4632,Z721,Z721⟩,⟨(R u88 Z1646 88),Z5580,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2531 113),Z6760,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z172,Z3647,Z172,Z172⟩,⟨Z943,(R (R Z4941 u22 22) u86 86),Z943,Z943⟩,⟨Z1893,Z5956,Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1285,(R (R Z5082 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u106 Z2168 106),Z6200,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2990 u42 42),Z7256,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4276 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u28 Z1407 28),(R (R Z5361 u22 22) u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2352,Z6556,Z2352,Z2352⟩,⟨Z3191,(R (R Z7734 u40 40) u104 104),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),Z4720,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1735,Z5704,Z1735,Z1735⟩,⟨(R u49 Z2548 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4970,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1930,Z6026,Z1930,Z1930⟩,⟨Z2806,Z7057,Z2806,Z2806⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z3988 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u28 Z1301 28),Z5153,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R Z2212 u44 44),Z6260,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3010 106),Z7280,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z602,(R (R Z4304 u22 22) u86 86),Z602,Z602⟩,⟨Z1481,(R (R Z5380 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2377,(R Z6624 u118 118),Z2377,Z2377⟩,⟨(R Z3227 u118 118),(R (R (R Z7780 u40 40) u104 104) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z766 15),(R (R Z4788 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,Z5752,Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3756,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1150 u24 24),Z5004,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6096 u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2859,(R (R Z7154 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z459,(R (R Z4128 u22 22) u86 86),Z459,Z459⟩,⟨Z1334,(R (R Z5317 u22 22) u86 86),Z1334,Z1334⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6338,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3057 127),Z7354,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4388,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R (R Z5408 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u106 Z2393 106),Z6670,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3256 127),(R Z7849 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4873,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5806,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2678,Z6907,Z2678,Z2678⟩⟩,⟨⟨(R Z297 u86 86),Z3814,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5046,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2095,Z6146,Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z7194,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z497,(R (R Z4254 u22 22) u86 86),Z497,Z497⟩,⟨(R Z1389 u92 92),(R (R Z5337 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2326,(R (R Z6508 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z705,Z4484,Z705,Z705⟩,⟨(R Z1547 u86 86),Z5511,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2478 u40 40),(R Z6729 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5604,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6768,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z180,Z3661,Z180,Z180⟩,⟨(R Z964 u84 84),(R (R Z4946 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,Z5964,Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R u28 Z1289 28),(R (R Z5086 u22 22) u86 86),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z6208 u40 40) u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2995,Z7261,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4280 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R (R Z5365 u22 22) u86 86),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2362,Z6566,Z2362,Z2362⟩,⟨Z3197,(R (R Z7748 u40 40) u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R (R Z4735 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1752 106),Z5715,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2569 113),Z6839,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,Z4978,Z1038,Z1038⟩,⟨Z1934,Z6036,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z7096,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4058 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1305,Z5161,Z1305,Z1305⟩,⟨(R u108 Z2223 108),(R (R Z6268 u40 40) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3019 63),(R Z7290 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4308 u22 22) u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1491,(R (R Z5385 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u106 Z2381 106),(R (R Z6639 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3234 63),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),(R (R Z4795 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5759,Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6870,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3761,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 Z1158 88),Z5012,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,Z6107,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7170 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z481 u42 42),Z4146,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1338 u92 92),(R (R Z5324 u22 22) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6410,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3071,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z676,Z4412,Z676,Z676⟩,⟨Z1516,(R (R Z5412 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6698,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4907,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1852 108),Z5813,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2685,(R Z6915 u118 118),Z2685,Z2685⟩⟩,⟨⟨(R u15 Z302 15),Z3826,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5052,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2105 u42 42),(R Z6162 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z7220 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4260 u22 22) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u28 Z1395 28),(R (R Z5341 u22 22) u86 86),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2338,Z6522,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,Z4542,Z709,Z709⟩,⟨(R Z1551 u86 86),Z5519,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2510 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6776,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z189,Z3672,Z189,Z189⟩,⟨Z969,(R (R Z4950 u22 22) u86 86),Z969,Z969⟩,⟨Z1907,Z5992,Z1907,Z1907⟩,⟨Z2755,(R Z7032 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,Z5111,Z1293,Z1293⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6220,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3002,Z7268,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4292 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z5371 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2369 u42 42),(R (R Z6576 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3210,(R (R Z7753 u40 40) u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z4742,Z758,Z758⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,⟨(R u113 Z2577 113),(R Z6846 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z4987,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1944,Z6068,Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R (R Z7121 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1319,Z5183,Z1319,Z1319⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4320,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R (R Z5389 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u106 Z2385 106),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3248 127),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z88,Z88⟩,⟨(R u79 Z790 79),Z4813,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1815,Z5781,Z1815,Z1815⟩,⟨Z2652,(R Z6881 u118 118),Z2652,Z2652⟩⟩,⟨⟨Z282,Z3765,Z282,Z282⟩,⟨(R u88 Z1165 88),Z5020,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2015,Z6120,Z2015,Z2015⟩,⟨(R u88 Z2903 88),(R (R Z7181 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z485 u42 42),Z4172,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u28 Z1343 28),(R (R Z5328 u22 22) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u108 Z2287 108),Z6428,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3100 108),(R (R Z7437 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z690,Z4452,Z690,Z690⟩,⟨Z1530,(R (R Z5416 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6710 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3632,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R (R Z911 u84 84) u86 86),Z4912,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u108 Z1859 108),Z5834,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2695 u84 84),(R (R Z6939 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3831,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1259,(R (R Z5073 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u106 Z2115 106),Z6174,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2966,(R Z7246 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z506,(R (R Z4264 u22 22) u86 86),Z506,Z506⟩,⟨(R u28 (R u20 Z1399 20) 28),(R (R Z5349 u22 22) u86 86),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2342,Z6532,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,Z4572,Z713,Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5542,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6748,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z718,Z4608,Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5555,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6756,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3641,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z917,(R (R Z4938 u22 22) u86 86),Z917,Z917⟩,⟨Z1873,Z5870,Z1873,Z1873⟩,⟨Z2700,Z6997,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5078 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6194,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2987,Z7251,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4273 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u28 Z1404 28),(R (R Z5354 u22 22) u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2348,(R (R Z6544 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3177,(R (R (R Z7716 u40 40) u104 104) u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),Z4712,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1725,Z5661,Z1725,Z1725⟩,⟨(R u49 Z2545 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3686,Z194,Z194⟩,⟨(R u28 (R u20 Z979 20) 28),Z4966,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨(R Z2777 u22 22),Z7049,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z3910 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1298,Z5146,Z1298,Z1298⟩,⟨(R u106 Z2182 106),Z6232,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3007 106),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z593,(R (R Z4301 u22 22) u86 86),Z593,Z593⟩,⟨Z1478,(R (R Z5377 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2374 u42 42),(R (R Z6603 u40 40) u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3224 u118 118),(R (R Z7769 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R (R Z4785 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1787,Z5746,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6859,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z258,Z3746,Z258,Z258⟩,⟨Z1129,Z5001,Z1129,Z1129⟩,⟨Z1959,Z6080,Z1959,Z1959⟩,⟨(R u127 Z2849 127),Z7141,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4125 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1324,(R (R Z5313 u22 22) u86 86),Z1324,Z1324⟩,⟨(R u108 Z2273 108),Z6328,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3050 127),Z7349,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4368,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R (R Z5405 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2390,Z6662,Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z810,Z4857,Z810,Z810⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨(R u20 Z2666 20),(R (R Z6894 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3794,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),Z5028,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2028 u104 104),Z6140,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2926 49),Z7191,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4184,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1383,(R (R Z5334 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2312,Z6500,Z2312,Z2312⟩,⟨(R u108 Z3114 108),(R (R Z7471 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z702,Z4468,Z702,Z702⟩,⟨Z1539,Z5463,Z1539,Z1539⟩,⟨(R (R Z2475 u40 40) u44 44),Z6721,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z722,Z4636,Z722,Z722⟩,⟨(R u88 Z1647 88),Z5583,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2532 113),Z6761,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z174,Z3649,Z174,Z174⟩,⟨Z960,(R (R Z4942 u22 22) u86 86),Z960,Z960⟩,⟨Z1894,Z5959,Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z7012,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1286,(R (R Z5083 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u106 Z2170 106),Z6204,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2991 u42 42),Z7257,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4277 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5362 u22 22) u86 86),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2356,Z6558,Z2356,Z2356⟩,⟨Z3194,(R (R Z7741 u40 40) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),Z4724,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u42 42),Z5707,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2549 49),(R (R Z6832 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z986 20),Z4975,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨(R u63 Z2808 63),(R (R Z7061 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,⟨(R u28 Z1302 28),Z5155,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2214 u44 44),Z6264,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3011 106),Z7287,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4305 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1482,(R (R Z5381 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2378,Z6628,Z2378,Z2378⟩,⟨(R Z3228 u118 118),(R (R Z7781 u40 40) u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R (R Z4789 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1796,Z5756,Z1796,Z1796⟩,⟨(R u113 Z2624 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z269,Z3758,Z269,Z269⟩,⟨(R Z1153 u24 24),Z5008,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6098,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2860,(R (R Z7155 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,⟨(R Z1335 u92 92),(R (R Z5318 u22 22) u86 86),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6344 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4392,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R (R Z5409 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2394,Z6672,Z2394,Z2394⟩,⟨(R u127 Z3257 127),(R Z7852 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4874,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1846 108),Z5807,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2679,Z6909,Z2679,Z2679⟩⟩,⟨⟨(R Z298 u86 86),Z3816,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5047,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2096,Z6148,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4257 u22 22) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1390 u92 92),(R (R Z5338 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z7587,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,Z4510,Z706,Z706⟩,⟨(R Z1548 u86 86),Z5512,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6731,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6769,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z182,Z3665,Z182,Z182⟩,⟨(R Z965 u84 84),(R (R Z4947 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1900,Z5972,Z1900,Z1900⟩,⟨(R u113 Z2744 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨(R u28 Z1290 28),(R (R Z5087 u22 22) u86 86),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6210,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z2997 106),(R Z7263 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4282 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R (R Z5367 u22 22) u86 86),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2363,Z6568,Z2363,Z2363⟩,⟨Z3198,(R (R Z7750 u40 40) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z754 79),Z4737,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z1755 106),Z5717,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2570 113),Z6840,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),Z4980,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1941,Z6052,Z1941,Z1941⟩,⟨(R u63 Z2824 63),(R (R Z7100 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4059 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1306,Z5164,Z1306,Z1306⟩,⟨(R u108 Z2224 108),Z6272,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3023 63),(R Z7292 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,(R (R Z4310 u22 22) u86 86),Z618,Z618⟩,⟨Z1492,(R (R Z5386 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2382,(R (R Z6640 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u63 Z3238 63),(R Z7813 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z787 79),(R (R Z4796 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,Z5760,Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6878,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3762,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u88 Z1159 88),Z5016,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1999 u40 40),Z6108,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7177,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z482 u42 42),Z4152,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1339,(R (R Z5325 u22 22) u86 86),Z1339,Z1339⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6412,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u28 Z3086 28),(R (R Z7382 u40 40) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z682,Z4432,Z682,Z682⟩,⟨Z1519,(R (R Z5413 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6700,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4909,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1853 108),Z5814,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2687,Z6921,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5053,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2107 u42 42),(R Z6164 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),Z7226,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z502,(R (R Z4261 u22 22) u86 86),Z502,Z502⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z5342 u22 22) u86 86),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2339,(R Z6526 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,Z4548,Z710,Z710⟩,⟨(R Z1552 u86 86),Z5520,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2511 49),Z6744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4698,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5623,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6777 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R Z190 u84 84),Z3680,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z4951 u22 22) u86 86),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1918,Z5996,Z1918,Z1918⟩,⟨Z2764,(R Z7034 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3882,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,Z5117,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6222,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3003 106),(R Z7270 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z562,(R (R Z4294 u22 22) u86 86),Z562,Z562⟩,⟨Z1452,(R (R Z5372 u22 22) u86 86),Z1452,Z1452⟩,⟨(R Z2370 u42 42),Z6580,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3213,Z7763,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),Z4747,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R Z2593 u118 118),Z6847,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z4988,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1948 u40 40),(R (R Z6074 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2840 127),Z7127,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1320,Z5186,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6310,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3036 63),Z7321,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4324,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5393 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u106 Z2386 106),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3249 127),(R (R Z7822 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z791 79),Z4816,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,Z5782,Z1817,Z1817⟩,⟨(R u20 Z2654 20),Z6882,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z284,Z3769,Z284,Z284⟩,⟨Z1171,Z5024,Z1171,Z1171⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u118 118),Z7182,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z486,Z4174,Z486,Z486⟩,⟨Z1355,(R (R Z5329 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u108 Z2288 108),(R Z6444 u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3105 108),Z7441,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z691,Z4454,Z691,Z691⟩,⟨Z1532,(R (R Z5417 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6712 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z150,Z3633,Z150,Z150⟩,⟨(R (R Z912 u84 84) u86 86),Z4916,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1860,Z5837,Z1860,Z1860⟩,⟨(R Z2696 u84 84),(R (R Z6964 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R (R Z5074 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u106 Z2116 106),Z6176,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2969,Z7247,Z2969,Z2969⟩⟩,⟨⟨Z512,(R (R Z4266 u22 22) u86 86),Z512,Z512⟩,⟨(R u28 Z1400 28),(R (R Z5350 u22 22) u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2343,Z6536,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z7698 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,Z4576,Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6749,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z719,Z4616,Z719,Z719⟩,⟨Z1606,Z5558,Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3642,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z922 20),(R (R Z4939 u22 22) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,Z5871,Z1879,Z1879⟩,⟨(R u49 Z2701 49),(R Z6999 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1282,(R (R Z5079 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6196,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2988 u42 42),Z7254,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4274 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5359 u22 22) u86 86),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2350,Z6546,Z2350,Z2350⟩,⟨Z3185,(R (R Z7717 u40 40) u104 104),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1733 u42 42),Z5668,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2546 49),Z6790,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z980 20),Z4968,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R Z2778 u22 22),Z7050,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z3980,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u28 Z1299 28),Z5148,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u106 Z2187 106),Z6244,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3008 106),(R (R Z7277 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4302 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1479,(R (R Z5378 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u106 Z2375 106),(R (R Z6604 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3225 u118 118),(R (R Z7776 u40 40) u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R (R Z4786 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6862,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3747,Z262,Z262⟩,⟨Z1141,Z5002,Z1141,Z1141⟩,⟨Z1968,Z6088,Z1968,Z1968⟩,⟨(R u127 Z2850 127),(R (R Z7145 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4126 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1331,(R (R Z5315 u22 22) u86 86),Z1331,Z1331⟩,⟨(R u108 Z2274 108),Z6334,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3051 127),Z7350,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4372,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5406 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u106 Z2391 106),(R Z6666 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3254 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4859,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1834,Z5794,Z1834,Z1834⟩,⟨(R u20 Z2667 20),(R Z6899 u118 118),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z295,Z3810,Z295,Z295⟩,⟨(R u88 Z1218 88),Z5034,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2029,(R (R Z6143 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z7192,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4186,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1387,(R (R Z5335 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2318,(R (R Z6505 u40 40) u104 104),Z2318,Z2318⟩,⟨(R Z3119 u92 92),(R (R (R Z7472 u40 40) u104 104) u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z703,Z4470,Z703,Z703⟩,⟨Z1542,Z5479,Z1542,Z1542⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6724 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z723,Z4644,Z723,Z723⟩,⟨(R Z1655 u92 92),Z5598,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2533 113),(R Z6762 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z176,Z3654,Z176,Z176⟩,⟨Z961,(R (R Z4943 u22 22) u86 86),Z961,Z961⟩,⟨Z1896,Z5960,Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z7014 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R (R Z5084 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u106 Z2171 106),(R (R Z6206 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2992,(R (R Z7258 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4278 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5363 u22 22) u86 86),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2357,(R Z6562 u118 118),Z2357,Z2357⟩,⟨Z3195,Z7744,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z35,Z35⟩,⟨(R u79 Z751 79),Z4732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1737 u42 42),Z5708,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2550 49),Z6836,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4976,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1932,Z6030,Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z7065,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1303 28),Z5156,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2215,(R (R Z6266 u40 40) u104 104),Z2215,Z2215⟩,⟨Z3013,(R Z7288 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4306 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,(R (R Z5382 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u106 Z2379 106),(R (R Z6631 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3229 u118 118),(R (R Z7799 u40 40) u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z768 15),(R (R Z4790 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1797,Z5757,Z1797,Z1797⟩,⟨(R u113 Z2632 113),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3759,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1154 u24 24),Z5010,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1975 u118 118),Z6100,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2880 u40 40),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z470,Z4136,Z470,Z470⟩,⟨(R Z1336 u92 92),(R (R Z5319 u22 22) u86 86),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6348,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3063 127),Z7361,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4404,Z669,Z669⟩,⟨Z1512,(R (R Z5410 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2398,(R Z6694 u118 118),Z2398,Z2398⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4903,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1847,Z5809,Z1847,Z1847⟩,⟨Z2681,(R (R Z6910 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u86 86),Z3817,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5049,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2102,Z6156,Z2102,Z2102⟩,⟨(R u113 Z2952 113),Z7198,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z499,(R (R Z4258 u22 22) u86 86),Z499,Z499⟩,⟨(R Z1392 u92 92),(R (R Z5339 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2330,Z6518,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,Z4534,Z707,Z707⟩,⟨Z1549,Z5517,Z1549,Z1549⟩,⟨(R u108 Z2493 108),Z6739,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z185,Z3666,Z185,Z185⟩,⟨(R Z966 u84 84),(R (R Z4948 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1901,Z5980,Z1901,Z1901⟩,⟨(R u113 Z2745 113),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1291 28),Z5106,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6212,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2998,Z7264,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4284 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u28 Z1413 28),(R (R Z5369 u22 22) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2364,Z6572,Z2364,Z2364⟩,⟨Z3200,(R (R Z7751 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z755 79),Z4738,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z1756 106),Z5720,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2571 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),Z4981,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1942,Z6062,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z7104,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4060 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨Z2230,Z6280,Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z7296,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4312 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,(R (R Z5387 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2383,(R (R Z6643 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u63 Z3241 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z788 79),(R (R Z4797 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,Z5766,Z1813,Z1813⟩,⟨(R u113 Z2636 113),(R Z6879 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨(R u88 Z1161 88),Z5018,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2001 u40 40),Z6110,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7178,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z483 u42 42),Z4160,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1340 u92 92),(R (R Z5326 u22 22) u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2285 108),Z6416,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3092 u44 44),Z7392,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z688,Z4436,Z688,Z688⟩,⟨Z1527,(R (R Z5414 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6702 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨Z864,Z4910,Z864,Z864⟩,⟨Z1854,Z5828,Z1854,Z1854⟩,⟨Z2690,(R (R Z6925 u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R Z2108 u42 42),Z6166,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z7241 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4262 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u28 Z1397 28),(R (R Z5343 u22 22) u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2340,(R Z6528 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,Z4550,Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5533,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6745,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3394,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),Z4704,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5648,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6778,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3682,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z973 20),Z4952,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1919,Z6000,Z1919,Z1919⟩,⟨Z2767,Z7043,Z2767,Z2767⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1295,Z5136,Z1295,Z1295⟩,⟨(R u106 Z2179 106),(R Z6226 u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3004,(R (R Z7272 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨Z565,(R (R Z4296 u22 22) u86 86),Z565,Z565⟩,⟨Z1465,(R (R Z5373 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2371 u42 42),Z6588,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3216,(R Z7764 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),Z4749,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1773,Z5724,Z1773,Z1773⟩,⟨Z2594,(R (R Z6849 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z244,Z3739,Z244,Z244⟩,⟨(R Z1072 u86 86),Z4989,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1950 u40 40),(R (R Z6075 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z7130 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5189,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6312,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3037 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4352,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5394 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u106 Z2387 106),(R (R Z6651 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3250 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4827,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1818,Z5783,Z1818,Z1818⟩,⟨(R u20 Z2660 20),(R Z6883 u118 118),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨Z286,Z3771,Z286,Z286⟩,⟨Z1174,Z5025,Z1174,Z1174⟩,⟨(R Z2024 u104 104),Z6128,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z7184,Z2912,Z2912⟩⟩,⟨⟨Z488,Z4176,Z488,Z488⟩,⟨Z1356,(R (R Z5330 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u108 Z2293 108),Z6448,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3108,(R (R Z7446 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨Z694,Z4456,Z694,Z694⟩,⟨Z1533,Z5418,Z1533,Z1533⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6713,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3635,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R Z913 u84 84) u86 86),Z4917,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 Z1864 108),Z5856,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2697 u84 84),(R (R Z6985 u40 40) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1262,(R (R Z5075 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2135,Z6184,Z2135,Z2135⟩,⟨Z2976,Z7248,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4268 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u28 Z1401 28),(R (R Z5351 u22 22) u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2344,Z6540,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4584,Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5551,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6753,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3300 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33334 ok33334)
