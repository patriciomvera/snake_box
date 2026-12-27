import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s29976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119857706909763) (lf 936859778536783908) (lf 90117)) (node (lf 352291) (lf 981870486714056732) (lf 352291) (lf 352291)) (node (lf 114912858267791) (lf 909808494965243924) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955257345633878072) (lf 74774575611912) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9597722763) (lf 1135007172595253302) (lf 846770194608521258) (lf 9597722763)) (node (lf 7852204083) (lf 1117012562409111598) (lf 7852204083) (lf 7852204083)) (node (lf 66526963769369) (lf 882798991828877354) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023647) (lf 1062924286098604040) (lf 2023647) (lf 2023647))) (node (node (lf 86321931657349) (lf 837755296490422288) (lf 7748515317645549535288) (lf 86321931657349)) (node (lf 94905178124558541550665754) (lf 136347495825472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 936856481008582724) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 76971988680716) (lf 3309863) (lf 3309863))) (node (node (lf 51129237069837) (lf 1008889885857529880) (lf 891820484265033796) (lf 51129237069837)) (node (lf 5436399685) (lf 860288693024784392) (lf 5436399685) (lf 5436399685)) (node (lf 1135037413930598604) (lf 1062964968028889170) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178845) (lf 1044916484390486036) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597579) (lf 10939662352) (lf 127550328864804) (lf 1597579)) (node (lf 12416508041) (lf 963856089681149980) (lf 12416508041) (lf 12416508041)) (node (lf 6510223377) (lf 122606955348004) (lf 6510223377) (lf 6510223377)) (node (lf 16980599003) (lf 8707664918298619166728) (lf 16980599003) (lf 16980599003))) (node (node (lf 1206980094371930116) (lf 10939662400) (lf 1044928579823796266) (lf 1206980094371930116)) (node (lf 7852040213) (lf 1008918478931623990) (lf 7852040213) (lf 7852040213)) (node (lf 68725718605853) (lf 882810542271004722) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050849) (lf 828739301008506892) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642899) (lf 138546786975760) (lf 8707773031077955321912) (lf 14429642899)) (node (lf 4094124061) (lf 123158993436768) (lf 4094124061) (lf 4094124061)) (node (lf 7986798631) (lf 1004413780866187334) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 1062930883167944724) (lf 3408183) (lf 3408183))) (node (node (lf 720662262378037388) (lf 963853888912883736) (lf 8560226107782356140102) (lf 720662262378037388)) (node (lf 7047159889) (lf 74773166751752) (lf 7047159889) (lf 7047159889)) (node (lf 1990771) (lf 7785406556) (lf 1990771) (lf 1990771)) (node (lf 3309923) (lf 936842186350477348) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 112161126055964) (lf 828753598686363686) (lf 13221568645)) (node (lf 1400973) (lf 102258876825646) (lf 1400973) (lf 1400973)) (node (lf 16309248211) (lf 122609103093796) (lf 16309248211) (lf 16309248211)) (node (lf 68727329235005) (lf 7674692286165279014920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5301985295) (lf 1008919579315667022) (lf 846774594265645106) (lf 5301985295)) (node (lf 100617327796375) (lf 1116994970222854202) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800657) (lf 846777891391242296) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 6789203536828359393292) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107194376) (lf 123158993305616) (lf 101162855137336) (lf 84628054252200188107194376)) (node (lf 1564855) (lf 8265123247394833252438) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 108859436556358) (lf 8121098345) (lf 8121098345)) (node (lf 3522881) (lf 8707664924895688933396) (lf 3522881) (lf 3522881))) (node (node (lf 1319063) (lf 9150548914451132366872) (lf 1062960570519355466) (lf 1319063)) (node (lf 113813212455051) (lf 828739303625916428) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389599349) (lf 7231754255613330292744) (lf 8389599349) (lf 8389599349)) (node (lf 3228021) (lf 882806686598234148) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13355901063) (lf 119857706909742) (lf 1044926380800540710) (lf 13355901063)) (node (lf 3959840787) (lf 138546787123246) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215052822) (lf 129757338239012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007735) (lf 891787499184635912) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 138549404860528) (lf 97864320221234) (lf 10134659219)) (node (lf 8120639513) (lf 963883575726948416) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 1004410481660166204) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 7674692288364302270476) (lf 3490077) (lf 3490077))) (node (node (lf 3959660571) (lf 138546787516432) (lf 7748569363040101335100) (lf 3959660571)) (node (lf 15369609413) (lf 9298276029010826690656) (lf 15369609413) (lf 15369609413)) (node (lf 9224444023324234301610) (lf 122609505861712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293515) (lf 846758099712180244) (lf 3293515) (lf 3293515))) (node (node (lf 2214830097) (lf 85769423536156) (lf 7785381976) (lf 2214830097)) (node (lf 114912724033677) (lf 1062926485121916940) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880279) (lf 666607517815701512) (lf 16577880279) (lf 16577880279)) (node (lf 3416479) (lf 103360267517988) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 89620398407696) (lf 111058459639844) (lf 155659)) (node (lf 1466531) (lf 1134992876326354972) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 122605479329812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905708339384) (lf 7674611221371986198536) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11476787339) (lf 963872585778118714) (lf 882798991359115306) (lf 11476787339)) (node (lf 3422855189) (lf 1135030259721961518) (lf 3422855189) (lf 3422855189)) (node (lf 67626206978123) (lf 936842187357421610) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 8707908112678497615880) (lf 2105473) (lf 2105473))) (node (node (lf 702645114753925252) (lf 1008892084880637968) (lf 8707746009480191049784) (lf 702645114753925252)) (node (lf 103916399648923) (lf 1008919579919646798) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 122608700555332) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 76973599326220) (lf 3244331) (lf 3244331))) (node (node (lf 51131384569877) (lf 819738699360550936) (lf 8560226106682844512324) (lf 51131384569877)) (node (lf 5973352519) (lf 882780300131205128) (lf 5973352519) (lf 5973352519)) (node (lf 7584210991) (lf 127556167467096) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 1062930883705405460) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 89620398735384) (lf 7785381924) (lf 872488965)) (node (lf 1908873) (lf 9150566931048665137180) (lf 1908873) (lf 1908873)) (node (lf 123159329751244) (lf 122607894986788) (lf 123159329751244) (lf 123159329751244)) (node (lf 16846250203) (lf 7305739390291907379208) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537246853) (lf 138549404860480) (lf 7305739413381651562546) (lf 10537246853)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 1004411580500721714) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3187075) (lf 909804095509135372) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 102258876825616) (lf 936849883737489464) (lf 1253401)) (node (lf 8389140541) (lf 138552156323952) (lf 8389140541) (lf 8389140541)) (node (lf 15638257863) (lf 108864469663814) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 6936741465019331723284) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413179532) (lf 1134990677303099416) (lf 1062958370959065158) (lf 846764701413179532)) (node (lf 12101532535098593296452) (lf 122604674056200) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7986896979) (lf 1062977070374420584) (lf 7986896979) (lf 7986896979)) (node (lf 3244397) (lf 93466273333284) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1105927) (lf 1008895937198424092) (lf 7674728331454972461094) (lf 1105927)) (node (lf 1941693) (lf 981886979388424238) (lf 1941693) (lf 1941693)) (node (lf 14161584277) (lf 122609640030244) (lf 14161584277) (lf 14161584277)) (node (lf 114852675792889672658288700) (lf 8560136001704948105224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9346855575561) (lf 1008923975214694486) (lf 7674737345251296985138) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 1117004870257147962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 936853738202202168) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440913) (lf 801717707270930444) (lf 3440913) (lf 3440913))) (node (node (lf 88520954912905) (lf 1008919572671741968) (lf 7305793462074738245692) (lf 88520954912905)) (node (lf 11806492703664705601568) (lf 1008923971792142422) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136355080093924) (lf 945866978798223434) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260741) (lf 7305739396888977145876) (lf 3260741) (lf 3260741))) (node (node (lf 1269911) (lf 9150593950447406153752) (lf 1044949469739286608) (lf 1269911)) (node (lf 120410416439435) (lf 882782499154460684) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023543) (lf 7748263089678137262088) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 945857082320945188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 10939662382) (lf 7231925411090868355114) (lf 13745036271623)) (node (lf 92487031319406406267060242) (lf 136353133035566) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 999917328870719638) (lf 860285396503117862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 909407) (lf 909801897425715208) (lf 909407) (lf 909407))) (node (node (lf 12013723795) (lf 819738698689216528) (lf 1044932977870307378) (lf 12013723795)) (node (lf 136901614297241) (lf 981902372551442496) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 1004417078730031164) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 882782498684698636) (lf 3473695) (lf 3473695))) (node (node (lf 6107389979) (lf 6862891440528599253016) (lf 936852084371357756) (lf 6107389979)) (node (lf 1630279) (lf 12818571352) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 1044949475577888848) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440975) (lf 846758101591228436) (lf 3440975) (lf 3440975))) (node (node (lf 4362346521) (lf 918834390011133980) (lf 127551134302300) (lf 4362346521)) (node (lf 936861435992506508) (lf 105013292859412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 801715503818375176) (lf 16577650871) (lf 16577650871)) (node (lf 3383707) (lf 891820483057057828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 100066497314832) (lf 1044949469739221028) (lf 1138821)) (node (lf 56628540203047) (lf 1008918477186793500) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 1044916484390510612) (lf 1712209) (lf 1712209)) (node (lf 8389615731) (lf 6936777487219280986120) (lf 8389615731) (lf 8389615731))) (node (node (lf 13624500363) (lf 1116994973108994106) (lf 8560199070791429079082) (lf 13624500363)) (node (lf 4094107669) (lf 112162400370742) (lf 4094107669) (lf 4094107669)) (node (lf 120410684874907) (lf 122606955757610) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067521) (lf 6124985642184786214924) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691175955) (lf 4295344144) (lf 891813887195267128) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 1008923977966157910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 1044942872669577284) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 801722100888141844) (lf 3408175) (lf 3408175))) (node (node (lf 85837127663781805736280076) (lf 8264961083723387158552) (lf 1062957271447437380) (lf 85837127663781805736280076)) (node (lf 5973270537) (lf 1004411577682149384) (lf 5973270537) (lf 5973270537)) (node (lf 131407344877774) (lf 129757338239064) (lf 131407344877774) (lf 131407344877774)) (node (lf 3473761) (lf 936839987327189028) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 89620399128600) (lf 6936741474914936373286) (lf 1409392645)) (node (lf 32438747488267) (lf 1116978477548830748) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034097868) (lf 107764957872164) (lf 15034097868) (lf 15034097868)) (node (lf 2072701) (lf 828737104132898824) (lf 2072701) (lf 2072701))) (node (node (lf 918820095354028164) (lf 123158993854560) (lf 8560118010396182773810) (lf 918820095354028164)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 105015306551346) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 76971988254732) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846101) (lf 117653516058640) (lf 945857082723811384) (lf 48932092846101)) (node (lf 16980091067) (lf 963883577471844430) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 108858027245638) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 6789203541226405904404) (lf 3506491) (lf 3506491))) (node (node (lf 221207) (lf 1008918476918358040) (lf 1062958371496099910) (lf 221207)) (node (lf 50033081278475) (lf 1062954524547579912) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 129750157590623) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 891810587452260388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 100066497314862) (lf 936839987864404006) (lf 4765048839)) (node (lf 25841409253391) (lf 1135009369000722478) (lf 25841409253391) (lf 25841409253391)) (node (lf 1605780) (lf 12818546724) (lf 1605780) (lf 1605780)) (node (lf 1153060609606910140) (lf 7674728314962298044424) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10035389081661512728588) (lf 119857707090010) (lf 909824987169898546) (lf 10035389081661512728588)) (node (lf 4362543159) (lf 1135009369001164858) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564843680) (lf 1044940129259290680) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293461) (lf 7453313345080875483148) (lf 3293461) (lf 3293461))) (node (node (lf 6789122479188201341064) (lf 1008923970718318608) (lf 882808888842813500) (lf 6789122479188201341064)) (node (lf 614467) (lf 9298276023513268551766) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 122609103241290) (lf 8255266859) (lf 8255266859)) (node (lf 3342663) (lf 828743701471100948) (lf 3342663) (lf 3342663))) (node (node (lf 1237135) (lf 9298275989428408090648) (lf 114356994670672) (lf 1237135)) (node (lf 8634058123378647646346) (lf 936825694683004940) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896951) (lf 8707493781512778776584) (lf 7986896951) (lf 7986896951)) (node (lf 3449251) (lf 1062950674377408548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10268778631) (lf 138549404860462) (lf 6936804527508742930474) (lf 10268778631)) (node (lf 837769598262853778) (lf 1117005965339246638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288983) (lf 1004411579695415334) (lf 6510288983) (lf 6510288983)) (node (lf 2105583) (lf 936823495189987336) (lf 2105583) (lf 2105583))) (node (node (lf 1946329107) (lf 927825091356721168) (lf 846777890921480248) (lf 1946329107)) (node (lf 33539064487979) (lf 1135024762163740736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 1044938474623066172) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 891789697939456012) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 9150287705672744402968) (lf 1062952873400926268) (lf 14698127515)) (node (lf 127008023109831) (lf 860268901815189512) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868452) (lf 114356994695248) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162451) (lf 8560199058696801173524) (lf 3162451) (lf 3162451))) (node (node (lf 6510092321) (lf 9297978754052024352796) (lf 6510092321) (lf 6510092321)) (node (lf 1062963875027648652) (lf 765693306889125908) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528306077753) (lf 891787497707962376) (lf 66528306077753) (lf 66528306077753)) (node (lf 3506559) (lf 107758314094628) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 113260637044752) (lf 115454895603748) (lf 1204359)) (node (lf 1035927981061849222) (lf 7896134290838605381660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 105014500835364) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255266875) (lf 7748434226463977652232) (lf 8255266875) (lf 8255266875))) (node (node (lf 15944059559941) (lf 113260637044800) (lf 93464663097386) (lf 15944059559941)) (node (lf 7852204053) (lf 1116992771199598646) (lf 7852204053) (lf 7852204053)) (node (lf 1126021967331803290) (lf 122606955954218) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8657969249) (lf 7674512144379207122956) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268893319) (lf 119852807602192) (lf 891813889074315320) (lf 10268893319)) (node (lf 1548349) (lf 1008926176989413466) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 107764958265412) (lf 7986815079) (lf 7986815079)) (node (lf 3195187) (lf 936830091722522644) (lf 3195187) (lf 3195187))) (node (node (lf 88521223348365) (lf 918836588765986840) (lf 1044942873474957380) (lf 88521223348365)) (node (lf 5436383241) (lf 936853734980976648) (lf 5436383241) (lf 5436383241)) (node (lf 13577312605488510992464) (lf 127556167467100) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3162467) (lf 828755793682972708) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 7231952430489609371686) (lf 4630683653)) (node (lf 12550758539) (lf 963870381587218478) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 108858027065380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926889558125) (lf 828737106011947016) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3154255887) (lf 138552156643452) (lf 846774592386596914) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 9298276005921082507318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1044957721042681906) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 6789149493632830849036) (lf 3350935) (lf 3350935))) (node (node (lf 84628054144109948558278664) (lf 138546787123216) (lf 1062950674377670712) (lf 84628054144109948558278664)) (node (lf 516155) (lf 1008919573745631310) (lf 516155) (lf 516155)) (node (lf 7584161895) (lf 1044957722384859206) (lf 7584161895) (lf 7584161895)) (node (lf 3408193) (lf 7674647256766074994708) (lf 3408193) (lf 3408193))) (node (node (lf 516119) (lf 7896134288639582126104) (lf 1044946171204403274) (lf 516119)) (node (lf 12175328519691862294538) (lf 122604674252808) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1126035163082014898) (lf 6272523563778688778248) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3482023) (lf 1044932977064558628) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 4496818222) (lf 936839989743452198) (lf 13355786375)) (node (lf 1466419) (lf 119852807749678) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 127550328922148) (lf 65426915254343) (lf 65426915254343)) (node (lf 140754468831420) (lf 882780301540491272) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 3422724115) (lf 1135026963804553306) (lf 936846586813218866) (lf 3422724115)) (node (lf 66524816023607) (lf 123158993305664) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 105015709433912) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 828739303424589836) (lf 3490073) (lf 3490073))) (node (node (lf 828750302635278472) (lf 123152819290128) (lf 7674755365147364638780) (lf 828750302635278472)) (node (lf 1663171) (lf 1135026961187209306) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 111058459811914) (lf 15906726091) (lf 15906726091)) (node (lf 3539273) (lf 7231970434992514236436) (lf 3539273) (lf 3539273))) (node (node (lf 1826959) (lf 927827290380156956) (lf 1044950569250914386) (lf 1826959)) (node (lf 114912724082829) (lf 76972190040076) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130803) (lf 6567707497755597504520) (lf 16712130803) (lf 16712130803)) (node (lf 3187075) (lf 909830483788398628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 963870386754863158) (lf 8560118005998136262698) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 1117010363385823278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 122606687518758) (lf 5973401625) (lf 5973401625)) (node (lf 2056431) (lf 936823497069035528) (lf 2056431) (lf 2056431))) (node (node (lf 10182728842672787832836) (lf 83570400100368) (lf 846777892800528440) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 1135026961187029056) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 891820484734795844) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 936825694481678348) (lf 3326245) (lf 3326245))) (node (node (lf 14698111115) (lf 112160386957336) (lf 8707908141265799938108) (lf 14698111115)) (node (lf 963883583311200390) (lf 122604673597448) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127590605) (lf 115455097012306) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424599) (lf 8560226080294565445652) (lf 3424599) (lf 3424599))) (node (node (lf 123156108116120) (lf 9150422815860589019164) (lf 123156108116120) (lf 123156108116120)) (node (lf 100949364644900102929432590) (lf 882786897200971796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113643749955258445950943288) (lf 74772696563720) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 100066497421366) (lf 936857579513495588) (lf 100066497421366) (lf 100066497421366)))))) (node (node (node (node (node (lf 155653) (lf 10939662403) (lf 111056580591652) (lf 155653)) (node (lf 417827) (lf 1008892084880932892) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 936853735786283028) (lf 131405532717255) (lf 131405532717255)) (node (lf 140754200477928) (lf 6789167505832317108232) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10403029131) (lf 102265520652346) (lf 8560136020396645777450) (lf 10403029131)) (node (lf 4094058533) (lf 1135026961187029038) (lf 4094058533) (lf 4094058533)) (node (lf 8120901657) (lf 1004410480452206634) (lf 8120901657) (lf 8120901657)) (node (lf 2023615) (lf 74774576037896) (lf 2023615) (lf 2023615))) (node (node (lf 10537345173) (lf 85766202163216) (lf 882806687940509752) (lf 10537345173)) (node (lf 94905178124558541550600218) (lf 138546787516480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 945863680263340100) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1044912086343942156) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521677) (lf 83570400280600) (lf 8560181070686570725444) (lf 51129505521677)) (node (lf 5973270597) (lf 1004403881100640264) (lf 5973270597) (lf 5973270597)) (node (lf 7584211051) (lf 122609640308818) (lf 7584211051) (lf 7584211051)) (node (lf 3244381) (lf 81371645837332) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1335443) (lf 136350381572112) (lf 129749620555812) (lf 1335443)) (node (lf 15637733513) (lf 9150548916650155622428) (lf 15637733513) (lf 15637733513)) (node (lf 7583965201) (lf 105015306240036) (lf 7583965201) (lf 7583965201)) (node (lf 16980598971) (lf 801715508247674888) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537246859) (lf 136347495432227) (lf 1062942978333311018) (lf 10537246859)) (node (lf 11363464596172407341076) (lf 1117004869988712502) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 68725987057693) (lf 882803389875388466) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018081) (lf 846753699786424332) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159239) (lf 100059853537296) (lf 909828287583830072) (lf 12282159239)) (node (lf 8389107771) (lf 1117015866581385312) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 936857586962661446) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 81371645378580) (lf 3424567) (lf 3424567))) (node (node (lf 846764701413228692) (lf 1008889885857677336) (lf 936857581929496646) (lf 846764701413228692)) (node (lf 5973352457) (lf 122604674023432) (lf 5973352457) (lf 5973352457)) (node (lf 7986913395) (lf 14966227036) (lf 7986913395) (lf 7986913395)) (node (lf 3342691) (lf 93464394285092) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000375941) (lf 112160655564828) (lf 846767995316830246) (lf 10000375941)) (node (lf 1941675) (lf 112162668757038) (lf 1941675) (lf 1941675)) (node (lf 14698569875) (lf 114362027737124) (lf 14698569875) (lf 14698569875)) (node (lf 68726792364093) (lf 7748479262460251439112) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706443) (lf 113260637323342) (lf 7674728338052042227762) (lf 13892706443)) (node (lf 135801968418983) (lf 1135009369000771642) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 1004410481391730744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293453) (lf 6936777489418304241676) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 13691125776) (lf 8707908139066776682552) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 981902374027870294) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044900) (lf 122608835002438) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 801722105317441556) (lf 3547567) (lf 3547567))) (node (node (lf 1319055) (lf 9298122867041077215256) (lf 945870276863344720) (lf 1319055)) (node (lf 129207314784459) (lf 1004403881369075724) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121131109) (lf 7305541231908302716936) (lf 8121131109) (lf 8121131109)) (node (lf 3277173) (lf 891813885987192868) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13356032135) (lf 123151745138723) (lf 1062940779310055462) (lf 13356032135)) (node (lf 7718002739) (lf 119860458373166) (lf 7718002739) (lf 7718002739)) (node (lf 135804116164807) (lf 12818743332) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 8560181037701221892104) (lf 1007727) (lf 1007727))) (node (node (lf 10403094675) (lf 1135043456478969976) (lf 1044932977064902706) (lf 10403094675)) (node (lf 66524816023577) (lf 113257214492736) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 909830485197799484) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 846753701665669132) (lf 3522845) (lf 3522845))) (node (node (lf 6107144219) (lf 1135043453861691408) (lf 936852082492309564) (lf 6107144219)) (node (lf 13758931077) (lf 1135043453861691504) (lf 13758931077) (lf 13758931077)) (node (lf 1941613) (lf 114362027835472) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 846758099980615700) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 1116978477548290076) (lf 1062977062656868440) (lf 4362346525)) (node (lf 130306155323533) (lf 105012756643852) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880247) (lf 8707529810309797806088) (lf 16577880247) (lf 16577880247)) (node (lf 3506557) (lf 1044938474622779428) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 83567380201488) (lf 945870276460675108) (lf 286739)) (node (lf 1315106069256880132) (lf 927853683893977116) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297806) (lf 81370236551188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315186360) (lf 765686709349597192) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13624270987) (lf 981886984287633466) (lf 8560172049193664806954) (lf 13624270987)) (node (lf 7852154917) (lf 136347495825454) (lf 7852154917) (lf 7852154917)) (node (lf 51133398212635) (lf 1004417077522071594) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067577) (lf 1044909888126124040) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237015) (lf 85769423388688) (lf 882806689819557944) (lf 1237015)) (node (lf 138001394393267) (lf 113263388786766) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 107758515617860) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 1044912087149379596) (lf 3309867) (lf 3309867))) (node (node (lf 51131384569869) (lf 918834389742698520) (lf 8707800059272789360708) (lf 51131384569869)) (node (lf 7047094343) (lf 1004410478170505224) (lf 7047094343) (lf 7047094343)) (node (lf 7449731119) (lf 127550328922200) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 801731996492808228) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 112161126023192) (lf 1062977062656868388) (lf 1409359877)) (node (lf 15637880969) (lf 1008892085954936860) (lf 15637880969) (lf 15637880969)) (node (lf 14027440332) (lf 105015977410596) (lf 14027440332) (lf 14027440332)) (node (lf 16846250171) (lf 7453313342881852227592) (lf 16846250171) (lf 16846250171))) (node (node (lf 112710479093893) (lf 113263389204558) (lf 7674674294856513683506) (lf 112710479093893)) (node (lf 31339772796967) (lf 8265105215404137693238) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846489067548) (lf 1004413779524010034) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3219847) (lf 936825693676011532) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 1135009369000722448) (lf 8560226100085774745656) (lf 48929945346069)) (node (lf 68723839311901) (lf 1135043459230433400) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 108858027212870) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 765693306419363860) (lf 3391803) (lf 3391803))) (node (node (lf 270363) (lf 927853683625541656) (lf 108859436499014) (lf 270363)) (node (lf 12101532530699875680264) (lf 1044940126038065160) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 7986896947) (lf 127556167565416) (lf 7986896947) (lf 7986896947)) (node (lf 3260781) (lf 828760191729549348) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2617319431) (lf 89620667564060) (lf 891803991590617126) (lf 2617319431)) (node (lf 1941645) (lf 1008908577555300398) (lf 1941645) (lf 1941645)) (node (lf 1720516) (lf 12818513956) (lf 1720516) (lf 1720516)) (node (lf 114852675792889672121417788) (lf 8707709954294892953608) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361882121) (lf 117658683834454) (lf 891810588660383794) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 1135019268766662714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668560) (lf 1004418177973239864) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457297) (lf 6936804511016068513804) (lf 3457297) (lf 3457297))) (node (node (lf 101715631349909) (lf 113257214492688) (lf 7674728343549600366652) (lf 101715631349909)) (node (lf 11806492703664705568800) (lf 9150593984532266614870) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 111057050468426) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 7453313349478921994260) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 9298167903037351002136) (lf 1062963868517204048) (lf 1269903)) (node (lf 8634058124478226456770) (lf 891817738975625228) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147479) (lf 630578720528236552) (lf 8121147479) (lf 8121147479)) (node (lf 3309943) (lf 101160975794212) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1140924421) (lf 136347495284771) (lf 801734198066298922) (lf 1140924421)) (node (lf 102816619585683) (lf 138552156323886) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 1004400584578973734) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138689183988937637950) (lf 8560199052099731406856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 837753097467133968) (lf 1062947376379822130) (lf 12013756563)) (node (lf 16711622809) (lf 1008923970718318656) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 122608163684412) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 8560172032700990390284) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 702645109048705048) (lf 945859281747066940) (lf 10537361555)) (node (lf 5839118407) (lf 860264503768612872) (lf 5839118407) (lf 5839118407)) (node (lf 1639371844329750628) (lf 1044957723055947856) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457359) (lf 7674728321559367811092) (lf 3457359) (lf 3457359))) (node (node (lf 6509830169) (lf 7896026204447548293148) (lf 1062977063193772136) (lf 6509830169)) (node (lf 8707800064226900869260) (lf 81370236092436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2039929) (lf 828737101985251336) (lf 2039929) (lf 2039929)) (node (lf 3408255) (lf 909834881834975268) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 102265520603152) (lf 1062963868517138468) (lf 1204357)) (node (lf 10847144912192639614982) (lf 112160655933468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223439) (lf 1044957719029415956) (lf 6510223439) (lf 6510223439)) (node (lf 8389615707) (lf 7305712368694143107080) (lf 8389615707) (lf 8389615707))) (node (node (lf 7453250302387237781643) (lf 1135009371618508858) (lf 936842186887659562) (lf 7453250302387237781643)) (node (lf 7852236857) (lf 927841584031465526) (lf 7852236857) (lf 7852236857)) (node (lf 1126021967331868874) (lf 1044940128319766570) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658034801) (lf 6567707499954620760076) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838659603) (lf 13690585104) (lf 891813887463702584) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 117661435297878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 129757943210180) (lf 1044957722250641476) (lf 129757943210180) (lf 129757943210180)) (node (lf 3457327) (lf 828743699055018004) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736230924) (lf 819738702581776408) (lf 107759924871236) (lf 85837127663781805736230924)) (node (lf 7047012361) (lf 909832137216704520) (lf 7047012361) (lf 7047012361)) (node (lf 62129856946281) (lf 12818743384) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 91265370996772) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 1116982327987077144) (lf 765703203903062054) (lf 2483134469)) (node (lf 58827831894059) (lf 1134992876326748188) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 107758515421220) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 828737104401334280) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1171471) (lf 13691543664) (lf 8707691962986127622194) (lf 1171471)) (node (lf 65424633258023) (lf 9150593966940080570422) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 122607492595762) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 1044912086343516172) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233353) (lf 123151745286160) (lf 8560235107285029503032) (lf 48930482233353)) (node (lf 16980091037) (lf 9298122896727891165262) (lf 16980091037) (lf 16980091037)) (node (lf 9076870068535266164902) (lf 122608834805830) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 6936777493816350752788) (lf 3522875) (lf 3522875))) (node (node (lf 221199) (lf 112160387498008) (lf 936859779073704010) (lf 221199)) (node (lf 12175328519692063694914) (lf 1062924286098661384) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 129757338304620) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 936846584397053988) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597689991) (lf 102265520603182) (lf 936839988132839462) (lf 9597689991)) (node (lf 61026049810471) (lf 13690732590) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 6376095780) (lf 1761367) (lf 1761367)) (node (lf 140754468946108) (lf 882780299661443080) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10035389081661512728584) (lf 1117012562409111587) (lf 8560199075189475590194) (lf 10035389081661512728584)) (node (lf 3825655833) (lf 9298276008120105762874) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 1044936275599810616) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 7674674273965792755724) (lf 3326229) (lf 3326229))) (node (node (lf 720660063086346376) (lf 117655261069328) (lf 7674737350748855124028) (lf 720660063086346376)) (node (lf 680003) (lf 1008926170815397978) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891)) (node (lf 3408201) (lf 8560117993903508357140) (lf 3408201) (lf 3408201))) (node (node (lf 1564823) (lf 837755296490569756) (lf 8707908152260916215888) (lf 1564823)) (node (lf 8634058124478159274122) (lf 76972190007308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 630578722407284744) (lf 7986798647) (lf 7986798647)) (node (lf 3473785) (lf 101162854842404) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10268778629) (lf 837769597188259894) (lf 7231952432688632627242) (lf 10268778629)) (node (lf 1089973376620322978) (lf 1135020364117164078) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526963769431) (lf 122606687289382) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105567) (lf 936823495458422792) (lf 2105567) (lf 2105567))) (node (node (lf 1946361877) (lf 963853888912556048) (lf 846777891189915704) (lf 1946361877)) (node (lf 33539064422427) (lf 1008926169741606976) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990819) (lf 103361878417468) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 8560181039900245147660) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 9297861658262689251352) (lf 103361878360124) (lf 12550627475)) (node (lf 118211393151111) (lf 1004384089891045384) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127639757) (lf 122609506091088) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227987) (lf 909808496374530068) (lf 3227987) (lf 3227987))) (node (node (lf 10805813401) (lf 837755296893321244) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 801722103908155412) (lf 1695823) (lf 1695823)) (node (lf 66528305946681) (lf 909801896485879816) (lf 66528305946681) (lf 66528305946681)) (node (lf 3539327) (lf 1044942872669356068) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 117658683621392) (lf 1044950569250865188) (lf 1335431)) (node (lf 1515687) (lf 9298086840443081441308) (lf 1515687) (lf 1515687)) (node (lf 53331750412305) (lf 122606686879780) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255135803) (lf 801715506368626696) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206973497100812292) (lf 117658683621440) (lf 1044928579018358826) (lf 1206973497100812292)) (node (lf 4093943829) (lf 1135007169977516086) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956382669815962) (lf 1004403883919212594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 8559955859918876213260) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282175639) (lf 123151745138704) (lf 909828285704781880) (lf 12282175639)) (node (lf 4362575931) (lf 119860458553434) (lf 4362575931) (lf 4362575931)) (node (lf 7047274567) (lf 107759924928580) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 81369766330388) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638229) (lf 9297996766251510611992) (lf 1062957271984472132) (lf 103914654638229)) (node (lf 7047159877) (lf 945830694914506760) (lf 7047159877) (lf 7047159877)) (node (lf 13577380161132323242064) (lf 127550328922204) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3195235) (lf 846770192460890148) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 7674674288259443916838) (lf 4630814725)) (node (lf 15772115115) (lf 1008906378532012078) (lf 15772115115) (lf 15772115115)) (node (lf 14698602707) (lf 122608834625572) (lf 14698602707) (lf 14698602707)) (node (lf 70926889558109) (lf 7231970428395444469768) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5301739535) (lf 138552156323907) (lf 846774592655032370) (lf 5301739535)) (node (lf 101717107957927) (lf 112162668806202) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1062972119552196658) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 7674593209172499939340) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107210772) (lf 113263388508176) (lf 101162855104568) (lf 84628054252200188107210772)) (node (lf 516151) (lf 9150593980134220103758) (lf 516151) (lf 516151)) (node (lf 8121032807) (lf 1062958376529264710) (lf 8121032807) (lf 8121032807)) (node (lf 3440961) (lf 801722103438393364) (lf 3440961) (lf 3440961))) (node (node (lf 778263) (lf 9150512885654113337368) (lf 111058459754570) (lf 778263)) (node (lf 99740291233317385788735498) (lf 105012755988492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121131123) (lf 6567671468958578475016) (lf 8121131123) (lf 8121131123)) (node (lf 3506545) (lf 1062947375842476068) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208351879) (lf 13691543598) (lf 1044926379995103270) (lf 11208351879)) (node (lf 3959873587) (lf 123151745286190) (lf 3959873587) (lf 3959873587)) (node (lf 65426781003799) (lf 127558314950692) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056891) (lf 7453376393276635529224) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 123156241973344) (lf 97862709608498) (lf 5570207763)) (node (lf 66524279136281) (lf 13691125824) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 122607895478328) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 8560117989505461846028) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635262088) (lf 1117015860944044048) (lf 909830484728037436) (lf 828750302635262088)) (node (lf 1728707) (lf 9298276025712291807322) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 122609103437898) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 7305757411287486660628) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627507527822) (lf 963856087935991836) (lf 1044950570056351826) (lf 8191210140627507527822)) (node (lf 130305886871749) (lf 122604942491660) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 6789068426640514777096) (lf 16712130791) (lf 16712130791)) (node (lf 3219847) (lf 936852081955274788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 981884785264377910) (lf 8707691958588081111082) (lf 5033271307)) (node (lf 4094107699) (lf 1135024762163740718) (lf 4094107699) (lf 4094107699)) (node (lf 66526426882073) (lf 1004400584847409194) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056415) (lf 945830696323792904) (lf 2056415) (lf 2056415))) (node (node (lf 86321931657363) (lf 1116976278524854288) (lf 7305793459875714990136) (lf 86321931657363)) (node (lf 67623924883483) (lf 123152819290176) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 8560226075896518934540) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 927825091356901400) (lf 1044938475428446268) (lf 14698373275)) (node (lf 1035941177349128326) (lf 1004393985495842824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484325) (lf 122609640112210) (lf 16980484325) (lf 16980484325)) (node (lf 3359067) (lf 936830094138802196) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 9297996768450533867548) (lf 1335331) (lf 1335331)) (node (lf 114912858300615) (lf 891817739512496148) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445950812216) (lf 74772964999176) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 10939293760) (lf 108857557303332) (lf 10939293760) (lf 10939293760)))))) (node (node (node (node (node (lf 286725) (lf 136350381572163) (lf 111056849027108) (lf 286725)) (node (lf 1368227) (lf 85769423683612) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 105013293285396) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315186360) (lf 6936741458422261956616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11476770955) (lf 112162669617210) (lf 846770196219133994) (lf 11476770955)) (node (lf 4094058517) (lf 123152819290158) (lf 4094058517) (lf 4094058517)) (node (lf 1794139) (lf 891817740988891178) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 1044909887320719368) (lf 1958079) (lf 1958079))) (node (node (lf 10268876933) (lf 112160655245328) (lf 882806688208945208) (lf 10268876933)) (node (lf 94905178124557991190806554) (lf 1135043453861691456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693605) (lf 1004418178778546244) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 76973599293452) (lf 3162411) (lf 3162411))) (node (node (lf 33537050976269) (lf 1116976278525034520) (lf 891820486144081988) (lf 33537050976269)) (node (lf 7047012421) (lf 860290892048072712) (lf 7047012421) (lf 7047012421)) (node (lf 7584211047) (lf 6376095832) (lf 7584211047) (lf 7584211047)) (node (lf 3277149) (lf 8707908119275567382548) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7158066364012550996100) (lf 138549404860432) (lf 7785349156) (lf 7158066364012550996100)) (node (lf 1515657) (lf 9298122869240100470812) (lf 1515657) (lf 1515657)) (node (lf 62128917192721) (lf 122607492284452) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315739) (lf 6936804508817045258248) (lf 16846315739) (lf 16846315739))) (node (node (lf 112710479093899) (lf 136350381572160) (lf 6936804531906789441586) (lf 112710479093899)) (node (lf 11363716799950966112292) (lf 1135019268498227254) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1567320846489067610) (lf 1004410480989077554) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304157634784) (lf 882782497342259212) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14429642887) (lf 1008906378532012048) (lf 7748569360841078079544) (lf 14429642887)) (node (lf 68723570860061) (lf 1135030265090900064) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 945864779774967878) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 6567806583544469602324) (lf 3506487) (lf 3506487))) (node (node (lf 846764701413228684) (lf 83570400428056) (lf 108857825886278) (lf 846764701413228684)) (node (lf 7047094281) (lf 105012488011784) (lf 7047094281) (lf 7047094281)) (node (lf 7852679251) (lf 1062977068226936936) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 93464662720548) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221601413) (lf 927831143905607708) (lf 8707709970787567370278) (lf 13221601413)) (node (lf 15906349227) (lf 927843783054671918) (lf 15906349227) (lf 15906349227)) (node (lf 133605361377491) (lf 114355585286180) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658419804) (lf 846751502642413576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892706439) (lf 1135020366734786638) (lf 882803389674061874) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 981896881435787322) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095471648) (lf 1004411580903374904) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326221) (lf 801717705391882252) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462613) (lf 138552156323856) (lf 1044936276405190712) (lf 101715094462613)) (node (lf 11806492703664705601592) (lf 9150566962934502342742) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 936859785985917002) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 6936804515414115024916) (lf 3178821) (lf 3178821))) (node (node (lf 1564833) (lf 9150566928849641881624) (lf 945870278742392912) (lf 1564833)) (node (lf 120410282221707) (lf 846753702135431180) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389566565) (lf 7453115184498247565320) (lf 8389566565) (lf 8389566565)) (node (lf 3309941) (lf 909828284765110308) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7305658333200028598407) (lf 123156241842222) (lf 6789203553321033809962) (lf 7305658333200028598407)) (node (lf 7717937171) (lf 123158993305646) (lf 7717937171) (lf 7717937171)) (node (lf 118211661586583) (lf 7785406500) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 8707754990291166740488) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 702645106632753168) (lf 97864320254002) (lf 12013707411)) (node (lf 12416639129) (lf 1117005965339246656) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 936853738470637628) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 8560136003903971360780) (lf 3359007) (lf 3359007))) (node (node (lf 3959644179) (lf 702645107840745496) (lf 936852082760745020) (lf 3959644179)) (node (lf 15369543813) (lf 107764958093380) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 114355585384528) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 8560136008302017871892) (lf 3359055) (lf 3359055))) (node (node (lf 6509830173) (lf 1134992876326207516) (lf 127551134302296) (lf 6509830173)) (node (lf 130305886822541) (lf 76973599350796) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 666607519426314248) (lf 16577781975) (lf 16577781975)) (node (lf 3539325) (lf 1062952873400696868) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875920) (lf 114355115524132) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 963882480913006620) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 122605479362580) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140754200363192) (lf 765686711228645384) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 11476885643) (lf 1008908582051905594) (lf 882798993238163498) (lf 11476885643)) (node (lf 7852154901) (lf 138546787516462) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357961242) (lf 1004418177033715754) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 1062924286635638792) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 1134992876326060048) (lf 7453376419664914595896) (lf 3691192343)) (node (lf 102816351084699) (lf 1135020369486250062) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 122608700588100) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 1062926485658894348) (lf 3326251) (lf 3326251))) (node (node (lf 85835946946058649289785356) (lf 7600878297068635340824) (lf 936856482417868868) (lf 85835946946058649289785356)) (node (lf 5436399625) (lf 891817738707189768) (lf 5436399625) (lf 5436399625)) (node (lf 16040943823) (lf 127558314950744) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 828753594659684388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 927831143637172248) (lf 127551134302244) (lf 2483101701)) (node (lf 127555698213000) (lf 9150593952646429409308) (lf 127555698213000) (lf 127555698213000)) (node (lf 123159329751244) (lf 103360468844580) (lf 123159329751244) (lf 123159329751244)) (node (lf 16846119099) (lf 7674674271766769500168) (lf 16846119099) (lf 16846119099))) (node (node (lf 13758472325) (lf 117661435715670) (lf 828760193877082162) (lf 13758472325)) (node (lf 31339772698647) (lf 9298122883533751631926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 936846585403932722) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 945832893064970252) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 13690732560) (lf 8707800052675719594040) (lf 31337759285257)) (node (lf 8389107741) (lf 8043744299713359953998) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 122608834773062) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 8560054943508725055508) (lf 3440955) (lf 3440955))) (node (node (lf 270359) (lf 963882480644571160) (lf 1044943972181180486) (lf 270359)) (node (lf 12101532535098593296392) (lf 1044909887320743944) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7718199347) (lf 127551134302303) (lf 7718199347) (lf 7718199347)) (node (lf 3309933) (lf 846774590507466788) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 1116982328255512604) (lf 909818390100131878) (lf 4764803079)) (node (lf 15906349197) (lf 102262098051118) (lf 15906349197) (lf 15906349197)) (node (lf 1720468) (lf 6376063012) (lf 1720468) (lf 1720468)) (node (lf 114852675792886373586534460) (lf 846751504521461768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82209907356971112272592904) (lf 1117010366271782998) (lf 8560181060790966075442) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 8265105217603160948794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709957996704) (lf 105015709204536) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490065) (lf 7231952416195958210572) (lf 3490065) (lf 3490065))) (node (node (lf 101715094446217) (lf 1117005965339246608) (lf 882808886963765308) (lf 101715094446217)) (node (lf 565315) (lf 9298167937122211463254) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 122609103208522) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 7674674278363839266836) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 1116976278525575192) (lf 114356994637904) (lf 1564827)) (node (lf 8043708269824413548682) (lf 891789698409218060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 630578720796672008) (lf 8121147447) (lf 8121147447)) (node (lf 3375481) (lf 101161244229668) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1677860873) (lf 136350381572142) (lf 8560090984400371990570) (lf 1677860873)) (node (lf 133603213631667) (lf 1008919572671741998) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553853078) (lf 1004403883113906214) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105595) (lf 909801899304763400) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 83567178874896) (lf 7231970454783723536440) (lf 14161436819)) (node (lf 136351858475160) (lf 117655261069376) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892515) (lf 105015977672764) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 882782500563746828) (lf 3522847) (lf 3522847))) (node (node (lf 10537361547) (lf 918820096091324440) (lf 103360267747388) (lf 10537361547)) (node (lf 6912860231) (lf 630578720997998600) (lf 6912860231) (lf 6912860231)) (node (lf 1639378441600868458) (lf 1062963868517261392) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490127) (lf 882786898610257940) (lf 3490127) (lf 3490127))) (node (node (lf 4362346513) (lf 8264961085922410414108) (lf 4362346513) (lf 4362346513)) (node (lf 1062963875027697804) (lf 122605478903828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 70926621122665) (lf 846751500763168776) (lf 70926621122665) (lf 70926621122665)) (node (lf 3441023) (lf 936856480001851428) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 10939269136) (lf 114356994572324) (lf 1335429)) (node (lf 12282290311) (lf 1117004868243882012) (lf 12282290311) (lf 12282290311)) (node (lf 7583965263) (lf 1062930883168428052) (lf 7583965263) (lf 7583965263)) (node (lf 8389615675) (lf 7453286321284087955464) (lf 8389615675) (lf 8389615675))) (node (node (lf 1155085) (lf 13691543616) (lf 8560226092389193351210) (lf 1155085)) (node (lf 3825508373) (lf 1008906378532094006) (lf 3825508373) (lf 3825508373)) (node (lf 999919527894007962) (lf 1062972119015325738) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658034785) (lf 6789068428839538032652) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838921751) (lf 113254932529168) (lf 8560181064089500958776) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1117010369023246422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 1062957277017636932) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 846758097832935444) (lf 3506479) (lf 3506479))) (node (node (lf 86322065875085) (lf 9150404799263056248856) (lf 107759924904004) (lf 86322065875085)) (node (lf 5973352517) (lf 909801897895477256) (lf 5973352517) (lf 5973352517)) (node (lf 62129722695761) (lf 7785406552) (lf 62129722695761) (lf 62129722695761)) (node (lf 3514795) (lf 91267250044964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 1134996726496591896) (lf 6789203551122010554406) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 9298275991627431346204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512453668972421186) (lf 122608700391460) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727732084829) (lf 8560117987306438590472) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1140973579) (lf 136353133387896) (lf 828760195756130354) (lf 1140973579)) (node (lf 65424633159703) (lf 9298167919530025418806) (lf 65424633159703) (lf 65424633159703)) (node (lf 778319) (lf 97862910967858) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1062926485121433612) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 7516717072) (lf 101161244491832) (lf 48932092846089)) (node (lf 138551150198940) (lf 8265123242996786741326) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908841) (lf 1044943978019749958) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7305712375291212873748) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 1117004867975446552) (lf 936859780952752202) (lf 778267)) (node (lf 12175256455500754599946) (lf 105012488208392) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 5460866824533992112136) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 97862440861732) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10134560903) (lf 4295344163) (lf 8560226090190170095654) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 113254932676654) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 14966030372) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606910140) (lf 8560172030501967134728) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10035389081661512712200) (lf 1117012565295038554) (lf 909824989048946738) (lf 10035389081661512712200)) (node (lf 8120639543) (lf 117661435084864) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 1044957721445335096) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 7748461250260765179916) (lf 3375385) (lf 3375385))) (node (node (lf 828750302635278484) (lf 1008926169741606928) (lf 891816086218522684) (lf 828750302635278484)) (node (lf 1614019) (lf 9150593986731289870426) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1044957722653294666) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 8707691946493453205524) (lf 3424585) (lf 3424585))) (node (node (lf 1826967) (lf 85766202310684) (lf 1044949470544724048) (lf 1826967)) (node (lf 114912724082885) (lf 122604942458892) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 666607514057605128) (lf 7986667575) (lf 7986667575)) (node (lf 3506553) (lf 882808885621522468) (lf 3506553) (lf 3506553)))) (node (node (node (lf 83572078723204) (lf 100066497396790) (lf 7453313361573549899818) (lf 83572078723204)) (node (lf 1089971177395601554) (lf 1008923970718318638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348761) (lf 105014501474342) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105535) (lf 8560226073697495678984) (lf 2105535) (lf 2105535))) (node (node (lf 1677893637) (lf 981868287690473488) (lf 8560136028093227171896) (lf 1677893637)) (node (lf 67624059232299) (lf 119854284357696) (lf 67624059232299) (lf 67624059232299)) (node (lf 8929278100447367282850) (lf 122608163913788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 909804098328018956) (lf 3260709) (lf 3260709))) (node (node (lf 14698111123) (lf 837753097467314200) (lf 1044938474623041596) (lf 14698111123)) (node (lf 127007486173319) (lf 105012487553032) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980484331) (lf 115455096979538) (lf 16980484331) (lf 16980484331)) (node (lf 3277139) (lf 936830092259754004) (lf 3277139) (lf 3277139))) (node (node (lf 15100813469) (lf 918836589034422300) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 860288693830090772) (lf 44535523139655) (lf 44535523139655)) (node (lf 66527500640313) (lf 936823494652755976) (lf 66527500640313) (lf 66527500640313)) (node (lf 10939293712) (lf 1062957271447273508) (lf 10939293712) (lf 10939293712))))) (node (node (node (node (lf 1204363) (lf 119857706909712) (lf 115456506216484) (lf 1204363)) (node (lf 1368201) (lf 8043744272225569259548) (lf 1368201) (lf 1368201)) (node (lf 62127843434513) (lf 105014769303588) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599027) (lf 801715506637062152) (lf 16980599027) (lf 16980599027))) (node (node (lf 1206980094371930122) (lf 119857706909760) (lf 93466273710122) (lf 1206980094371930122)) (node (lf 7852236837) (lf 963882482657837110) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057755) (lf 846774592856358962) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 666609718449569804) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429659287) (lf 7516569616) (lf 909828285973217336) (lf 14429659287)) (node (lf 35738222026781) (lf 1117012568046501978) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 122608700784708) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 81370034765844) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 112160387104792) (lf 8560199086184591867974) (lf 103914386137229)) (node (lf 5973254153) (lf 1004418174752014344) (lf 5973254153) (lf 5973254153)) (node (lf 13577380161132323209296) (lf 127558314950748) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3228003) (lf 882798990016725028) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9463472261) (lf 89620667170844) (lf 828753596807315494) (lf 9463472261)) (node (lf 1053944578863022218) (lf 100063074762798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309215443) (lf 111063492804644) (lf 16309215443) (lf 16309215443)) (node (lf 68727329366109) (lf 7305757404690416893960) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3154239499) (lf 981897979403911246) (lf 8560136024794692288562) (lf 3154239499)) (node (lf 101717107957911) (lf 1008908577555349562) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 105015306780722) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 747674509863337996) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252196339615170568) (lf 117661435084816) (lf 1044936275599786040) (lf 84628054252196339615170568)) (node (lf 516143) (lf 9298167932724164952142) (lf 516143) (lf 516143)) (node (lf 7584161893) (lf 1062958370959122502) (lf 7584161893) (lf 7584161893)) (node (lf 3473729) (lf 801722103706828820) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614215221262) (lf 8265105198911463276568) (lf 8707908148962381332554) (lf 86441664369572614215221262)) (node (lf 120410416455883) (lf 76972189581324) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389566579) (lf 6789032397843495747592) (lf 8389566579) (lf 8389566579)) (node (lf 3539313) (lf 97864319909924) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355835527) (lf 113260637044782) (lf 1062940778773020710) (lf 13355835527)) (node (lf 3691405331) (lf 7516717102) (lf 3691405331) (lf 3691405331)) (node (lf 103366625961301253300994070) (lf 129755190755364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056887) (lf 7674737322161552801800) (lf 1056887) (lf 1056887))) (node (node (lf 3422773267) (lf 1117015863829921888) (lf 1044932977064869938) (lf 3422773267)) (node (lf 4362543129) (lf 136353133035584) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 882810542942093372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8707691942095406694412) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 1135030259721961488) (lf 909830484996472892) (lf 1269787)) (node (lf 1613893) (lf 1117015860944175200) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 945870277333106768) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 7453331363877431509012) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 981870486713909276) (lf 127550328897624) (lf 1318945)) (node (lf 112713566560397) (lf 1044940126306500620) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 6936642379230459625480) (lf 16712130775) (lf 16712130775)) (node (lf 3375485) (lf 945859281344233508) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2885902347) (lf 100066497790006) (lf 828755797709619242) (lf 2885902347)) (node (lf 3825623077) (lf 1008926169741606958) (lf 3825623077) (lf 3825623077)) (node (lf 8120967257) (lf 846770194809847850) (lf 8120967257) (lf 8120967257)) (node (lf 2056383) (lf 74772965425160) (lf 2056383) (lf 2056383))) (node (node (lf 10268876947) (lf 1134990677302771728) (lf 7453367412465659838520) (lf 10268876947)) (node (lf 94902964506261946789871642) (lf 1117015860944044096) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 909834883244310596) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 936825696092291084) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 963853888912736280) (lf 1062952873937961020) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 860280996443275272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676941) (lf 1044950569250971730) (lf 15906676941) (lf 15906676941)) (node (lf 3391835) (lf 1062930883168370708) (lf 3391835) (lf 3391835))) (node (node (lf 303139) (lf 112160655540252) (lf 303139) (lf 303139)) (node (lf 114912858300559) (lf 891794096455729172) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643491687329514818043960) (lf 1044909887320260616) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 13691543619) (lf 1044943972181000228) (lf 13691543619) (lf 13691543619)))))) (node (node (node (node (node (lf 548871) (lf 83565232717840) (lf 1044946171204288548) (lf 548871)) (node (lf 1400995) (lf 1116978477548437532) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 81370236518420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140754200477880) (lf 7231889363602151653384) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624254603) (lf 927843788759089210) (lf 7674728333653995716650) (lf 13624254603)) (node (lf 7852236851) (lf 1117015860944044078) (lf 7852236851) (lf 7852236851)) (node (lf 51133398278219) (lf 1004411579963850794) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 74774576070664) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312389) (lf 981870486713761808) (lf 8560172056890246201400) (lf 10537312389)) (node (lf 103916399648939) (lf 981897982155374670) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 107758515585092) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 1044912086343974924) (lf 3195179) (lf 3195179))) (node (node (lf 51129237020685) (lf 1134990677302951960) (lf 936856480538820676) (lf 51129237020685)) (node (lf 4765294601) (lf 882810539452432392) (lf 4765294601) (lf 4765294601)) (node (lf 7584211023) (lf 14966030424) (lf 7584211023) (lf 7584211023)) (node (lf 3293533) (lf 1044916485195890708) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1089541) (lf 89620398587928) (lf 127550328897572) (lf 1089541)) (node (lf 1908921) (lf 981870488190664732) (lf 1908921) (lf 1908921)) (node (lf 123709085573325) (lf 105015708942372) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315707) (lf 7231952413996934955016) (lf 16846315707) (lf 16846315707))) (node (node (lf 13758472331) (lf 136347495456832) (lf 7231952437086679138354) (lf 13758472331)) (node (lf 11363716799950966112276) (lf 9150512902146787754038) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567305453124927516) (lf 891817741525762098) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3162371) (lf 891789696731217932) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1116992771199516688) (lf 936849883469054008) (lf 14429905047)) (node (lf 4362575901) (lf 136353133035632) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 1004418178912763974) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 6789167512429386874900) (lf 3522871) (lf 3522871))) (node (node (lf 846763051944411276) (lf 1116976278525181976) (lf 1044943972181147718) (lf 846763051944411276)) (node (lf 7047159817) (lf 74773166784520) (lf 7047159817) (lf 7047159817)) (node (lf 7852679219) (lf 1062977062656868447) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 1044928579017981988) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221666949) (lf 981874339434151964) (lf 846767997195878438) (lf 13221666949)) (node (lf 1548429) (lf 963872580610506798) (lf 1548429) (lf 1548429)) (node (lf 8929206034056095482002) (lf 122609505796132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658419772) (lf 846751502910849032) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 113259295359110) (lf 981902377450422358) (lf 882803391284674610) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 1008918479200059450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471083827036192) (lf 1004413779926663224) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375377) (lf 8560090967907697573900) (lf 3375377) (lf 3375377))) (node (node (lf 101715094462601) (lf 963883575726948368) (lf 1062950674914705464) (lf 101715094462601)) (node (lf 96718788228421268288241696) (lf 9298140915524447191126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016101) (lf 1004417079669555274) (lf 16712016101) (lf 16712016101)) (node (lf 3227973) (lf 7231952420594004721684) (lf 3227973) (lf 3227973))) (node (node (lf 1826977) (lf 1008889886931681304) (lf 114355384025168) (lf 1826977)) (node (lf 129207314800843) (lf 882810539720867852) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 7674476113383164837896) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342709) (lf 936849882931986468) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1122313) (lf 123151745310766) (lf 6936777505910978658346) (lf 1122313)) (node (lf 32439284424723) (lf 13691125806) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 14966226980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974943) (lf 891787500795248648) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 83565970915344) (lf 8707908135768241799218) (lf 14161191059)) (node (lf 16711622839) (lf 1135020364117164096) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 936852082962071612) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 7674728317161321299980) (lf 3408159) (lf 3408159))) (node (node (lf 3959644171) (lf 6715317487938654404632) (lf 8560226102284798001212) (lf 3959644171)) (node (lf 1026932878448541828) (lf 14965997631) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930661) (lf 122609505894480) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408207) (lf 8707709960891962720276) (lf 3408207) (lf 3408207))) (node (node (lf 2214797329) (lf 819740898383806492) (lf 129750157590616) (lf 2214797329)) (node (lf 1062963875027697860) (lf 122604942688268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 765686706262540296) (lf 16577781943) (lf 16577781943)) (node (lf 3359103) (lf 103361878130724) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 10939121680) (lf 114355383959588) (lf 1106053)) (node (lf 30239724199943) (lf 981896879422521372) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 1044940126843371540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 6789203534629336137736) (lf 2056315) (lf 2056315))) (node (node (lf 13624369291) (lf 102265521045562) (lf 909820589123387434) (lf 13624369291)) (node (lf 4094107685) (lf 1135043453861691438) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357895706) (lf 93464864456746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 666609713080860684) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 102258474074128) (lf 7674737348549831868472) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 981902380201885782) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 1044942878508122180) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 765693303332306964) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280084) (lf 7896026202248525037592) (lf 1044942872669519940) (lf 85837127663781805736280084)) (node (lf 7047159879) (lf 891787499385962504) (lf 7047159879) (lf 7047159879)) (node (lf 16040911055) (lf 129749620613208) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 846767993437601828) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 981874339165716504) (lf 129750157590564) (lf 4630585349)) (node (lf 1400875) (lf 9298167905236374257692) (lf 1400875) (lf 1400875)) (node (lf 15034097870) (lf 122608163455012) (lf 15034097870) (lf 15034097870)) (node (lf 9298289549712696230074) (lf 7748461248061741924360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13758603405) (lf 119860458971226) (lf 828760194145517618) (lf 13758603405)) (node (lf 65424767508519) (lf 8265123229802647207990) (lf 65424767508519) (lf 65424767508519)) (node (lf 794719) (lf 1004417078058942514) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 76971719819276) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 113254932676624) (lf 936849885348102200) (lf 48929945329673)) (node (lf 12685107357) (lf 8265105228598277226574) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 108864469696582) (lf 16577781959) (lf 16577781959)) (node (lf 3473723) (lf 765693308298412052) (lf 3473723) (lf 3473723))) (node (node (lf 270351) (lf 981896879154085912) (lf 1044943972986585158) (lf 270351)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 127558315049064) (lf 16577880275) (lf 16577880275)) (node (lf 3342701) (lf 882803388063301668) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2617434119) (lf 1134996726765027356) (lf 7748569350945473429542) (lf 2617434119)) (node (lf 129754989936780) (lf 1116994970222805038) (lf 129754989936780) (lf 129754989936780)) (node (lf 14094467220) (lf 14965997604) (lf 14094467220) (lf 14094467220)) (node (lf 140754468946156) (lf 7305793433487435923464) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10035389073414974177288) (lf 1008926174237950042) (lf 891810590539431986) (lf 10035389073414974177288)) (node (lf 1515577) (lf 9298167921729048674362) (lf 1515577) (lf 1515577)) (node (lf 140752589668512) (lf 122607895248952) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522833) (lf 7305739392490930634764) (lf 3522833) (lf 3522833))) (node (node (lf 101715631349897) (lf 1135020364117164048) (lf 8560172059089269456956) (lf 101715631349897)) (node (lf 581699) (lf 1117010363386036310) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 111057050501194) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 828743701202665492) (lf 3293511) (lf 3293511))) (node (node (lf 1826971) (lf 1134990677303492632) (lf 1044949469739319376) (lf 1826971)) (node (lf 8634004080183119200394) (lf 909804096918732812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896983) (lf 8559919828922833928200) (lf 7986896983) (lf 7986896983)) (node (lf 3424633) (lf 1044936275599491108) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 136347495456814) (lf 801734199945347114) (lf 9739988966106397196292)) (node (lf 133602945163411) (lf 113257214492718) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1004410480183771174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 7748569334452799012872) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 112160386777104) (lf 7674692312553558081592) (lf 1220629)) (node (lf 1531963) (lf 1117010363385823296) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 103360469106748) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 7674737324360576057356) (lf 3178789) (lf 3178789))) (node (node (lf 12550643867) (lf 8264843990133075312664) (lf 1044938474623008828) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 1004379691844468744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517284) (lf 114362028032080) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539279) (lf 891794097865015316) (lf 3539279) (lf 3539279))) (node (node (lf 6509830161) (lf 9150404801462079504412) (lf 6509830161) (lf 6509830161)) (node (lf 1062962225558880396) (lf 860278798225293332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528306077785) (lf 882780298319003656) (lf 66528306077785) (lf 66528306077785)) (node (lf 3473791) (lf 107758045659172) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 13691543568) (lf 115454627168292) (lf 1138823)) (node (lf 15503646887) (lf 1135019266753396764) (lf 15503646887) (lf 15503646887)) (node (lf 5436465169) (lf 105013293514772) (lf 5436465169) (lf 5436465169)) (node (lf 8255332411) (lf 7674647250169005228040) (lf 8255332411) (lf 8255332411))) (node (node (lf 15944059559947) (lf 13691805760) (lf 936842188766707754) (lf 15944059559947)) (node (lf 7852204069) (lf 100063074844726) (lf 7852204069) (lf 7852204069)) (node (lf 1126021967331868826) (lf 93466273767466) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034753) (lf 6936642381429482881036) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268893331) (lf 117653515911184) (lf 8707755016679445807160) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 1135024767532761174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 1062957271447494724) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 891794094777729044) (lf 3522863) (lf 3522863))) (node (node (lf 103914386186389) (lf 837753097870065688) (lf 8707908145663846449220) (lf 103914386186389)) (node (lf 7047094341) (lf 1004413776705437704) (lf 7047094341) (lf 7047094341)) (node (lf 111225898279995991999184976) (lf 14966227032) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539297) (lf 801734195516096548) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 89620667023388) (lf 6936777503711955402790) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 100059853537326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 108864469516324) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727732019293) (lf 8707691939896383438856) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1140973575) (lf 138552156323875) (lf 7674692309255023198258) (lf 1140973575)) (node (lf 93694038668630720082395158) (lf 1116992771199991862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843423) (lf 1044940128856637490) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 76973598867468) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 136347495432208) (lf 1044936275599753272) (lf 84626873552489231146975240)) (node (lf 532543) (lf 9150566958536455831630) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1044943972181205062) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 7453286327881157722132) (lf 3375425) (lf 3375425))) (node (node (lf 188431) (lf 1135019266484961304) (lf 111056849141834) (lf 188431)) (node (lf 12175328513094792527882) (lf 74774576095240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 630578717038575624) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 97862709297188) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208302727) (lf 10939269166) (lf 8707800042780114944038) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 117653516058670) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 127556167467044) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105000063164) (lf 8707745983091911983112) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1204243) (lf 1117012567442522202) (lf 936846584934170674) (lf 1204243)) (node (lf 35737953558553) (lf 119860458373184) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1062950674377728056) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 828739303156154380) (lf 3424537) (lf 3424537))) (node (node (lf 828746454143238280) (lf 1135026961187029008) (lf 8560181066288524214332) (lf 828746454143238280)) (node (lf 1630403) (lf 9298167939321234718810) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 1062960569982378058) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 828743703081713684) (lf 3457353) (lf 3457353))) (node (node (lf 1564815) (lf 112160655392796) (lf 1062963869054238800) (lf 1564815)) (node (lf 130306155323595) (lf 105012756447244) (lf 130306155323595) (lf 130306155323595)) (node (lf 113038991888536552793096246) (lf 6272559592575707807752) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3539321) (lf 891816085010481188) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 112162401181750) (lf 828755795830571050) (lf 1138699)) (node (lf 1089973376418857106) (lf 117655261069358) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901719) (lf 91267250511910) (lf 8120901719) (lf 8120901719)) (node (lf 2056439) (lf 8707800026287440527368) (lf 2056439) (lf 2056439))) (node (node (lf 1946329093) (lf 1008889885857349648) (lf 8707709980683172020280) (lf 1946329093)) (node (lf 32439015923739) (lf 1117012562409111616) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 891820491177246788) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 936825694213242892) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 83567179055128) (lf 103361878392892) (lf 12550627467)) (node (lf 1035945575865442498) (lf 74773166325768) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726093) (lf 122609640079442) (lf 15906726093) (lf 15906726093)) (node (lf 3359063) (lf 936830092528189460) (lf 3359063) (lf 3359063))) (node (node (lf 15100813465) (lf 837755300114546716) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644900102929465358) (lf 882810540257738772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955258445950943320) (lf 945830694041714696) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 89620667195420) (lf 107759924707364) (lf 89620667195420) (lf 89620667195420))))) (node (node (node (node (lf 1335435) (lf 123156241842192) (lf 6174736420) (lf 1335435)) (node (lf 1908903) (lf 8265105201110486532124) (lf 1908903) (lf 1908903)) (node (lf 7584096337) (lf 93464864047140) (lf 7584096337) (lf 7584096337)) (node (lf 16980599019) (lf 8560090965708674318344) (lf 16980599019) (lf 16980599019))) (node (node (lf 1206980094170578948) (lf 123156241842240) (lf 8707908131370195288106) (lf 1206980094170578948)) (node (lf 7852236821) (lf 981896881167351862) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 1004406082942500914) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 801717702841630732) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159251) (lf 136347495284752) (lf 8560199078488010473528) (lf 12282159251)) (node (lf 68723839311931) (lf 1135026966556016730) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798663) (lf 909835989198389318) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 1044916484390027284) (lf 3359031) (lf 3359031))) (node (node (lf 6936696433977169445004) (lf 927825091357048856) (lf 936857580050448454) (lf 6936696433977169445004)) (node (lf 7046995977) (lf 105012487979016) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132188991568) (lf 129749620613212) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3260771) (lf 909820588183601188) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000343173) (lf 112160655302684) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 1548459) (lf 1116992771199516718) (lf 1548459) (lf 1548459)) (node (lf 14430134419) (lf 111057050353700) (lf 14430134419) (lf 14430134419)) (node (lf 68727329366077) (lf 7453331357280361742344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154239495) (lf 1008919577168183374) (lf 8707709977384637136946) (lf 3154239495)) (node (lf 135802102669491) (lf 102262098100282) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 122607492825138) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 747674511742386188) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210760) (lf 119860458373136) (lf 1062950674377703480) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 1117005965339525198) (lf 1564859) (lf 1564859)) (node (lf 8121032805) (lf 1062972120894373958) (lf 8121032805) (lf 8121032805)) (node (lf 3506497) (lf 8560090972305744085012) (lf 3506497) (lf 3506497))) (node (node (lf 1319067) (lf 963853890657894424) (lf 1044946172009840714) (lf 1319067)) (node (lf 129206509478091) (lf 122604942032908) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867109) (lf 6936606350433440595976) (lf 68727597867109) (lf 68727597867109)) (node (lf 3178869) (lf 846777889042399268) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11208417415) (lf 117658683621422) (lf 91267250454566) (lf 11208417415)) (node (lf 7717969971) (lf 136347495432238) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 129749620613156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056879) (lf 891787498916200456) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 136350381572208) (lf 1062947375842787378) (lf 5570453523)) (node (lf 8120705081) (lf 138552156323904) (lf 8120705081) (lf 8120705081)) (node (lf 1892581) (lf 882808887433527356) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 828739305035202572) (lf 3473693) (lf 3473693))) (node (node (lf 1946378259) (lf 136347495825424) (lf 8560199080687033729084) (lf 1946378259)) (node (lf 1459221259480481796) (lf 1135030259722092640) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1004418179583852624) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 7674692292762348781588) (lf 3260747) (lf 3260747))) (node (node (lf 2214830105) (lf 1008892084880785436) (lf 129749620588632) (lf 2214830105)) (node (lf 130306155323589) (lf 1044912086343999500) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130743) (lf 7674512142180183867400) (lf 16712130743) (lf 16712130743)) (node (lf 3391869) (lf 103359999082532) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5033517067) (lf 1116992774085738550) (lf 7674692304856976687146) (lf 5033517067)) (node (lf 3825623061) (lf 119854284357678) (lf 3825623061) (lf 3825623061)) (node (lf 6510288921) (lf 882810541734133802) (lf 6510288921) (lf 6510288921)) (node (lf 2023663) (lf 1044909887320686600) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 85764994203664) (lf 7674728341350577111096) (lf 10537312403)) (node (lf 94905178124558541550665770) (lf 1135030259721961536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 1004413780731969604) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 945832895347048460) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 981868287690653720) (lf 7674737355146901635140) (lf 1286173)) (node (lf 8486466157489704943750) (lf 860285394489851912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 1044957723190165586) (lf 16980484301) (lf 16980484301)) (node (lf 3490139) (lf 81371645804564) (lf 3490139) (lf 3490139))) (node (node (lf 319523) (lf 963856087936139292) (lf 319523) (lf 319523)) (node (lf 131405666967751) (lf 1004411578487455764) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445145505848) (lf 1062924286098178056) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 113260637044803) (lf 108859436351524) (lf 113260637044803) (lf 113260637044803)))))))
set_option maxRecDepth 524288 in
private def p29976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa43dc86e50e1e1f9c36587b72522095c06880d30b361674117851d009601e4014854f09f208dc38587090f121f2435a879d0dfe003426e8213022217440de866b02ba183c18a52918b120cf405c8254a51f1a441a3528d895e1a6421284c4a51701e401052738a0249ca944d2230ddd4a1e933869f0d0d4a161ab84bd09760dfa0adc07f0469055e0ab81c102b54a0e076844685730cec15c475b866e1d6a137c025240609bc1645281884a106449d527f8e6e49f63f4870ea4f71e3493cc7e10db949de08e8158a4db16749148764a4cf187c30e84f4a4af156c2c852558c421952929c163091d486604383d0a2630ccc32b47db895e07c43ad84c50f531cfc3c9c7950f251d6e0f8834a8e0b186c0b483008df712dc26746bd808e0d9a0d4c5b701da09d20d3c1a7037e06a2357c4dd24da15ba232c7db0d79001e00391370a1a143c7e59139220644ec3ad92671dad082e01e80b0800f001c7188fcb08ca082c88d84f70df6144489c91ef0de61abc3d492310df6144489c925522751bee003860d88c638c2304c60d0cde1822232c02d1f95082e10580071c6244ec27b84e509c2119488185111f9644e437d83cf22621c148935131800e0e94718470587f60e4c88846fb87aa44d4893863d0b2a1aa68f784d309b749843794465800e0e7c718420b800e38c41058463873e440a105c0071c62021c76b8029012241dc89d84f70a223f2c89c854f23de1bcc35787a924ad008601480cb0135001e89d84e709ca138c26f8ccd0416005c00e8077000e135c26c84db0b4a169c89890ad1f96008488d8091010e41dc76b803324a61bbc35486fb0e0a08dc10e82ef207a09e4154821300a244441be846508c60b2a010c20b004248648815267853a499a010c35d0a6a0084289527584963b5a003c0072272008610585110042440a003c0071f9549ce31f856ea4e3139426f837a800f158c10585350a264864003526d8f4e1f643cc4007a236001c10e903c800f082c0438ed70066024483b854f03fa01dc00e913b09ee139c271851d23de1bbc35486fb0e0a1e6411b84dd05de001c10982a904f20a2c856420ba276082c9368fcaa4df15342b5526d89ce1394150828b1e9e42b401f80e5004949ae1a6835ea4d3153c2b5525d83e60552105c20b1f9600cc76b925d24cf091c8785265853a44ea92ed13b053a3f2a105d25d04163f2a930c7c90f51082e02b903d03fe13dc105525d9f960064024805922220e14881851122721bbc35487990df6015c81e81ff0a360d3c89d84f709ce138c10982a924c241dc2a7925d09b9498e1c29102a4c344ec14e823f21e149762d382752159496e37b91eea4a713dc8f7475b9f9600cc89d81fd09ee139c271834d0d6e0a848568f4f053a039413b90f105de0c1c83b80790a9e08dc38286a90e8a0d7a35bcfcb06db0a2c89d40398bd2049c16440218042446c92d874b0d6e1bdc27b9252804300e41a684f709be01dc010801724ba1d143a386a90d5e1d6c3cc87a924c244dc2868fcb227244ec0fe854d0ade0edc2de83f309ba0dec1b69110a4c300e492e87450d521d6c1a684df00ee008400b8011199a333c1c2839f222238c41bd837d07e6030c1db855320ee02347e5913b00ea04740ed82a102923d3a01ccccd199e00d401c802f1dae3d3c71892498106492292fc397226d49761a684f706bd496e1a684f7010e3b5c01a835ea4b31d6c3ec8744a4af15bc92ac63d2269494e0438ed7006a024483b820104163f2a928c397073244dc91ec2291c6148667e58077247a3d3c28891390a9a0d4489d84f7089244d4898863d090e48c490c83b8a49f0fcc215524d8eb61f64377524b806a0804285820aa493005c0088081248f01d4922c1490286076a921c50700720d7a920c5b50c5a09da91fc5e9024e11aa91ec2a1227548ee04f92398eb61f6435f5237808a0d9a91ac10f0b9604fc2b8c5ff0db21e543ea456d8c42125a268c4b709a1134e2b884d30ad948ce919814b021148ce32c81db028a0422918c54d0add48be1aa83df06cd48b631583108cb3038c07081da8caf195c33686588e0748040ac440b897a102a35cc6b90e051d3e3c4874ea42f485c382522b8cd616743f392298fd21eca913c7bf244b1f643ad4f9f8a9e15347cf52238fb21c12910c63d0add1e962a792208eeb04740ed46b38d661dd2355c6ab0f49484628792108e331d743e487728dfb1bf43ed8718a4431e9c2b7521f876e48763b0870aa43715bc90cc75b242f1f643d352158d1a1672909c7db0df948461aa83e106cd1d8635b87608e0f1bf43ed8706a41f3a942878eb2a41b1f6437d520b8f921c22904c791240f1ee436552058242049401252038246047c01252018232045c01251ff8172034a1a4c337069126560728274931326548ff82e105aa26228ffc99515320b4c4d3499585be0b4416e8994a3fb07040e481a4a3f726d45918475162947e60e181cb034947de8a0829d1f9947d61c2839f0736397a8f8c3a1229d47be0fe820a80bf47bc02f91f11fce09f486051f38cea19b411c8314a3df47bc149827b051e3ef28f8c281052e3eb202fc05f23df47bc143829d1f5547be7e982832169017e7df90a5051643e202dc05b00be076a747d1ef23e200a40168e8ea3e347bc6ea80331b6947be0158031006e36da8f6c1f1068d) (ReplayFast.packedGroup 6 0x57c0c7533b884a4bf297cc58725f14ce605d83f90726167299bc0b926654cd602180b0a6670d2498280d0a6631624997d30925de166a373d2790dcd1b8e37187e4a65b070c0e88152a657046c1655329877a1252993d2d709894c963488348a64707d426853218a52101a98fc3bd263b10ec249531b8b0e0fda98cc53106f94c5e0b184a10c26123a98ac3bd09314c4e26d856ea5ff079497f531183e6040c0d0530f8782024a986c7bb0b394c2e1de865f82f618b424c459f8cfe11b22ccc59f0cbe1662984c1e3260f1a6c1a453058d9a1cfa981c69d06914c062bc864ea5ff4a3493d8190a5fb1a741a492fb8f52131297cc0bb07ed4bde90380d2a5eb1edc2ce52f38c421262978c58706d60fe2977c7410f794bb697384c6a5d71b6439f52e9898a4b9e3c987baa5cb47b406952e38eca1b1a970c58b04ad4b7e90386dea5bb1acc3a452db8c26123296cc1d102b14b5e32592d58f861e32969d28d0e1b482406946ed8e1a1bb2965c025255f03f40aa528f821e04ea929c6b50f1548d6029805503b5487e00686eaa3ff06f43d151ed8d9e1ef23f9c1f325951fc605280248fdf02ec06947ed824e17a491f843d059a03b413b47eb8e661e5a3f4c0ed0b6e09da3f0c6490a02192a365c33f0d951f7e10092ae84df0d0413745ab83fe16aa3edc47b24691f6628092208fa30cdc3ed47c980fe487a35cc33d0d711ee619b928e86bf0d341af415b8aa6056a3cac4b124a51e2634f865286970cdc1a54255867a095211bc201046d08d6100823487770d441dd477f83da47fa262c4af0989084e0ff821284af0cf412b43b786a20eda15bc33b056d0bfe19c82fe84d3080c1344743866e47b21a3c337068d0d1619b834486870cdc1a1436f869e0dba21ac353086910e61a98438891f12c424743f7896a0fda372c7430dc91d063a187408e671d0c39947278e861c9a38bc7430e2d1b3e3a186ce837b1e540de46e18f2a1b823b6c7950ed91cd63ca877e8d9b1e5436646d98f2a1b6237cc7350df11b1639a86c4801b1e2400647878f121e1a361c7890d851ede3dc87b68ed71ee43b547578f721d5a389c7b90e251c763e8871c8ef31f443bc47558fa21d523e1c7e10fbd1df63f0877c8e571f84395479f8fd21e7a35ac7e90d691dee3f4877a8eef1fa43bb47658fd21d92394c7e90e511c7e3f4871e8f631ec43e147858f621e123c1c7c90f051d763e4875c8d831f2436047998fb21e62353c7d90d4d1dc63ec87708cd71fbc33547e78fe619aa3e5c7eb0cd51e8e3f8866a8f431fb4335479f8fce19aa2ebc7cb0bad13763cf84dc8f3b1e7426e479b8f3613723ccc79909b91bb63d184dc8dd71e8426e41bd8dd606f2374c6e903791b9637681bc8d6b1b940de400d8d6a0032358c6b100191ab6356800c8d4f1a9c00646dd83ca12bc262878d0fc21b740b0818f0fbe1854324878b0fd21ca41468300860b0ce418242fd86720bf2180c33906010c0e19c8302891b12c4246445f8966117a22ec4b308b91186259846087f312d41fc43b586a20ed21dcc35107710ece1a883b2886f0d4c21b44c3895e130a95dc33f257515b625c856ca56312dc958529989764a62946c1ef25194b4634e875aa527154c94952838b6e4a0a90cc3592431490e1a69242a59f07d437d527180b249c2920c20924811c1619c87048d7b0d5435e523786aa48da916c33f2459103e25e840e86cf0d541b344938972124a1e9c35907a50f361ac83cc87970d641e5499584122652204c4bd0811101e25e8406881b12f420642c786820b1a165c34105950b361a082cc862f0cfc18b4311867e0c42187c33f061d0866102821884e308241384275841209d2223c35b088d0df61ab837c88df12ec237446d897611b2235c4bb08d50b161a082c485930d041644279841209e2139c20904e509de1048276847b081c11e437f86ae0dfa1bdc35706f50dde1ab837686f30d5c1bc43cf86b20f3a1e8c35907a1119e25d846688d312ec234449b8972126a24bc4b9092d125625c8494893312e424c44cd896e1332265c4b709954b1e1ab92c6a5870ba4961523f897648fa0d4c209035100e61a08038a423011490852cd8f1e1b5e3e886d69f9311247e452cb8206054a373c6e703791c8e3e88722a59305bc0cf52c780c614c41bf52c58412188c30e8278a5870d042ef811b059147ce0bb91f2a583078c18e92bf82c2063a95ec1e50f2e063c371c7430dc54aee3118310898f12bc26352b98682046c16252b78f1e1f3e3e887ce9bc34adc6f08189031636d26f0cde1030a373295bcddd1b7e061c72352b58cde19dc32752b382da028c0cf44cf896e07dc35084ce86270cfc18952b183ee133a957c54f00f2137411a87a30e1b1cd438652ada55a07cc0e481a2a55b07cc0a852ab8a9e080435752298b3a1c3e914870e8d7302e412b45ab8a4216ac15984dd04261ae43d14315867e0c52954c33f0c460c52953c16f03494a9634585c10c914a8e1008079046d4a86950918f07264602950c39f070e469a94fc079243d4a7633b866d0c154a6e58d8b29093a2c8294cc11d08d5487e1a88553243e4a4a94bc03506bd4a560df81c902a54a4e100807f046d0d7e281835e8e971e243a54709837e07240ac46d18f121b42369c74d0e6a1b4a365c42503de1a642578589067a02e4177878b0f22)) (q (ReplayFast.packedGroup 6 0x52445cf8d89072634a2a48cbb516ea2dfe1458b7e973f51f45cf4bfb8a9e1e625cfcb9f07220e9c69a4b9f971a0e3c5d54b8197de2fec5cf948f0d7a48dc1b3804116e22e045b5445388a62c44a0989aca91f087c5f74b9f97f62e7c5f754898aa60eda5cfc21d173d2fee5fd8beea3f726d4653d48915452feea3e833f06821af41b3800f00260864275827923f60e445fd8c370512329a8fdcc4b180a0a24658445388a647ec239847b1361523627483cea917358c0c38c02a9130b5c16d8adca90b12045a0548388ea2d525c0d4830262086c5c05483812a520c5d58b9f038a074c0a98675039a1a0c0d08bb50c065212a43c4b5018206f2a42c5ef12e123a647482d911d9119623286f123dd520e0c38ba4a90314246d5547f97960e4c5b5547d868251ee29880630431503e03d940f013d51e628786bca8ef005c05854758dde1bdc37992250d8649841db809b083a15aaa39d3a9031d51c603d86f70d86027aa37c05906f951b603f8553077151ae03d809ea8d303b42db8278a8cf15642c0546580820d9a2b4d2610ad131d61f2836698d301e404f4c198a9e4a8a5f7cc1917de31a41458c74a8c71b0437954618dee1d2c935545f8a520df2a2ec6750d06181a5f7c33f06824f7c5f782a118e9516e3d886f4a8b316242cd545786521ee2a2ac3390c2a1e7aa29c31f022a175412d82d105721ee438f8736a8a31a6c999c1ed2665513ea2784210826251aa27c951082e2cba9c0c5b5270151367a6912f05423f1aa25c1f7023a1bec337846ca893172c23b85f6a88f1624211859ca88b070c20554438392126a9c1c0c12705510608e8152a7b71274309868f03ca4dac19693daa7d307bc05d93e9098d50fe0bd862d092d50f634f8606a8771a8c303538f83d601b4210938ea8731a8c9675305a60a0d2aa1bc161286b1854180543386624aa2a18c6a10afe50be1988654a85b179c166542b8d1e127426254298d461beaa13c69d28494e9e0f7841b274d50960f78421098d508e391872c8f971cac3e5464da5aa1932a10c49d16392d46240847516a11b7e3db86dea813107ca04541fa83e450c2f991eaa83f17bc2fa914696972d2c4e4847713792d2e23c84831695507623f847d12e1506e23e8471168a12745a849c188fe2702a0cc12708dd505e3099326938311f423889c0a82b172c2fd5413890247eaa08c43b08cd503e25083b8a81b07a4194869105ba0d1aa05c33f02de076a59fc16f062925364a6841708462cfa4a6c95f082a25329cfc06d273d05ae055816b004950262098b3ea61f030c98753d3822a4f4aa03c549045950169ef805ea8071cac39c530383e24c0aa00c2d1124d1c461999394860b4a443888304a7ff07b4948869b24fa1cdc1a553978f3e4e5a9fec0bb03c2106c9b593fba4120342392c1150baa06f439282b8a7f303f40828024a7374e6c068412b83de12bc06986c7240e1ad43c8812b098d4fde21d846aa4a712bc23a810f24a6131a9f6d3ed02ea09c29fac04b04254fce036813ea7db06a49f68272a7e3012c90f53ef81e6077c0c753ed8b6a125a9f5c03f00e9047e08f82c4a7d30fdc9f3c76b0f214f96057832f254d05ae0b580ff03414f8e12d8704a7c3096c18053d9822a4f629efc0e504e14f76093846ca7b74b5432453d989660ce42ea825b05721c9c3f353278d1e4c9a9e8d3d108764f5e33b8496a7ab0d6c1ac84948fe3072408c8117262202ac3f853d38baa0ae29e8c43b092a11ac1e29204a77310849dc53cf878a05e424c52cba59605640ab810524014b2e038807324024b2a9cec5870d8e1b343b287bb27394f3603a93cb803204229b0d3610ed14f26372876ea78f04542ea91fea78b019c06953c3a5c6034a9e0c1cb08154b7e06992df031d1c4639587108dbb128c36e53bf86721ca435a830102160964164537b87f20fdc28d937b07714ef621d923ea77708dc025800d0e154cf6078933ca7730b4c9ab53b783ea13329dac03f246a00929d9c6d70e760d2a98ac62126294ec61de84cd099606fc336849888af1cd40b18613037a115c24653af823605529d6c17103494e8611c93a0a7571df43c653a98dc21cfa9d3c0bb01a14e963e4848ea7471a8426553238d424c8a9d0c26b00494d960b0936482db05ac0b68024a6cb0c949b2539f821a04fa9cec3f9071e16729cdd2070dd14e663be8766a72f1ecc2cd53958afe195a9c9c10302a94e460b580ff03454e3e26392cd02814e3633786770ca94e2e2b793898d8a1eba9c3c23d049d4e162f08686a707162c1fb53818b621a1a9bfc58b04a94df639f8793098d4dee3b086eaa6f3016403a53778c560c529bac1f302b14dce21d84970cee11aa9b8c6a10df54c961959324a6df1d541d6536d817203429b5c4a326d31a3c26253678c461a8432a533f86564cfa9b2c61506051dd625d8774a6c70d2432581018f861ce207dc10101f600923d0c7a126c31de4230535f80da034a9aec10302ad4d6e0b89314a5fb07c497e52eda5da166a9acc43b25314d5e0f7806d08fe131c966813e815702ac08381a0a5af1a6496b928ca6ab1044265535380da1dfa997c69b265d4d46310931ca69f49f4363534d83a205429a5c34725d604fa9a4d20305954d1e06083f8a68b1cf43db873f0d9a4d0e34d85890efe4d061d3859ca67f078c251933aa67b) (ReplayFast.packedGroup 6 0x7540e3869d03e21d6c39f86cd12a602ec20d80d30fa2019c24f815302062882498c2cf097612f4a17869912622b840f8875b0e7e1cf43c987b7128e12e425e84bb165a19ec3398425251a50ac2cc849f1666158c50c83330ca924c634c82cf0976161c20c859d0f761ef4366874125a224c497393a7012a26f2a17c2cf096e12ec25e8b2f15d6254434d858703da107497acaab06954b9e34c8425251a2e8e973859c8d831b0435647cb8c361f2c9f14acd8d360d124dec4bb039e12e49688ae9093e4c444ff49b9897612dc4de84bd13720b3c4d0897d11e626fc34e875b0b161074555d2f50e79165e0f8869d0c261274194945702030404324453f83aa12dc25d81c7097212f429f847708fa120c59789bd1682054c0ac80ef02060b3c1728a1f15562bac0b181e3064e1a5c1a3873f0e6e1cf437087290f6e063c9f184a1159a2d345d18563169215042c384150b2d2e8e33d8673285d14fe25d84b9097a36345d1853b0a7e0e941cf83931ac2342469692c706f20ddc639800f002e006426f84e909d607fc1e9844706ce35346bb83df07c20d446c38d9117aa121c2a6807b07721d8437585a51b2d52de0738446a96b0d6c94154b3897212f42ac83caa96301641bc549f8d424b3aa4cc461072617faa4bc62d02f60c52a49c32b064a265a9b1c6910c264d8a98cc0632631523e95b85faa8ff0b94165472b8e560c026eccdd905160a346ea4dd99bb20a846f4547d8dde47baa3ac50523dd496e361925aa83301ec2a69474a81f14a41bd52898c42124a927c4ff23dd0f3e2ac83cea487157c1e8521ba49e38328d4c07b013515ae2ca856a894b18f42524e0d80f635be2a683b69ac70e4c8d44d538a3a4fd26a2c2890536388c726827705de0c1c7068d3b8a9e47bc94492a29a6b17a4a0c4d2f89c2137c1fd837b1a47005c1e74d1f80f6153490d83b69a3300cc0168dc09a1f08e40bb830e99ef142c5cc4ce58a1600ec8f74c85a4261bc261bc4831459309e0a9822b02a9308e34b834717d309ec2fd47d781be16b421b427b8e821f5a126c24d186209ec613822718ae08941cf8b74970f1ec43d547ad8d2e0d2a13dcc23177609ec3d6424d970e32141268bba8f5b091c615424d98620cfc1a0827127be09cc00e8be909de08f46318c1d19ca09343d68c510c7a31723d6c24d18ba153c61b87ad0add33966318be9053e30aa642cb87190a141c6184c8598c62e1e5c3850b0a12346261bc74b24852fde27584e30a912fbe28685489797153c2b7832525252ec6009801900e92e96009801d01612e1e5c38b9980762e4ea3091ee970f0cfc1a08b85a7be34641508bf69703153c3ec4b6b80f6121c1dc43f589b615aa010cc37004213fc5c083f5170e2dac1f083dd172647bc3799261170a0e2c6a28d63246218f46b74b85970e2e045b583e517092e4e5c38b8116d60f741f083e507ea30dc01084ff17de51f469d8d231a3e16542a68b8d8ad62df66c487ae96d700845f7821d16d62df41c5839317312df60108bef043a2daca3e8b8d074a348a5b5cb7d170e0fd461b802109fe2e045f7947d07aa47bc5b586ef0dee1bcc5e58d1f1a5e4894361926119092dae5f7821d16fa0fd461b802109fe47bc5d88b6b0de6498437b86c30dde48945c08b8707aa0fd461b802109fe2e945c98c85a4621534a074bb1872600825becb7d170b00845f7947d1a7608741c98bb096fb2e1c5c083df17de08741218b7d07ea30dc01084ff28fa09248f786f70d8651fca4a8c69190a032c5d2818b170932166b1818b19c92df60108bef28fa32141c98b7c970f2fbc5c3949700422fbca3e8cf6970f524c01043f597de087461b802d006600ec0108bef28fa2dac5c38b8c80432fbc10e948f17022eac01083f51b4a0f9468743f5a91e2eac687948f295a0084a4c8bef28fa34d45d58c37005a2e041f083dd1ad2354c1fa94b1192601fca4f83b6a9630904010549f986e36243b15499986e523c5c0949f0a0a0f946d24021a91e2eac0108da52966523c0108da517562e04a5882431926154c6a983db1a1f526468754b3a91e2fbca3e8d351702527c1ef838d1ad152c6a4780211b4a2f7461b8bab005a47bca478bef28fa34d45c086ef244a526468783df07b635a46a983f5295f01ec1db4021a91e2f7461b8bab005a1414a5680211aa601eca5786ef0dee1bcc91286c324c20ee404f856f09423662a57cc3724531414694c02d23dd0086a4794ad186e2f742828bab005a34a464991ef00f21bbc37b86f324461b0c9308235013600842b5856f0b121a3491486b8a95b153c2a68c931a52354a5c3cb8117de51f45c3839307160f845cc4c37a91e315c5f7947d186d52ae04f94a9a71248c25c3cb8719ef0e4c67b54a78e1652963618c68a927524c5f75499a91e52645f754a385e231fa5c0cbef043e2e02a50c4ef04791bb62a986ed2525527ea4f84ff09fa30c2a4fcd0f0a16315aa48c4e90b012e065f78b81292152763558542a937516438786b8a9330e1ca3e839f1a6930de61b821d07262dd2a49d47d070a0e7ca495491a922343c10e8bab28fa0e1c69a549580f2026aa48d491292a525e10e8b86a92b51f41c29493843a2e32a48d47d07260e7c67b4d898df247ba694c33f173f157c048823c97032fbca3e8b810a1e0d0426f821900ae0cfc271801904f2))) (q (q (ReplayFast.packedGroup 6 0xb5c4e44b978f2e1d049684b91851a30925c5c4bb0972127c5874b7d897628325bdc49d136d2b865708d60943f128450f474f8e9e1bda29dc02d249d088628a851d0a362e2c5bd822116fa14ec63c422198b608825c5c3a70a361474639453b852e14ea110c22118e12dee25d84bd17224b1c5bd4b7d897612f466292c718d914ee25d84bd0a752d1622a8b4496e714440228c7496cf12dc25e8b5987c210b259bc20109f22fea59ac2dd0f4304ec369d2eb068d152e3698a328227044c2a587a129660f6c1eb83590c6a30d23d0c7a10a962fb23d0c7a10a96044c2af8359184231545998c35089231246278c6709f217bc2d28b81170e2ac2599c39b189d2ac631e85c691af0b2c9ef47a198c2152e08983590f42152c46b49c5803a042246bcb331a7e0e3c6c846a98a9e00cc27f88d68a97152c25b84bd085e153c019835909fe1aa446bcb7d0ad51b4e5ac849f16bd1aa601984ff1ace2df45c08d728a97044c3d0855f06b213fc0fe84b9097a1aa436983cd0796323400b854b09d20d4c9428c870a3617b437787990b4a3262354c55f006632541ac8c9111ae13fc4e283d51916165435484b7097212842518b52938b00cc27f8c8328c217b246bc03309fe12e425e85ed0dee1bcc3619261013e01dc1e9854b0abe12dc25e856b085e322a3d0c11329660f5c1ac86350f41234e27f8d888f4312e408984bd0ab20f4c03b94b307b600cc1ac84ff1a1a496c019809f03160924670474d81ca0422358c74d24d518ee0f092de8c6b0e6c1cb8d608bdb00cc927453b8a3a146c60d92c71875044e089824586b209146044517942a127c5914245874e0e3c5b98d3917fd044e68982450a2e14ec22483590ce61a043018113089217b424383a7071e2e7469c8d268bdb12dc25d84b916aa14fe2388b44822712dc25684b9097a2d9c6cb8d77090e2d5458e8b3711a6044c2a684131b220f7c6b0453b9a26091428b844906b212ec25c85190c6a13ec2f785ed1aee121c2d2863b0a7614fc3d08b0f0d62131a3d0c4b9097a104c58346b1897214fc167878f0f2e1b5c3a086b1251e26ba358c4b90a7e0b3c0818a0f03160d1c56b453f830607ac5078103135d14ee1ac853b001614fc2a68d391b2234b41ef838b1ac118ee25b84bb097212f45a08b3506d634b469c853e8c6b12dc25d84b91b2e360c243847d08ee2d0228cc5190be217bc66745199b2e17d466d451786b235341d3838f172e34e469043f7a7920fda005c48706a22dac3af87610d661bac00584368227121c2d284fb06a22dac3af87610f621acc37585c7086a10dc28b85190a3618d431d81130f41037e1a887d701be1ac2122cd1306b219cc25d8681097a180c1228cff1a3a34242f78b8b18d6235c2438d05071e327c67d84eb06ed235e6378d0903aa12dc25d868109722d145aa88d7089611d494189c5194a0b340a68ab10556330a635cd09097612f4963838f19f52e2e1ac8d09074e2e2a122cd1306b231ec12285ef189e0a2c66a8cb2848b31ac1224c73897612f463992c71a5931ee1ac839b1b2d31ae28e851b18f2112c25d84b9097a0d6c9418c6b258e32a41458c3a98d731ac1458c1a98f312ec25e8c79258e350a122c03509fa0d3425d84b9048a356c9358745244a31ec225835b250632fc10187990a9a154c6d982431931327e25d84b9296d31ee25d84b909b216845b594b71b05091601a84fd24d61d143a487b1048a112a620c0e504ed091627e834d097612e41ad928301ce111c2d085c70c7a190462081fd05161e6465d8cab193e154c1228c7a988313f41a68c4118c2309461782030f32154c1228c209a270d646c383a7071e2ea469c8d328faf121c3eb4c138316027a3a6c74d0d8a027a5d7c03d00e90d661ac8d8d08f236bc5d78d131b1a1a0433986032476304c6aa83590cf612dc25d8d7f07aa0f6c6ce8d6b1b52193c260863d169935fe09484b709764962609cd9d06aa12ec25c8487182635fa358c6b30d614ade95b85fea4b3504c588523b86b219cc25b84bb0d0212e46c686032476520c5a2523b896e12ec25c847b290932e692c835e86b30d646898baf975e363262dc05925091d6e91d83b886b332e46bf8daf18b6158c1ac8d550eb619ec33984b70d0212e46c686031b3a193c243863d16b611cc5ab537f8a9a121c1d94cb99b5e0d5425d84b918274a0c2248cb9051a304a69cc4bb097a52c25d7cbaf1a7133565a1844a98b736746d78da918b633546094c5b9b5e4dfc62d844aa6ff0d646aa875b089235fc2438673096e1a0425c8d8d0c064dfc23b8b54a6ff12e423984c1163a0f7c6b54c5b897612e41ad928319720a2c62d4359897612e425e937f1afe0d64609844901ce344c2238d8d09d613bc1e98017250a34e61c18d388da712ec25c84bd079a0f2c00e84ef088d0d6625d84b906b24dfc6bf928319720a2462d455f897212f4048855f07a5036e01880db06a61b4c94b537f8eb6363422a8b331a712ebe25d84bd073a0de402c8bae99ab0a8462d4b43897612e4a5a4b33897612e425e837706f213a400b83d295db14145cc4ae1896e12f421649bd81824dfa3adc75b1379286625d84b9161e127458b49bd99aa36bc14b8c5a937307945d184c48da71b4c07c4931896e12f425d944e8eb726e425d8931059e2bb425d84b9168612f459884b71692) (ReplayFast.packedGroup 6 0x45bc8a6839f1c8925664ac8e71230e0e1c8cf54fb9ce2461c1cf91c8a9f334244e054f78a1e1492a7ac01b002e003c10a920300c953ce5818a05064a2afaa78c96b065a26a2a61ca09093e2be25a5d4c3136127064e08b4aa34b46948ee83931cf909be64a826e93f70c6c193832913f5412e28e904a8f43043c3d04a2388e2288aa77c1e3064e53649d4818ca9db0c9c1948a34a9d70c9c19489e4a9d30c9c1948a32a9cf020c04081daa54303ac184827088c3172c1b592a108c12d3e12d93d2898711f42388b4e832707940c9435b88fa130a1aac35b06aa112a093c12729960b32a72c39f1b95538e2f891e0a9c3081c104889d273a220aa6fd2cd10e94d2e171934a8dc7184c25081630dc553762508ad6a9b70a5c8d154d983c60c9c1a354d783de106c263549989d613bc2c8534b821e172c24181e90d2e0cac3dc934b0e761de43e794988dc7063c37192a497d30b8ca0685c117d110f621e846a89871a2c26154d58b965152a68c1c90ad9130e0f284c2888311041de8492a98b010c08452cd840a082416344c3865a128c2e094c50985149629285489877163c61d4139a59a04e269ac12729a234d2a66d4cd09e9534e16e87a09957110465547a183d21e82a68c5b705991e8607983270f41533e21e812588d6119c092837aa99b0d6c1ab8466a99708241ad85b709e9532614f9024a98f0a347da53619ffa0e1c7f9465d882e02ec9b04601887a4a622fec6010cba17f294bc1e5120502862e680a104b64a5c3e681ad0e3e330aa62c78f0f1a1f3c3e185fb0cc24a92a61c4831645530623f848316c14d8608a9360a97f184c0b186490dc6063a17fc61505fd52e63e787c329714bae17192eaa9731704a5c536186d617549b054bd821e04e2360c6c1013d1f2e25887caa97703cc0c954b3824e0b320c9c32d0325193634a85c10c994dbe63d8c830726376222fc11508bd19362518d3f065a193295ec6710cfe180a3e5c33b0f953ffe95e84c498f731ec7ff94b32059321e64390151e320a347d94dd99bb24dbaa5cc6470cc217eaa5bc059081152ce14682a11f71387e6fe828b1c3d52c60df8496a6c34d841fc549b83920b3297dc10d19851d0e34e92fb0e85523e34c84c69fff31ec78f4c8399063ffa950c1b707f147d695091f4a90f0e7c1c98fe8a90b37d47f6839f2021520e01d926aa8ff0d8428946d383d203cc19386d3027918fe321863f228118ce319879ea8c3049c1654dd1805a00cc6e8544f88fe50922b4c5690de546861c891a0a86f078c19587b8a86300cc92d9494813b00cc92d809c8283120c0a0542f81e604da6eccdd91bca0a24711524da49a0ee2a0bc03723dd050630087d50db204f60a081ad0279064e2518d3f24f6064a36ec68f0db9504e5ae89cd08ea2d3a9f4c2d51245264e9f482e105aa264a9f4cab705a627329eec9a505c22c029a5c1e926954f261468f0e9fff3ffc78b828d1f614ee63f482cca763010403a53ad8d2a4a5a9cfd39f275a0e8c1ca8deea75b3fb41ce8df4a73f37e480683991fdd4e760bd8316a71f0e9c80845718b9a15c46d9536f9bb238029b6c5c1291e131a8face7f23ea394a9b5ce671d160e1472c5357821a4ee299dc68b0b8217ea99cc69503d612042635337a02a0a047d94f8b851a3e2a998c6130f3d1f4e3e993311bde0e0c6f8533187220e747f452df83e24b7a93bc01124ed1da69b787688fa737e47f783871ff51d5e3ab87d2a5d707a4975532586d61182978c1f108fa4b7a975c48125bd4b9e32c8108a5bf1a749be8742a56f17c48f3529788fa4a3e95b84c6814317342ff409d8142000404e528580b2503a941c7cf0f69037e03d80dea4ef005c03a525980b20dea232c02d08c9316e2118c5a81bf080c06f46ed86a21bb2392c4b30e49494e0f5925289e310549ce426f89e209ba646c1ed191948ee03c8c1295631404558456b89f215aa8c0c49d282d3cfe23f938e9e73106c9f44f358b12526a6d9c1e7273d1fc60e087f09b5f1a6c9984da983da4cda6cec42126ad1b7619186dc98e707946394c2583de30926c8c03323dd363601a926a9b130cf4a434d8383da4db26bfc41525e135de0f7933a992b048c64a4d6b823651fa68cc03b1a31358619294369ab7188ca184d5583c64c926a6c1f5275934fe0f2936a9a5b07dc93b4d27869a4a5a0adc20102b51d0e34e87429a43109c9d84d1382de0c5a684c5e927b9341629285270d0d33fe287946499f7143c91b4cc38b9a0ae265dc4c527ce0fe2659c43b195705c424b4ca9852a0a647004b3980c20de24acc95907320e348c049599cbe0e04729494b839207040d049499296252420b8423167125264a58949082a25624a5c421083e104c4a54ca580ba076a64ccc990842107c4a14c999282108c5904c95842a0b2a646c34324fe1ae2645d011071a3ff2643cc8705120a8486c4c879ef60a2c79c4c8399060a2c1448f6e99073cd415090ce98f731ec87482a11e7d31ee14582891f0d1196232806e98f34e0413b4c7583d204ea639c49f098531c60f181ed03d22392637c7830ee531b654380b912b531ae12d82a698b7161c05d873f0e7a1b343b687b72672034a61dc58d09e9309605c842527f64a323e8c69d0fa1306e05d841d0b0e0fe2604c6710cf2193a5ffc69f0c052fee2c392e697db07940c74b9d85b2)) (q (ReplayFast.packedGroup 6 0x2da468b8c3316ca139c27284f7095a341c1d18b89250a0164ae48bf9007e039c0128077018657345e4803328ea506437b86f319fa1b0c9308091013632042119268ab9b020cae5d245175d57265b49247854230ca5b4c4f707320e541c095c9174234ac626928500764b746ba926b00b22da427384e5095a1d1491295c51a9610141508c07007e039c012808f248d4b7625884b30b4a4b741af55c98a1a363a96ed2dd0869571e04080870815571625a84b10a9a0ecaae1c24719e556fe03d83b4ab6756fcad955c18dea47baadfcd95074256daaded2250f0156ee1258be4ab73039c0124b2d881a2cb2ad9d5b3176d56de1148dacab6b021c05855b38746365211bd22300fa08dc0b286a6a45f144491755b18a9a0ee2ad7d20d27e956b635192b0ab571a6426247b581821ed23a1c1f10e8556a61a085df0d0d15c62418570a487024492155a780c6569aa22d445099956960fb84cca90f19c4206405b80b608629b0d5a5290e4d82ad3c53106f556966fe8def070a37c2ad1c5e508d9553e2508b1c88df178434385b308dd11063128440a5c303049704ccf8656553a666cccf199a076a2edc5db0bb213d2ad0c4230d361dfc8f69446a7e70d2c0db873b0dae4fcaa00c5752801567e2c3841d0b354c160f69304ab3b4a0c5ce559b85d24caaaccc5dd0c05565e8d492391c194c1698280d2a7e7079c9f955918d3256421e4c3c9081d56561148608ab271a7c327559183de109426353c985c64b427cbd3c91f2d1ade35b90acab1f1774236558d85a24f62369c2dd0da5562e29786869a0b34142a45589a52a0682230c47708c1561e0f6955eaafb02bc0fa81032af956162c48b9caafb06844a5957d2529560e0f68348a8c751d4a318c688e4315042c48721289156060f6869b18b60d22387c58904ae1c3c5cec69317391ed62c593832aea095a230c5870d2615042ce87b50f761de4230415182360542a03c20509da139ca0344618eda1182abfc5290a9117fe2a085feaafb08940aa557b8206068a390d2830b3919762c3865c835b0df402e840a835706b40d58720aa6b1cec39b87230e5254d415c55518d26107caa8557984360b329bec69703e24b4423e937caaef26f49c195758eda1c52ab9c1f70d4613424dcc699137155c68f28393235555be28883df0b0155b618f8a32aad71a643478b02aad3280c57f84a115e5559e5a98b5f094228aaa91d0ff073644aa27ec50b09f951860f39522887b178421e52fb85b64bea69ac5e91a694d1e2c593469957189465546018bc218029eac5e928c135160198d4488af12c422b43f7896a0fda9e8d3d527a12aae555948e827307ac09c45178a2e2c72093c127247d55968b783972299558e0e484968e8f1e0c3a34491811e12440be5549aa922bf2974c69925d2166a83ac54d0a9e41d2a7fd1271c620e9489b45918a5a0ffc2c85187a9fe461aaafd55f260d55861cf8387235d557e9779542a91301fca44555d80a2487a281c4ff23d513f628184fd2055556e27f85050a16465a70cc5a50b4e3862aacc04b08c9555eaab8e491c760e5c7205557aaae0e941cf914aaaaf453c1cc9166931b0b644c655558a0a13e4810412d9e3604b47e552578806495a9c5c54f00f24e2c04d55538a02347a555c69917452a4e34d8aab261127be16d8a9292cf27bc1718966aaa3523c2a08ba2973b15042ce4b3b973a2cec1718990aa9f058c24f8becaa9b13fca18554b8d360d2aaa4caeb08f6268aaa3c46d1381551616c82e31315550e34d859aaa831a64976553f83e21a7426387a9260550269779306a6cb184c0b184a1091927be4f782d712e11fae69f87eb26c92cee5ce8ab295a750245ae8415167527e6569831f065627e2569ca35063a2b4aa9ec71d18d5533630094cca6db1a549b6553b8e5624e2a9cc1c903a2024c90047218e42330a393c3390b9a0b5412d87e70e4e1ccca9bccc32a6b06c4180553382e24c42a98c5c12a62503296ad2d5254954c613d85fcaa5f09ec99d4929890624a2a96c32d12712afe0288212925301b409e490186522afa3d0c47b0f411cae4808903064a24a2390c72b0e4154ae0e086faaa530c841918a088dc70cb437154dda9ba2b7a480c31f06562402a93c5c10d1607b416f945704f65052a92c29b1ef5548e0f481df120554862aa8580aa3f0b5454d4a01893a2802a8eca6106462902a8dc1f1098d2afe1918abea80315ec27a528f8d2a172c239928ea7d34fa449b82e111d94fa616e82df11f528fe1688a3e924f249c9f48936924f0b7ca004923884a2b6a474c92711d20b8c16d8922924f24dc47d82d7124d54663478cba929f0ca4193890c8827104c4a755179bf20e347fd551588ea29e2a89c48108f629d2a88c0e7089551de00794769de33bc41c98f02aa1f0704165496792d60b644b35475806651d2931d11124c644da7c0cf81204e0a24871550d8472024a2fbc30305fa198414085f6aa17096c5505509893e2b5aa83d0d90506405285bcfdb216e0a2c8b442b7821a0adaa09d4132a12541c4e35509890211ec5a4550788e626fa790cf21051a3eeaa82c49f15ed540e1458f40a33f10fc2354e5fa33e540c1d2838b1cbd540e73f838d234d467e738919f07264722a80d4b50899535625994d4a9ff53fc1cd83a71c7553fe8a7839d1c9153f61968b04a30f) (ReplayFast.packedGroup 6 0x1912650c0bb2786306a247c4c52756123a648c661060103e619180f898ff092c0d24c6b8bbe182a263c47f098d2e8e2c486992b2210945d14897912e22540124c5585be0b744da4c3183d24eca606c55907a12f6e4ce82d315212f1e2a2854709e92ea6103824e9727142c27f9106970b137c1be4b6789d213842a447dd8bbe0b223e6cc310fba1f341418cdc8f9b1f34618823f048e092463f8bc71a2a2d6660c92230dde51d23e6c7dd18620cfc3e68bc70506337411f824918fe345428294750dee1bcc361926116b20cd4318855e96b308fc63f8c31006605fc63447cd8482091c3e64931848619423eecc31067e0d045c28ca08f9b528c66e472787f64a1238fc031030a027a1fac50507ea51d238dc33f068209c231ac1e903da23da2afc54f0add026e04d8c54870307fcaae409b8702026c6b343818abe0d6431a8d331a720e945d4409b870234345b3809a8c6b157c1ac809b0702343425b84bd07162d646b3455f81360e0468684b7097a48444a48d6688ab12ec25e8b30870312dc25e842f0701026e04d8ba90abe343422a82a11b45115669c8d33096e12f460684491b0e35ec22a89310e35157e5ed80330a162e4a04dcbdb1b46142404d8d510abe18d4686455f897212f42af83cb079a138400883668abf157c64883d52862032c6b3409b9b4614245ed807b006612dc25e91ef0dee1b0c04d80cb0e3710bc6b34635897612f41cf838706b22cc46994381897a359c31a838107320d64699928517511b4634882df0f721ceca5c8738854b169421b41ab8a22519a07cc2d504b6173430a868b0b821c7c38d87cd0fba31ac152933b0bf2191c27c81ab0e5a35841808165006e47bc37b86d1090603e20d5c5c10c2a1a2c12d82d50e3e1f7432385cd0f9a17e438d8c6b267603bca9a81ab0f721b1c39192fb198606dc08581bb0e4e164c23e8afb134a07dcad281530822019c069893483570b5412d81aa8e3f1c7c39495369a0f54f43964cf9ab221ea4aa54b8f8bba119a598c52906ed2cbe21d956327ed0d5e0bc8356965b04744a3c1f302a5230621d8494878f189427a83c70931129e0bd862d0625126e3f287410691111613d85f881af104406b84cb088a035c59684110cde35d49fb4445896a12cc2228b310846251a222c0d7165a12cc690893d08462c4a1abc1750049035e59680d7096a12cc2578357165e22fc460849b19f2129c5c79465087617943128445078613d25c7cd0707120e8c5c74d079a560e345d044a7895e12d41ab849b09662cbca088b2c888b1114688449b895e12d41ab88bf09662cbc253849b1a0e34462f08124894f2cb425380d70bca14a46c58d1107462eb4a32804127ee07249e84d07895e12d41ab88c1117e12cc5978b2d01ae0dec31284f524b2003c24d944306ce0f0e1e18492893710ec5964357965a0d5c21d849a99f333e468383811a5533e61c4839519f1126e25984af2ba90d5e59684b3095e0d5c24d83bd1621510ea218d0707322e82a21c3a3072a2e2224dc4112bae2cb21abcb2d0822576c1ab867f0cf2100ca21846a86af10441ab8b2d03a2102c1de8c9886af1044aed837106ae2cb406b846b0cee178424d840b078e0ef427a801506ce344420895db06e2035c23585dd0a91126e0e584050935576e234846703a219fc206457185b615c2aecc6a326a92c3e25984b1161d35d60e084cc9a6f0704236866f09952cb66ba80d7096a12c425984112bb65764ad284cb099a19c435181c11a6e152429495a3165934de2538d8b1a220e8c1c48363175a4de469b4d11894e362c1ca8d10abb710440e184ccabb357642588423127d57662588b1a9aeb12c42578d74abaf124c24a8679278157564a8842316911896312862909e9574e21d8b18aba3141c6c655cd8df251d2ad9c5250a9214a42064d7596a6108c4aa44f78a4e178427a44a7ab66129c27b95cd09ca0e846ba55cd8742361227bc3a109ee301cad995bd8542313227bc3970892341a253c4a707420e5c68344a789ee56cc25884af074256f41f283db17a636146a58b690ebe1acc3c284a709ce061c6ba8449180d305625884af1b3e112425381871829572e35184caab931884ae0c6a10ca50eee25a84b100fe154c1dd44f7872e035c1d283a11a0e51945d040d7ab66035c287851109ee369cadec3a11b1d13de28784df09ee362c1d18389175a34dca378361096212bc20895bd1afa10ec6cd863d16324e8c58f55bd89ca366a27bc3a109ee56f2934cd492b8a1d7c9348d78ab7b352c6c29219ab8a56f421c44f7874213dc90c8c4d1b0a2f4c21c80330f0a570290cc3a1074a0e2cae484df09c20f7490c8d7508762e84a378d2aab930e842728d84ab7f0a7466f55b58a9e4c4a934c7850871035e06b95b298df092c5de4b69896a12c4adf40d781ae2da41cb83951b152da606b8d110742341a5b2c03d2b69139e2d284b1096610d206bcb6901ae33e41c682291711139625884b30b4a10e46378434887312c425784a481af2da461980d705422fe206bcb6924d2340c61984f701ae2e24016947d0b4a12c425995c881af16942868d1718662d9427384e5096212b4259928500b200fcae78bc92b9a009406b80e308721dcc3ae95c519fa1014ae555cd80b24a145b284ad01865732ae7c5a5096212cca3a86ef2b931dc421a52698a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x20a423a889a90a335dc97e8419103120de25192fc904f08241038d12901f07b434d8c5a8f73161c16792f50a8250e4411471183da552a2a8c4170846230a246c31f2b050bf6210937c846b123411a88370e22216a11ac48d10ae21a4193823501e6209c267886505fa35dc40742fd891a08d40798827099e2194b0c8857064e21a424f885b10c215fc310864f0d3e21b4407842525e108d642b832703c621a434d9619068e1cf43db87370e521cec38e848d10be214c0b0863110a253bc18082a3054e0bf430786630aa2142401980790f7208d4432870b24461b0c3d394950abe1094aa1485f8412081c19892ba90a31234104820504b6214442f88650d421ee433b952b0599217e10482051b16217c42b832703c621a434d9619068e1cec36b848d2bd2216c413857f02364ad416647b98f721234350885d8492193a3dcc48d0cae15fc42d448d90d2215c4389607106e078c19587b90e7e1cdc39e86e10e521edc2468861199e214c19a8d611aa22fb442e88649aa303bc1468d50891b215c0f187b90e721f0c39f87350dc21cec3919619065608140b184a10c26585c95293a9031e12344368827051a10cc6998f3310a24f4c42f4ba98942577242ec8570656078c34d816125820634250809510b621845d48d210ac62174acf880eac0f581cb0cc857040a0b7416f82d1104e21b46998850ac0f21c44349607048e586c39f87930e761f3c43888572b72214c18f88690d36203cb0e88651aee1274430817126225862b0ec8570d360824102943910da03e44288d8b0bfe217ab0dc87110ae56e4429831f159a21a2b03c8572b72214c18f8acd2c0e56e4429861510ae0c7c34d873f0e721e4c3e186470c961704436943910ca1274430885b02e202bc988880f2c33513c41347e58fca1d046aa56178942576ab0ac2e72bad1ee642b8329041208143dc940d059e0b4441392b910a156e61048207065e56e2b09c57f015e2ea2b03c2070ac6093c057885aa57f0824798828b1e25324664882b89aa308246a88fe6999f05ecb034bed8656128c0f292bf199e2fb4429886102ba581ab06c69726094c960fa81a08eef0dac3b2877707f2199499255e988ea57a2a51d0b1216a17bc8565335810e4cd28bfd4a3265504063488101068925664ac960d22fe0e541c18e5cac230ca450b4e7b89461f4270cc23f062d16b670c8e230b5a39eab07d1c50b5a4362b06d17f1c9e0e24728517f87220e8c1ce917eac173b848b281871ebd58260f281e303c224cab03c209040e18b418b560588763ccab01c1e303c22052456c023002a225c45688851172514c43b560186aa074406180c502b203540aa55ff98e20d0a97ac69b25e957f6afe8e3b0726453aafec387070a392262dcc5b2a9557ee0369304972f1a745cb55f98b3a0834afbc535045957d6207842eabe31624af8441b8176106c38694d6abe719e432955f1841a095aaf7c5df059557b61208b3eabd719dc3294f2f863a0d222b8c6930a8215c2792c1e92a952e5e5cb951a8e0b0c8424f87048e431a4c3904f0f9e1e3c941458f2eabd3043c63a55e783de1c3295fc325257d57960f9819f2bc707240aa55df8d3616729d4c32b27de4ea4a065473a8e6560a22bc33708ae577aaf0c745035d577e39f8d54abbb078c0b1818eabb7184c3488648a807500c6b055d78bbe0b1aaead2250e8a3632adcc16f061d566e8aa838522dd55b60a68074aac70a7414d8f7eaabb091c1f7436d86da42b2920d24109252e3601685051719556e33b866d0c0d2afe2918abeaaa307bc068553d812a03429fdc1ef27f61312a9bc4112b49359e6b38d50aa1b15341c046e7821a0cec37393eea73340a47db82811f991e5698d93990f2953ce23e9550a82b07240e081a2a69f4e9c9a789bc98e70a747da470582c2079434a847318e61e3c3c5878d0f9e1ca493c8705031e09fc1469414a75f0ba49d74757a25e40541479168850b0a1414e8d50850b0a1479182871e210a16142829f1f790eb63ab83ac879f0fec1e754b9884252ce23e82df25bd4b2619792c8a94f0b2ca51c52f0bd251ba3b4c769268d510e0bb950ca847079424f8ffea64f128c0f29326a78714bc2ee946e9a5f0f5469753b38aaa155c34341278bd2049a79dcf7f1e360a2c79d53ab852e0a3c8b953858afa15dc27a519f8cda16e2568c69f0c1527dea79919f13ee0cac568519f863a55b27fac5dd233d13f6aad84fd1fea13e47f952fba04217c481252b7a56e478a942c4250db9265e4d48323132d2b0e1968ac2a43b0674a6252179f9e17bc7e9415ba91248740ad50c18fd200e2799c11d1b4717742354d7f817611c46bf93e72b21364e0f2849f0989362e2f494b29b0f529c60c40a18a8202826bdc32304b64f8ca1193d29aeb14c410d8039043134be69783fb06ce003c008948d06f5359e145829d05423cca6a8cd5105120a6c8604d519ed20a0c7a14d338bbe566a2ffc5cb08ee17fa68ac31d261134462b79217252534360b08325032133760f2849f2b564eac2464cb18ade57343d749f393f654a44f94c1380f6304a625c50d0b0130166c98c4b067e0d04150828b180a4f7c6584cc389764e122ebc00d0bad110e271858082eb05d422184948c8b0c2413c41af8a16363206ac03f2b71033e06781af01a9028623e8699083e02822dfc5bf0ace) (ReplayFast.packedGroup 6 0x25440884251b5102f630b866904ce082410380dd2576044441d82ad1106082410380dd257608d405e8251111e1a74104820701ba4aec442857f049e02543568812817b082410380dd257608d498182530e7e22140d980b9017e02f437080d8855b082410380dd257608d42c4888e82230824102811104b640da129d30324fe095a088c267046a08c411986170cd212bc06e8631067a08240fd825304a208441588fad0cc61a7498187370222191c0b082fb0afe1fdc3cf90bf0ba214143574111a6061cfc1048fad046a083c33484af01ba0cf40fd81bd021a044415690a508ca15fc1258ec3044e089401990bd1c2214ec37787fd0d4d11961048fad217e1414103824f012a1a741128e1108ca2e34356c4252665198e06e939511290ac611a825104a612bc19e82f70cc60ac2334c1f103ca20f2331c69d0d32228230bc617046a227c40f88db0172108ca28461781ba081c04a824f0afe22c2155c617113e21244588209040a362c46484b303c6081c06e92bb111a058411a857f103e02e4155873f2b060d0c34b82cf2bae2372155c0dd046a0cf41048205037a042c15546478412081c06e92bb110a058442046199106058441e40d9840a3e3c104903701ba18c40fd82070afe093c82280950a9e14140c687f50ade036401b92610d59185e06e82b30afe158c44a8841046a22cc6d78425102d0ace32b80dc85574e3416642678566099c44f8849046a207c46d929124fe3452133c2b3046a081c1338815107a228405c81e10d324a44212871524fa1b343d980d110c25162133c235040e07c4133880d109602e42c49291084a1c5493e86cd0f660344430954284cf037411a8209040a081c18e81612062419c981873724fa1ca418186630c32185c12a80b9017e02f43fa826720e2205c155857f10224e3416342b38412081c06e92bb046a20ec446888303ca204c05c888f0b124a442128715193a1e4c3669303251a062c0684267840e3e6c1049067040a40c40fd8227044a420c702851d09fe00b4375879b001a484c13393f481bb08d462d82cf01ba22a447088250b121a6c0f686fc81bb316c43280dd03c607b40f4880d101256e417282eb1026204407c882281bb21943488c5b059e0824103834b01ba183c33186130c2a0c44445888f1026327420e8425110a221c690888c81bb21943488c5b059e0d2c39b8227046a0cf406e82e505d60ca415988690cd2191c4114869846a0814103858911be17048428253208d19a639b8691046a0cf46c188df0c8f17342e08cf30f3d0ace39c87c30e6e1a4411a866910fa21fc2c48c9d0b82191c2ca917a81bb21943488c5b059e0d2c39b823501ba19a41598589059e1bf66c1834a856720c4159887c8cd308d41048205104220442c48d8b10d22fb440d881329aa208a06ec8650d22316c167834b01ba1cfc33486fd10121fd439b87290e7e1b844328c5b044e08941948ce71026333cadc881d101a21ce25093ee8dfb0d2c39b8235067a1bf464e80d725ae1e7a37ec23501720d2c39f833d106204340de80d72bf519a611a833d0cd216244108831017204340de40dd8e6e1ca44328c5b044e089411a8209040e057418780dd0b12223c410880310620c7c1598ce710f90ace10482051b162fb446588df08f6549a06ec209040e057418781b503661ce43e1873724fa21943488c5b044e089411a833d04ae09543cf8521056622242ea85cb0b9e0ca406e826905ee38449fa8c851a9909a64398bed112103761048ded1f5a4fd437e82f701ba09a26a6c691005a47bc19485050b8a191a444c73724fa06cc11a82550412081c0ae830f103622244658d4d19390ace39b8209040e05741878729040a362c15987f51026204418f8ce6856708241028d8b0e6e49f40d9823504ae0cf434881b50f3e081c0ae830f1b0621f4447883105660c7c0368e109b07108c64e4d4d863e0bdc70890bd01961654761824b217d327639e87b70e7e1b3411a82072a8621846c1486598b608d419e8209040e2054450949b0b121a34a708865036a0574187888302c205a441e889d1a26093c6a68563113e10940d2939725da4ba40f985c925e2214a432cc5b29c2228434682350b12205405c949b067a0824102886510ea362c5f682e51136229441484b30b96043c8ff486598b653844508235102a02e4a4d8227044a082410394ef107a0cb464e8883199e0c4444e866d09621284373886510524ac444f4c9da9361fec11a833d041203e412d8ce7114a327439882eb037a043441454ef8d1a526c3fd82350412081cadc8d131106093c191825b0ac6339c7088ec30e5e032c3db9458a9c32054b0181e7107a20a4adc82e505d6220c43a80f91149526e30786130c2a53829d4c7290b12185418094550466191c2b385aaa5e3127444e91fd27ed4b5e39b927d0e7e0cf405c81ed0d724b0615a81bc9aa31a44ac18d5510191f964408d510fca20e26a8c83910e6585c667887a9a2702bc44a485b8602216c1814ce7846a08240fd8205040e096c8338fad206e42f41808e110466083c29d802d046e1bba62dc20900bd2fb610482052c2921c606b8ce690db00d46344869841208141038311061e19dca4d4865846a081c96b8c2510c3158c04a824e90b708cc2d542f98b3a019cafb42b185f20ac415991fe90af07b497a4853913e)) (q (ReplayFast.packedGroup 6 0x207a156c3331049064640a801b002a205cabe880903d201d4a1c87b9280d063611a85a30b1206441b58819103e204c0c688250d1a0ab21c0c47b0b960b8499d42ad82c208d406084b5017a0c6410482052c0620541a4873f0e6e362493e94550216095c2e482b5059a20420c6c1610fea05fc11a8589017a0c6410481fb0c62580c40a82b115261a6c6d78349055a13e439f87370dc21db493e818d27064d1c4de85530a364e2c357803304c63c421b5c2350172168c2c480bd0632082400d84ed070218c41b58a930d36561ca28958309f21cfc39b86cd24fa1dfc94882570096153c2af851d0f4e1ebc911920d0df24a8c109947507260dec12d8fb086d70e040bf889f05622264104801b09da00541bd8c8306d6226ca25882900ea360a088c0f302210e060c8817f066a02f20c8c5a3017a0c640c8838110be22a4ac088c4870302f419888248323168c3468ccf05de08d42c480bd06320cf4b0181911032207440a84b50182058c30984a126c60d243ca85670e7e1cdc39a876d24fa1e7c96d9347137a147c22d4191999e02f418c819109422274ac088bc832308d405c868d199e0bbc2c480bd06320e0444f87fb11322274a4d84b502c61e541d8819118360da424793ef1052512c1b5889a891f1a3411a8589017a0c6419e86db0dc249f43bd879f0fc64a4496d851f0fc2116e2d482008323058c11a80b9017a0c6419e81fb0ece1dbc3b592790efa1f0c38b86e50cd64cf40c892db254a095c0278521056a02642d4845b0bad0e0611a80b90d1a162405e831903f6561ca2895830aca025c04c873f0e6e1b84366876d24fa4cf43bf929104ae012c951870b001a0d3c60d87fe81e307bc2578235017202f418c833d0ff62264441858b199e217c44e88a902c6127c69f868f293603c48c040f7999e217c46c40f1aa324f6c3c5848f284615343cf85c50b7a22341d880f701e2147c1c048b3866602f22d1c2351042168c46d88c3017a0c64450953f26061cfc366876d0efe192e1c893468b4722cc4618ec311c2208442581e1046a162c25a8803017a0c6419e83351142333c3488d5111a236a439f87370e72184c250809701321b8439a876d24fa1f0c3cf86490c964cf43f09317268e4b8429085a32a193b0e45988a1099e208411a80bd063220c416e95ff0e7e38463669352916702f419988b3046a55f4418882111c2228405c869105ba57ea6c1c06d1bb135d65c68152994b0184652485785be215a6b8c7970e824f22683cd0727c535b67f3828d1f59359606280248c4b10eca6893f6891f058c0f2848e8ab310940f792d289ef0f6c2ac85110a520d9c007801106f60df41e8840309ee189434385490d3e06aa6aec50f008a0f741b345e188ce34242f082749a9b01940124d458df607049fb4d1583ce01b4689d2e51739340619981a699f314b4ac54cf385be54bca2b435586aa4e12673c355280103561aa80d4978f0d545e343c786aa0f1a312c3550c4913de1aa84f686af0d541ab416d86aa05b22edc3550bb532b61aa93488e070d543814c9d86aa54e2648c3552741322e1aa94f498770d5461d40fb86aa03ea644c35527f105ae1aa816a8fe30d543f84c8586aa4ed262dc355259531161aa928697d30d549334bd186aa480a5c6c35524012e1e1aa9204804b0d5401244f586aa13d246ec32327c5232639d87370e461ca464844d38c7a134a26cc4d90fb120ee05e885f066620ea458c5a5112b2e045c38ab08fcb21d405e8319066a0bbc3f2488d841208141508f8a817f082410280bf10e922266458dfc910f0cbc084456d8ada0cd2246c691091921a6195961690cb1624aef428586320a12263c1eb098d21860318d748bff1a4c2ff48538c42193a279c1f119f10bd634b82f484df13cc13742b38bc20aca424c69d2a35191607586448c6b07c431a41ab87b606aa420c69d2ad51c6e072871a8fef035c68047a181ae3592392c0d719591bf606b8c888ddb035c62246ad81ae2f42353c0d71ad919a606b8d5c8cc7035c6b8464789fe351230bc1e51ffd119625094be85eb0b8c3d0426f8bc609ba179c69117d10ace27594ce8557077ca5d420184021bb206ec33b0e49036618d9528817b0acc40b82b30cc622cc0f682b301b202f406e82350b124c1c64e8411084a0aaa159c0bd2c260372155d3231161036606c80bd293e037206cc0d906360364104820701ba4aec11a8813111e22340f68589084a3274aa582df05a209a206cc0dd1142205405e80d90556527c44f42ab8a6a08d42c480b90412081c06e92bb11060cf42578699084a07bc2ce87bb0f6649f494886b905ea0bcc91581bd044e172415a94de81b3037440a80bd293e227c15580d9017a040c68981a681b3227c06c8828855707bc11a85890172081c21295912a821e442b192072a7a093a06cc48110a622942ee8bfe817b036440682b301ba02f411a884b0b1220f40f682ab260d0ace104820701ba4aec06c883b063620f2158c023002a133c08442ad81e6133c40442ab8d424d5464e40d98566158c11a866301b2037405e86a1055616249aa932e855703742bf88b284cf1a8492a4111899e20a206cc209040e037495d8321064e220a05ec663017a0c9c05e8209040e037495d831b107502fe95c8828817b0aac30b80bd10ea1a7406e8235040e21f443b857f049e) (ReplayFast.packedGroup 6 0x427474191e721c2417c81285fb0b4714142a7804b0b5513c605e82b7048e09241138225026613c40264551821e2cd2278c5c30b820fcc10484f10aa2387c81590211d66032c68f9011200e0fec2b5c3911ff915461f985ef1d5e408c6fc8d1f0196400c80683fb0a3f0e4c7fd44f18b8617041048207051613c428f82f320da17bc835451f9d8e17bc76244f1a1ce17bc86f42b7856e170c2e082ad026601341f980bd04120814124824709163e347d58fd11d42347c7e284f10f4e488c9068c1904b62afc7e183fb1f8e032c6f58229242e3f2a278cb811f99122e14590b31d820bceada9474856f0ab4099804d07e602f41048205216a3f4c8208249048e451c76f854f28ea1bbc3799223241a48949308c191c1a096c8918abf22320fec89780cb0ad638e41149144855b082410390651f320a2c83e413384120814156813310460adc4088d8b058e4ae440d85c9101211ec17082f30aa10ade15b881d104204cc4118693046a162405e831905aa17343e58813017a0c64adc885f102a203441285c10203184c2508100856f04cc41182ad199e0adc40942f3817a0ccc40a82f310490ade10482050916202415b82e11022362c40d847b0d6d122e104820502524ae440882d504b642d481a8fab2946170c11495591c1d04ce1568bed102204cc6678813056e556c30482290e12055c026801b09da56b424b8499087611241de837d0862256215bc25b017a082440482d30aa242d412483332166209431e90ae82670ab440e848b09622fb440880bd063208d419e8209040e556c30488270452204c12d93e302d21cb4398872326ba2024169810d056e383c83290ad04a204cc0de448b903a2fb440882ad091608a427885512ab6147a2a8c80d00460054404810901e64afc7ab451f817a0c641048205040e04a43848157062e03bc409825b1a0e383c81a8fab0a125562278cbed10220b4440a448b8c120ab641080bd06320b3c1138815159a092439d873f0e6e1ce439186e10f860ab44118bed05d62044404848b1026333c42f832f103a2094406848f82c621ca245c809021a1cdc394873b0e4602f418c825b27c62d3c464881d103605844068489ab3219b465942ad902a1a6c16782350b1202f418c82ad05ca20442e684891036122c412833110261f2c40e88530cde1892245c0bd01f217044098ccf065e2074434880c891308d419e84b3169e1e7c4098ccf10be20743098824855b17ac40a80bd0412081440482ed1b16206c2e5847b05ea0bcc156880c88b71a6c9824459815e4c42050c2d50141106e452854111410ec60f993110206578a1a7c6990b390ad605c8558846f070c268418d8846107c40f409f88462042026c09f0aa2013204fc821009a108c20a8818809b02f418c82350b46027c11b80f1031a0132078c1ef01721a642c4876f0eca1b3c3c587b301a64d04ac8404d8b4603c411b8899013e07bc11a8699095e162497c8c1b069e013497495410912122c247404d846a02e4026855907262fea026c235076207bc24f8489091601349d3845b240e1e44a47404d86a207bc11a80b90d3212bc2c480bd06320cf415a8ba3291e106c27c878b0052013493e87290f3e361c42d8256856b0da434c84af046a162419e8209040a0e3c2ce922b0f761ecc2e484591b1249f408582b504ad0ec61d881ef01721a642c49291269e1c5493e87930d9a1ecc6c980d328b2167401484f92955123e1b482350b120cf410482051e6a166c9cb87bb0b9211646c4810b056b0ad4166846d10f1116e11a80b90d3213c49d3434f846e168c078889925f2027c11a86990b120d3c38a87bb252251642ce84f903210d3e11a889903de02e436680d30f2656441c88c1a846f205407888251032027c11a85a30b1202f418c8851260607c4aaf873f0e6e1cf43b6927d0f6e4e0c4de886509f222cc406849f032351b491287a481e3168c04f8699095e08d42c480bd06320cf40788819102a2144a9f930303e2557c24e86370e7e1cdc40e879f0eda17249a3836908b2504440d40f18b46027c34c82350b1202e40f7819101e2166caa087bb0d9a1db406982350c962262078c899046a02e411b84a30ab2162469f878b24fa095c025872903de1a643c98567095e02f418c833d19760d3ca4d87a301e2058442d4237846a162405c86991132116c9868235017216240f7845b0e2a095c94885650ace1a64257848f0ede1b3c06980d100961fec11b448f98360e4c60d81ef0d320e3c20d42378e6202f418c8235067a07ec0148d8718d2185435f87a3046e216a22dc56503de1e4c366876d2856034c068802925f201ec3ad436b83de02e439f87930d9a56441d380d2832308d42d1809f017a0c640c6d53f268a4c0a04fc5a3017a0c640c8809f117e560444f409f8322168c0c680bd0632027c1b58844813f116c24788b90b46123c00f80bd065e06440c680230036005444b868d046a02e42c480bd06320cf40fd958728a2560c2b385650e7e1cdc44288ab0ffa1b343b6927d0e52185425a877f25f24a4412b879f0052012c03d809e891f55f411a81910172168c2c4848f10523454a1c88a4891f08d405e83190d36560cac0873f1c2220b204fc09f10b608dc35f445b831a02f422d83331089116e0c885a3031a02f418c88b306d7560441e4191831a168c40688190322))) (q (q (ReplayFast.packedGroup 6 0x234447087c9262d013e1048023002a089417588310212360a00fc1b5001a21f4401806b013e04cc05e8319046a2284123832f066607b41a1888f11c2514c39d873704b6185446587230e5254d417f93e3060219942e988d1191a083c07b401b85423cc2006c1b5026608d405e82090492091c00682ef0036196c34c869b0d1a227c43a88a904b60ccc30c883d05620c140888f411d263d0c788850105e5006e00680bd046a09242c4806b036a027c099804d0046006c00f8015009e21d444b825b05de02f403e83330d3e186441e885303c2227430d80be80fb096c17780bd066a22a430a93d9113601f405f815d02d222741de88c0817f08d405c80bd06320cf4180872d0e621cbc39987230e261ae405f81bb0cce0ae205fd2c10fcd01f60f781e7113e55f4414404f801a0bbc05e8235048e09242c4806b036a027c09980b9009a0c6419e81ed159a4ffc646873f0e6e1ce439487c3017e035c19a807d0ff2220430a8877046621ec2588169037a5154027885b0b8a4ea203ec0bd001a0bbc099809f036a01ac11a824906322b3439b8729017e035c19a873b0e46162464693ff03da091c026825b0422083c9f1818d046623644008615060201f4175882f026650e49ab88ce84674d6c1de86770cda0fb420892f5046314d4301418d817a0c649f1825b05de0cd400d801f115e22b43fe88b90c2a0c0407bc07d044e122206bc0bd06320ccc34f883927c6214c42340bf813e02f418c8acd0e7a1edc39b87290e7e08d42c48133191a07b41778249036a02e419e817f02c20cd434f80bf0ff2214c43d84b10c3606f43cf804f10b614f4a2340bf82c202f418c825b017e0c02006c0bd046a09242c4806b013e09740998319001a0cc441d869f04d2220c34d8acd01ae214c44540d78e6e08d419e84b102c64b5c3cf80bf8c1e193a006c2350b1201ac0da809f026602e405e8319067a0824103800d1152220444981ed0d362b34adc80f70e7e1cdc42784b102c64b5c0de879f021a183c41a831705d65654384400d813e04cc05e868d001a220c19a817f01ad003603581b5013e04cc02683f3199e56e405f800d031a22740b1883c831b0634423933f115e233c0fdc4272b950636346816301af108c11a93ff0b1202e405e83191b52561c98280291b0d02fe05e8319046a21d443d8839159a02fc9ff400d846a56e4667868d0b1201ac04f8133017202f418c833d001a526c44e883d0962078425093c70dce226c41485dd05d63ccca1d8433031a0992006c2350b1202f418c8acd001a199c96b400d817a0c64566873b0e4608d42c48c8d04221cdc39f93ff0d1a02e40fd8231037612c406b82b9108e20046d4958715264c142b3800c846307b434682350b1202e419e81bd0f3e043408a8613118e20bc42385dd05d64cfca1d88ce80d706d404f825d026602f418c8235067a237c43f858900d608c44488ccf11aa12c4452885f0d362b34471873725ae4cc2118c06b036a097443f88df013e04cc026825b046a02e405e8319114a07b456680dd0e6e233439493e306022354307931f116901ae11a825d11be16240da887f100a027c09980b9017a0c640d888a50d362b349ff8c8d0e761cf410887230f6e08c4448825b02c20ae42e88423288e36a4ac39305166e01ac35f8c688463333cadc88d502c6213203ec07d036208d410481fb04b6059411982b9216a3eac76085d10a1200cc90f41b5813e097411a8133017201341f980bd06320cf410481fb040a362c1238bed036a237c40288cd114a162425981ed0d362b349ff8c8d0e761cfc39b823104661b5c38e82af037a057417b816102ca0bec426879f0b9214842e78d6b059a20cc0e081a101de0a9c15181370a1200b49f842af840a08246c58bed119a042c08782c505ca20ca0dac2a9017a0c6411a8bed04d2237c4528ccf2b72217c56693ff11aa213447180bf8e7e12840b186130e6a4e9204fc25d04120814167809f2bae4ae441982dd1149027e04f82d305ba21d204fc0bf059e097409980bd063208d412482b70b4616242788333013e21d4454825b0d1a526c3048535288e1ecc93e87290d720c0415781b528a9027e11a8589059e04cc05e8319040a07b4168869b260e027c39f873d0d9a1edc17c877e8b472284168887c89e302f4177833504ba0adc167841ba56a50f215bc87f05a2229205fc0bf05a20b3c12e8235026602e419e88a5114220a44418589199e56e442f889d107a22a421184b103c2058c346949b278e226c2ee8f33287610cc132ccdd113d097e2ee8606817f097413480bf2b72217c3f240bf999e21ec1678133017a0c64104829705020a6412495b910be3eec05f8839110218e431e81ed02c651ca12ec25d059e0b7c16a82e1017d097611a8133017a0adc11282270492091c27885a90b121a4c12f825d0a82099494185a2801b012c006425d9d1a097474542659e16032c2ce425f846a162405c87fb04be150478580cb10ad097eb068e8d0b2a3a2a12ec5950bd608d405c960d0835003601480790a9e00346a9825d04be487a006c70124260034132879a8b471a4c11a80b90412081c21185410e1e42848f58e8b21d240b42d185f88b5308d405c80bd0632200c45086972b061cec3e785a90b5617e41d383a12c1916ae10482050b9a172c43e8d8b119516a61048205040e) (ReplayFast.packedGroup 6 0x1fa432f94b4801314042a68351090e16943ce84dd0eba1acc004457984ba193c19f83348ae73cec150828921c115467508fcd030e3c4a29ec17702e60092237c0430286052417f846f0162065416945219a6e133228cc2d705c62a8a27bc41f109113c623f8421172d12f60e1934c89770d0408d81da897335c499c44b7818610ba09dc2eb0d4607dc2ef811b1a6604ec30544ad9ace35b478a43c388760f0a245c43b287d122618387e888df003417f804301f602c222fc1f708ab04740aa444f8a16520a216cb87020e252a20cc08d03b50f360f182dd285d04d6175815682631774305412d825a04c409a812f1e2504c66f581311ba904b60968df88137026c65243cb813633e21b5c09b09ed0d6604d93b2869b026c2374347813631e2182c09b1a090bfe04d94e680b7026c02d42fb813656a217cc09b24890bde04d938085e7026ca0542e981363212169c09b24690b2604d8c44855f026c92442ad813648ca153c09b0cb1097604d868683b7026c0ed42458bb6181a108c09b032a4b9a107c09b194a0dea089c03300623c4a04dc113013507662408aee83ab058ca1141cf819602720e3c00f279504ee11181588227071c089825d097612e414b827d027632fa0e3c11304ba083c66d8cd50516326a09dd4b50895044e12e82af041e044c122813b0542336a09dc2af0226091414a825c82270a9c69c825d055e1a0410786730c0a1124077811306b2146409d8297055904ee107813b03b207540e381cf198a2f0c6658ccd07ba084466342a7841e09741538b83052e2ee2156c13b055e0d646a18be707c20e2c6b9425d855a0abc1078c29186a319c12e8bbf0532044a156c2af16660d62153c2ad00ce083c0ec81d5096e12ec0e381cf02b227041538ccc857303bc219844c8563083411642af841e07640ea81c7039e11541578ccd198a0e441148b82855f0a9c10782ad03aa12dc25d81c7138208a40ac42ad841e1a043398606854f313c14b8d96854b00fc08442359c320cd2110c24b07d10026ad880090549083e1138359044208d410782a7055a091c67a42ad86b2083c11a8221054e04ec33984b70d0212f41238b9919c20f84674860319d617bc56942a786b204ec15383e1053a35cc1d08d96854f0a745cc8d1c84d31be4672422186b208d412e8269048a083c1108c67054e0ab461a834d0482092c61092ab18c10ab62d085a5193e3122153c641048e30ba134cc6701de113c5a18b9084bb04ec25b84bd07c209a211ac359046a0972134c949188d09761128b79074e313a11ac23517ce044c07781d50ce612dc25d81c70d02180c6cb89c1044a054a11ac3590ce612dc25d8681046a0a84122860317aa27040a683a716dd08d615081128467007422341bb921a241c24e890882d307a42a8413b82d204ec119825d0cf6071c0e787892af608cc16484b7097206ec2398516846712e41648269046608d45704269827619ec0b486730caa071c0e78c7e84bb19ec25b84bb054d04ee0b482c9096e071c0e784b9097a097450c81a301de040c151847503d6043c134813b0dae1e3c94d9281291d09a625c82c9056209720b4c2c9097212f418c82af04d20cbc19982ad143207c434e8169160e2c7c5629453153e0ae41a3873f0f260b4c151847529ae24fa169c1d5038e040c1748154857309a419984b905920ac615681d5038e0b3c16e82b082d309a419984b7097205a494d42b1a7260a8a0b4c269065e0ccc164849d159605a430d84bd161a12e4156869d14320abc18c85872b1a2a9415884190b0e1a7419b80c124a6094c151820d1a6509a633d867310ba09a2157c319059212dc25c82af0572145c16481bb046612e423982df046a4b7a157c319059212dc25c84bd06660ab450c82af03e211cc2e582df19e64b7c586841925350b2633d84b7038e073c1648ac705a609a419795ed03490b4e33d8673039e0cc44989432859312dc53284b712820bbc16484b709722c6425e8b0903aa1a04590842d083a357c2438d470f6a0f2c1e6820d09de007413b82d3195d0b2625b8ad9096e2d0c1798ac709762c4419b82c906360bdc59185cb0d2e0be439b834485f312dc25c8b190c3612f458484ad0f3e161c59042f796860b2425b82f3158e19ec17b8b250f1212dc5a182f3158e0b2417b8b250cf619cc42e42f7896e12e458c8169097a2c2425d8b111af62a8496189b1021e07a4a06873f1b122992179c67b039e0c4c198832f04d10b260ea84b70d020b3c16482d115410b4e166950a857354244fe42b798aa2b74170899c856329ac24e8a62855f508459542ad95ae127456f42a78f12114a151cb7b135d09a625b84b904cb09745928b190942284212ec25d142e1274507425d893e128c58f42358832284c24f8b1a846712dc25c84bd160e2c2424f8a0a842312ec25c84871689083e27d84ff18cd06ee5c58b7c836b09dc166418d815e069a099c2e12a61044633f86710c0d03de3478d9c81af524c4b4831f12d502fe2ea845e813f3c84150950280fb15cc2bc85da80d7030c0628c88809f17840908468809b1cf43db868d0b1210941b5859c803f3a8476f828b1d810036099800d003e212c0f081b510fa01ac04f804d07e602f418c82091142092412383430e7e1cdc39a8729009e0ab403e825b1ac242d47d58509091501f64478ccf10be)) (q (ReplayFast.packedGroup 6 0x2b4e711827d1c0127e68538fc10516442a269c50509a647ba0d6c1ad1661208e0498c9d1a9915a62b491ee81af035c41189a9063a266a467c9f9119d2a8688f85ef2245282ead38aa09263282c85549079262241a565c3a71c9d2b1e0238702958b14a42074ac3838a074c0ac4abf83864b62553c5290ffd094e2c48252940328046f54aa58f3a0b2a550d3d506ee2ce429782ca872f53ec5508e7f072e394a550c3a50732463a54fd1e31ac63a0228fc51f1bf1298e29487d2945f0f84218447b96c211ec5a647a58f4a3b7a513c29d21dd28668a38fd105420a2c7aa89952165283e26e844a941744bc1458fc692ab12844aa4a0187223f0a4c8c5892a8125a6719863d1c6d25060d4844a92634eac7ef829320491b963728fbe920f3f2c93290f0904303a413b47138e262082471c5ab0352039422648e19876101a467c8cf15820c9458248c59e1e231414482a120dd129e406823f094d237eab2839523e1236e1cd901091b32af41918afe91ab0a74a9245c58b8a3f6a256cff1232a0a2c8624285850a12b2468c8d115be0cb44fe48d1864e5842467c9f9140d23364d08473134d227e0e4889e91971a0c33a8602902319fc40840eb84ee52641a340e981d203aa3f2d145051642c23cac7e50f2923263518c6a918f177c30148c59f2e3ea245ac8b524c5230e7a98fcf051242c2460c65f0fd122fe166855d8fd2112a2adc3d10ab6157209ec0f3027922f6143829d1f6522e647789b3084a26c22cfc4df29210d362cf834c916b22d48838383222922d61c7839b21f522ce1fd948d24b10c368b28ef9030a3dda13cc30d294209e2457c6770cda180a456cf751dee06148b148ab8cfe19e42dc8c3a915319dc33c8532914b14441ed946491431e7443c444389de110a44fc1c1033d152e25f854a836b046c0da489d8386580244dc4232b0918a6282855e81e310940784461882a1182139c5b504e50f0e31483c29133107497c412182423fd244bc00d0049191e1508646912712cc9e3489183c251ca22bc4a108ad1b9e0ef86e68b7f1a4c2df488f83e65622446c20919211f7e14d829d1ead169e2d387de9117525ca5a487f8112023417c46378c6e5132402c1df100921f643e832910fd221614e82871f6d217642e8327065a11f4582488394ae4a3c52f4881a9fa281a43fc32d140521f6517832715fd21ee16282cb04121e7243cd2cd195921de16f82d515211d9e59d876690eb0b74168899081d703ac0ed487395ba170456f468b8d1617042fc485f934611e457540d981b22b0a42ec47d10a353b450347f9970e11aa389c47f0e2508f6046823c8da31fe412e41e983d20ca4368484f8bb62ffa139c30b04e52136722916f074a458a425ce49071e38f2423c847105f20bc1d1838d22a9211e72091630722454a422c94b020e05e2317c3931be90d5e1ab849482f307240498bd082e70c540b985ab062105de0bc81770c5d0d361a695a309e920f61ca925e90771444a324839874a37c241ac38b071a37f2419c3ed06cd20c64168ff9201a0e446fa482f9c7a0e2472242a7971a00941538154905b545c1d183891be120a61f686bc904f569c1bb8b39285920966c595a71a11208e06b89729043268c2418afc8a3347ec28c95451339146628c8ca68e2711f44d346378e2618dc14b8f7a903f2604a898a86903b021c207481b940e0b544f3454b8a96128c24e8a268c4f189c3158bc690331a0c0e9846c902319dc40848178bb6180a40ac68303a6551c602481389462802408c5610f392036316939c901319dc2b0480581e61b8a401c3c108152006860923e8be33c0c2f88f048fff026c1be428d9fa63eac1468f128ffb3a048c8839f23c5013e0d4804e8ff7155c31384f48ff3330c2f284f48c97192c57e47f58b9a0b549b645739e7615cca6390248fcf3fb41d08ff28fcb1f947f4838f1fe51f961cd83831ff91f8e7788dca8ecf2a543b38afc8fc301b44d141eb83d623b23dcd41f256d1e9676b85ef1db5146628c82db15211e7e716912b0726443a3cec5e70bc613d23cdc357093115762ae825c827304e42634795a0423fbc1c28ffa8efb37e4810839f1fdd1dee1d3838f1b851dae17b89948ecf0b6c4d1472f8e5e1d9c8bd85f322dd1d9e2f885f522e51d763ae914f071e45223aec3830736455a3adc39f1c151c2eafe870b22911cce78194e51dd11cbe87c90f50bde43c2396c53317d11c76106802105ee0b0c1ac84f48ca31a7c32841a38396070c0d14717a90a1c5c6f783a51fe51c5e1cb83991bf91c4e31b8f188e17455c1cf8e3c8dcb43e41508f448db714441ef94648b8b17148b446bf8bb60b22343c7190fad053e7f1839f1bd9051e0a7814703b51a061f092368cf70a647f3467382da076a335c0e50049199e02994b68cb71a7c32ccbe90c9d178620885e08cab2e3492e464b85aa2a5211dc23b0ac118e614a8299204918de14a82992029186e57282d7154d1866af782cb0a4e152226dd41928e9134e26d84d28c0b14142848f888bf700cc92d85d28bc3572c4a445d7970e11a22e9c033235104962ee81248ba31534926408f811e022c17c45cfa01a473414590d68b8b0a847af45bd854245ca2d5c2f704e908062d282008b5311e45a643d38aba0f4a2d1c54f1a21167695a82c88827104c59e841712b9104e210841289bb) (ReplayFast.packedGroup 6 0x28241424c4586b2049c61482490b89213e113884e941303b42264359824e30a412485110d7a15fc50483590832089c471c84d07420e8c724485da2ba1f248404359824e144435e857f07b6011c614824304920d6442e82eb0e9921760938249185222f21acca09117a1d340a5871b0d4a0b9408b93df11c60bbca4c83f306b2217483f87c922b10d668d987c921250afe7b18fe1054245da0b9c557067e48b40b98341057e0d62491c923125930d680691cd053a458a2decf610b7a3f7a617c40b0812163c1be40ed8b6e03b45ea4c2987be10c2610cdb71b6a0a846e94bed8cce01d25f3c1f701d12f564d58c3b08152e6663d8c87074a37625c7c1a908992d863f4844c96971a845ea48bf917e582a59ecb8f024a0dcc4014b2380d61032567d5711d052aee176923f13811d763ae959b2299286e0cd819705a528260a681c7007e55b24fdc787095527ce4d5840c93430cfc138499b969611f423f89b4900700944d588029103112c440844681af035c24188ce932f109c1bc498f819650c240fc19916451fce40f898f0fe626124c7c81f2a265452063c05d018d22fe0c4818b1d312206a88845090a32cf4012481793422d82143cfb91fc60a1c81647f388e612044be476983ea4f9211ec1f5034a4a9c11e4717814602a401240fb814602a40f980fb1ae90e5e98c923f28f505de23c8b14824f08940bb8227072a0924125812728724b3c0fa91f923fa0bcc33787f305da086c45f4395872e0e5438b839b074e394238bc39523120e7473a47138d46205a2d9c48308ee23ca093c2490486049c1128177044e461c06c9497159e16cc22581a9296a0afc68483690e26240c2138411059e0b9438b88510ed20ca42e094f109062e623b4ca331412203c50d4717864e0cb4a788b0516062b9c530806d090615043b447138d46180a385c33f01b10a8ea76888082ef0924121822502ee089c8c382eb05ce049c151845111b24f7c5bc847f0623265c18d8329133503664f989fb01b10ab68b38e410726454a151c8af089606a4188417784920a8c113870b05da16bc0bb8127044a555c38b887d1206108414e82ac8e17049c1728177044a0924aab8397131e0ca438942a3824e089c0bb82250492092c16785b3034e040c17683970e2627049de8c99169611fc15145b3824e089c11282490b2323448c343ff86e234220bbc1270d4a10c41eb85770afa089412480bd049610bc0bb82ed0f3a086c11383ff0b1e14cc1b889c1089613745bc43ff817a15dc2be879d06aa0ffc4e084510b2247f416685b7089516468fa81c706f90ffe1a08d8b1a6a0ffc17b4177885e049c352843107ae15dc1128249017a1644113858f09d611445f68145029601ac0ed840f06ea0f2c0bb8c888b23092421880bd024e0894113859106a916be081818c8b231a9422585b30b5e1c2c5f685908f4716243d149ab818635922c8c3590b220972093c227049202f42ba857b109e049a396c9fd06422aea093cc2f2746049a248c57f19310ab68ea918d073e39e2093cc2f044e086c1248c211852112c22880e7024e194c5f3872d0cfa188c310861d068e111c1b88490824f0b3c112857f185e089c1cb8451089609246148c21043615d42bd80bd04861a2433a812705da06a495d82ad0923252445e42ad820a040c073806b055a124420541279ad61c4ca7c81270c6a0d2c1b489490e7e1e4c3b68b4b098e26aa093c9c129f20dc40934c2f8afe092421884cf0d424dc42258c2105da194c0e0862304364ee2614c6712be5308633795ea97db1f34602839d07362eaa45ec8bd216d0e561d18395074239525f4c0cb16e92f9e05e857b17ab2fa43294bd1a7be26542da8b3e8e5b02f42bd872c97872f44166472d8ca619e43964b45830a3c1a385c70b26c20a745a24acf86220c3c33681bf0df5236646c832906362b3a5c1cb832a952efe08e846b0da319bc3684bb987ae57d2368c6770cfe1b4208bc99504ea045c0a94ba5834e4a9c6204b999d06464c5c8c39f23c92e2e70082871bd12e0e977859891b73c7c14f902c8fcf236c3f34b7d806a3aaa45ec8bd2a0d22164429029050643925bccb7916f72dec1438c7296f74384141902496f345cc85c828b1fbd2dbe33b867f0d061b4246acfe11e2a061c75145c58b8a235480a829f1e310b8652f82e112ed2d3e18f953e968b4dacab09185072646625a1d51f16092ace2f985f51e15083e04d81db041e030c012464b8c960b4416f8ab2967b2e340324b3b8f3a4caa25ec06b0979106643e842112050226044841896730ddc1bc84e91a451cce3998b391b9e0e6c6e04b39873a0e9c7754b359c720e748854b3380da07bc38684c692cf0f6499a463f8c7e451c320913e903b020440e494f853a442a481c94f2a5a240a16dc96713ce25ac16d8a068ecf23a4210876682f307440bc4b2596662c944d14b3385c20b7457e4b2585be2722591c0ff032a026c0124b2183c223da4d0c4a116a9263ea6089cb08fa274242fc85f08fe11c44d0487590ea11fc23882d1131d2c364e189cb08e627424d5c9ab268e25e2151c9b105461f42306cb0d0c1a44da58fcba529891d6e84d875b211121e605480a310f12c365869107074e389a586c39b073a38d2584c2ff01612c1e71c82a11bb5217642e887c95c33ebc1408ff695a72b4c14b82811bd1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c694e864e9adb00cca388d908abf31a49c4855e9acf3b6478482971d6117d690b85f50be640b26b2c1a9287e4fb2666c2f31999358e23f84f69abf108c6a641b988561332095c4272b4903de34780f702563cfa0d8c791036e4bda095c1b7036206e40954c4f817216246274d51941634226a6c1e700da120c34b82e327e64c126a3c0bb0fde1ddc3634d45a8063552432d40910c9350e43292ef260509363e68cf7049934e68818cf71f952ad6a2f8ab4958f055c0fb8ac69a6f10ec6a286fb0cee52c269ac0710e11331e663904b234d348e1b8846c9a2b0e7468a4d1d86e2318268ac3831cc5344e023922e9a0f341c1c783a71ccd15ae28f856b1bf934460bc8ce89a0f46bc1c88e8a9a0b4d1caba89bc99f3067458f4cf58cde467a675c5110d7933a640882cc99c30e441d3919c99bb19949d64cdb8a1e0d9a66aca13083e28425c2cb8506cd0f961f2864e999f0e8c6fe452d8a5a495a666c8210599332e8ba916d074e391a663c51b0a46416a1e9c3d307dd084e28e821287a7214c1e9864e996314146584cc587960df2661c39d073637f265fc505194d194631186508bfb049c2bb857f2add08162a085fc813f027c875902f05123e22031c20500c60092427c0bd109d2e2e5c58283053a388a4acc39528be2562256cc87095a0e7c63c4ab785a20b7c55b47cb86421f2a659ccb31c0d32ee6f783a71fe52ffe95a8bfe99670e9c8454caf971a32240aa4cada27a3d4c0c38eda8adb50fc2b64c918bea538a646cc9119192ad698c822c955f27b4168956893db2ad44f684a1155d09e627d8278994f329481585012059329627f84fb09f240ba64dce211bfe0a2c7464c919922327c1c88c9a991b2b3c6528c8d2041329628f828b1c360e4c8654c9f9c3e3a2a64dcffd235e0a2c8664c91871e0e9c28f8e130516399a646c28b21b9321e81391e90516438a5a6d0db23c20a2c80f451f8a3e0e9c1c78df084f317bc2e340e983b603a413c4b4183920cd418b820704722e32425c84b074e0e448ab4a1f902e506c23b8b4d143e2d02511cb4908ee2d7229fc47d0a7e127c5114c85aa0a281a319c5930c6507ae31a81ea990718d464181e712652c860ef8b20990718d40f589a2943b289424e8a1c9027204ca6149a1803a10fc3fc404f9a12013a0f5c1ef03d508ce11983d08b5726842d54c71832e04224b5cc7112d526364c6899e98ff442c14590a698f337ec743828b1c3931ce7418e1b051637e243fcf051d8a0a2c757485d90fe3222372c85d0dca0a4c147902885ef216c623805f067e0bda635cf651e2a3ca46ee8e9709fe263a633c28f129d27be33d8c4100bd186e4f7861a842307341084c6193ee533242dd4050cf509e6046827882631a8c09843cf87ae0f3a002c02d005200bc75280671d1e3aac75b84491d5a16940018027241e0d9c1ea8ea91d62121c21b86b3000200149178eb5001213543af83b88cd7082433546618cc2216a422c1d1108931562118d12827311fc09c471d84121c72108c1bf0421313e2118d1491270cec449445783c6115a3dcc2cf0f7128a614b90ec902f205c5168a35093a28a2624c67b0e9a017a623c67b132a017a622c17915491fee3fd8b3e93df0b8c4f74c2996de062c0c48e9496b705b40d249c58022271245fc10701fe009240bc8170946127c5ad430d917e0c325b7cf4521e6061c76542b180ce0ac2423c411276d1b967f0829722ed19ee372884716de19ec78a4b6f85260a4479146e58dca2a863ef8fd3053e3c4a4fbc66f16dd1d5e4fb875705260a5c7ed49f78eae289c7e3492b83de4a5a42ed1f721e5213e3fd8314908f0a5414782971ed120be337952a8e572a8488d45bda28244d42f7913c87ff087c9ea43598b7a558ca648f1a82e7049c1ac817307fe0f7c9db43ff82e6092412581270a220afe35e81a682e70d64093817307be572c15f8173024e0f7c1ac824304920ffa2c0c9f70846155ea9d872b12560c7448643ff899a132c0df866d062a11343f48284857f049c0b983df06b2011cad284cd0996070433782ed0e9a55e20b9c1270a220d641218249057e1a8c1ff81ab2a4216042cf817301b21a8c1b3800f28ca089cacc837d108e10ac20781c30df50ffe0938511001a15d442742bf824e14441b3801328ca1af41ac824907fe110c15f81f702a6046c08b8284857f049c288824906b21af41b3801307fe110c2cf85812a4206ac007946504860bb410d82bf0822155c6c58d0904ee0dec9e093768aaf23441be882e857f086c17681270a2209241ac86bd06ce004c1ff85810aae110c2cf81ab001e090c6148d8b263a342413b837b05de0fcc46885bd10ba0afc595954f1429217624189b7135e25b4250885c9853110c2cf85812a420df42e28285085609dc20781cb26ed0ffe350865326e2133c1ff867703822d2eabc82ec87ff0034350865316964e8c31092c5089a10ac1ff94b4846f101c2048671046d24060df84cc917b53744fe45af928a2414250893e86b3090c124824b024e30a41ac8a09035622f464c89490b5e06348fc82250892102c1138679257a2cfc55d884d11b2107c210890112c122f612583590492069c09383590492090c61484490206311445e82e717a1311655d8c34941314442bf86bd1a010d660938c29049200342888359188a32644a483db06c6) (ReplayFast.packedGroup 6 0x48441268c03044e0a54664461b8c3626344dd41df83be51844b5486d82fe21b23e6cb6f16b61f345d58c571906303c38d8225196e09f46684c838f9a2dbc62b82a11b5530a62a78cb08aaf06942ab47cd8f9a0e6c6024b5b96b61f32285c50b007647bc5f4c6f70e96349a5b7cced04521f345ba8b5b873a30125a2cbe918852c8605783f095a30a841458e95132a3b024d0c69b29b124ae4d58408915b27dc3fc488980f21ac238fc54d00f649cc9c4871e831322240c481871dc922265a291749073078c3d642f185e2168a12bc58904ad1436286857f0d7a20d6113867a842311bc1084833809e1372108c21127d51dae38d876a903f02f470f45d18a0a1742108c24d0421206600989a088df093423742af849a0aba317c6a110a5181602093788bcb179469143c981860f220f5cc83097e07aa2cfc1e51641163e0f8892a8a33010c40f434d90320d3215fc0bd16b5082691b82be81db082407641ad8a5206b2276c1c3015626aa1c6c2eb0c11077e0ef81e103c623b21bdc88906f620d441c437b8c5e3fe21bac375222a0e3471a437587160e94714418598522dbc76c81851ea10d3e23584690a5e0dea16dc0d323da0d3a110cf75197a40320cfc58f0816030c0e881c3080e0dd4276819f0082009403a8225255d067e0cf82db024e1464110859e8a33163c203852f0a522b4216dc58f0816030c0e881c3080e0dd411282db0a322eba16dc58f080e0dd420581c3044a074406182db0a3305542768c8885b7163c203837505b64fac26f946508a10fae1f5869b0d222ca21f5cadb0d1a2b7a16dc4df10660faa0cfc6050b1e102c06181d10386072c203837106ea14c4112851909da067c0208c5b00e9067e298824b049213a426f84ed154a316c9f589c1033e34e43b388ad05b5146627484df09da2a9428c8baf09da316a28cc51910670104419451987d614626f2c8d31c19146664c85191f8e33dc87f451998b6146260bc66d046918162c7944487733c8c1dc8cf71ed90ee6791855b182e0f547b98f8307be3e241dc92111d3a18142e84c17877208a46f28f7b07463dfa584d5b31291156e2ad843119323dea2adc3b90a1e0d9c00782291bca156c7c48c1716123dba60bc52906fa2fbc2ee81732875156e1dc850f06ce00440078f2319f63a7460b8e631ede14a41be940f0a920fcc2ee86a328ea34dc377855b244a399a731c3b904523794584c3911efd0ee660b8f871cc637941dc8e9d1d620f84218842b02da3ab23bac487032105b600683e1008201645c29379080204740fb877502da2c22758ceb11f0d0ee67c383b91d633dec1d08f7e8773398c6f28f231f0e13fc36d8f8928ea1bbc91283b91d5b3dbc1c78f7e8ba301eca3a85d10a9a35b42508cb09d53089422f48d391a61d8a731ce631f0d3a66ae687629cff0f5467f4e679c1a3dca731c3a71efd0ee66978f730a9a01ec6b68cb1077212847c14e5984fa0a12729c1cb038606822a5c54b2acd255625189549c9f22ac2074ac58a4a2b142a44e3d82460b12711d0bf0c7a42ea404c80908d533b667b87cc89a319d40e284d0849b33b404a824c99db19d40e286fb16e6388c60281d30cfa1a1433a81cd0d061124235864f092e2704081870b0af2287c6764e239c4619d434182270c05388ea2e81d30cfa0cfc3428675038a0d04341844908d61bec711810316e64f7c2bc805e9c472704602487590ea217a638d4ad1b4918fe31f90f921e618f487b4b3b842e2cea358c0350d6103ee00680fa861f07cc08182eb02aa07cc006832f25924acc0548b8c82df05bc5e8830e81c7038c6384e0f9c720a2c7074e2180665252443c0e5110e4f7a70fc53d255127d640995688e5b1cb4193831b13e9386e5e3929c9c33112c35e844c8da31b442334e13838607440aa4cbd8536458a408c17910220b2a142ccbd21d20a1486c83a121c1381e124805e997b438414290d904520e8c711444f9e863ef414a822721690a167de82850dee1d2c65e844f218d32f670390cf1a5e435414286ef197a3b241f0824120de38469128e0b88560fcca444e07997a3b249088e1121d132f665e90eb050a1bbc9128e0b1c0e388c67f921b21d2435469790cf1c230e3c8704e0b997a43ac7de8505050a1bcc93086ef244a0f5486a90e500f648c46b684a12b61381e14286ef244a32f4875921b21aa34bc70390ce997b0a143778cbd0db6388c1ef824320de489421583f31c0e433c697948921a9381e1c890e0997b32f41258ec8997b431c14286f70e9606bc7de42859f7a32f4764947521d633948638d1304920a1265eccbd21d23ef49088ce5218d32f67de84ff197a339429d924f1b22505c8638e23004e3b247a183e108de084403a486190c24c62108c1c700a6003c108819905a50fd6a3a83f50de21354a4e4b9197223a2c72c839b1d052e46703839d1721381e8cc83a7232537c630a8325264d37a664c8431225537066ce913085c30b8416f82dd130921e643c91fd05953676199857f1412049ca4f8c991b39282650491309b6b11ac4e04da9866636a432b492392462b6231ac635069536a66d480a9020e34026d4c333293e15fc64c8cdb024e3676218875694132dcc5044d978d2e17e22b4c5050ad136264968a5315ba2b6c627899c9b07322c1764d718c9e35c46b9c61f0c3a2f1a3a3c74724d5)) (q (ReplayFast.packedGroup 6 0x48446d692250726350469795c51ab1088e028822304d335041c88d948447198c25a8d2f04d23562028cbb700a2088c5f286630a36346c1ea8da10ba2356228dc22317ca2fa4111947517c901465db95b7176e01441d9cd1b06df0e6c6ca405184462f9401985050cc633fc6d683b31ab234bc6a08051043a31da028c51b096a12cc02891ef0e9e0dba1d9c22317ca12d4134ce991c19088e1118d1b0cc60f84108855b0536570a111c66304d2356404383d91166088c6a04269896a12c42a683b304d21d8a111c4b509660e146d6822318ee0144291836f04d21d42500c0331a7520861798820932f4cb4206494783e600349598d74903b08a43ae4673801a01cc038867281f703ec112881c918b003420080590ce5223e081888e81f7040c4a3888f023203ea456d1f5115a0e6c68a48ad915a0e441c78e54915b2b2c8c1483981360de240ed57d001a07cc967810308aa0ec4338815702aa00f408c8caf08a206e45c2881c827f01b40f3878f0f221b5c903813f036e2632222c697088a20e235bc505262647ba311c2251d1d09ce26782728a670e9c7be428d9d5e0e9c759401b851a006c1dc82c785120a1200dc28b003509ce2bf800d04e60d8c95a86a10c9e188c1b086591812187c10b82c7044e1a84006836106c64ad4604864f0c46196410b8657293e14cc11f82470d6e0f945b0471382c20c0235bcd11285a362c5e1812307820de2163c8a1058e00741a342738d4215fc9ca864f256a08fc12382730e2608a4113943b0d42193c30e898914322b441b0800d0cb214a431893a30d6e0f5483a8cb114011c4e9ca86a10afe193c139861d0c3e091c11f8361001a527c31883630e260bb44c48a1915a2231422489c5038e4fac9d188ad132e3232462cc7b118a32945b74ad19dbe2b447504b6f8226157c6148550828f08740a34b5ba23e3f3c2e89142828f35ac03a40218042051a0b6c02102d9023e010808e9437008450d4089804202225a2c02119991b4601086d09673008466240e9804203a242ec02110b914660108518958700845df420f8042083a410c02110412a9e0108aa681d7008407542a780420a9a3ffc0210ffd1676010859c8d7f008435f409b8042026a1e5c02107950dae010836a868f00841a3430580420c1217fc02105fd016e010805a85f3008417c42e980420ba2169c02105a50b2601082c884bb008412e41db8042076a4f8c4252a7d279e1d391a08f3f0dd43cf41e58946079469f927b1a1926ee67b8f46931b079c9af40c3818622fa4c5d4f30a82107c66e496f83c2078c496496b85a2262a49dc2dd17b5232e0108089054d19ce01081f30ce520560fb8c5a8f9b108c20a893a8f4717749fb413d80da04f238dc2e71aa11a161fd8b388d0751ec91f92c68ceb0d8422545578cea3d643418f650aae48447af82290e3637722abc6831eca3a5c2ab86851ebe1c6e1d18f608d0b19d47ac85791ece3c543428f5b1a5e1e8a342c3911ec11a0e3418f5f1ec63c543428ddd005a15e47b385050cea3d6492786f324c20ee431e92311eba34bc1c98f5a8d0b1a1438d8f150cea3d642bc8f6707c20f5474b87a39eba17447b1471b8e363d6c1c78f608e3719d47ac868528ca137c302946f0e173aa421846859ebe1a0e1d08f608ceb33dc78a4579906a3d942bc8ddd04863ca412586750d0631ac7af46839eca3c546ee853b0dde48941ef842b07e60e4c7ad8d2f29123d7233ec397045919d61cf8f588af320d47b28f1509fe092c74b82431e5200cc8f786ef0dee489436185790db622947af8f5d1c42105ca4445799e2a092c74b8033106a3d9427f91ef0dee1d2c6c68f588aaf08a46ee44d18a1a06aa1f2c0470e990d061a0832d064e2a6a1a0c9e7065227c219fc4a10c261ce43e192a4849b0cc49b341d7867a1e8a0e9c02117ce2ec20e6c5f525f63f2a0e2c07100e614f2010c021039a074c33e833f0d0a19d40e283410d060554081885b049215e2010c24d03ae07343e68021041a19d40e286fb102a1814116424da8ba07360e6824d044a2ed2126c1d707ca36aa0e6c4d1049a07340eb8557044a2eac016870b1b4a31c48f786f324c209340eb92211b311c2e0eb87cd04862dcc3858c9328622f72385c1d70f9a2dcc9178bdd019635a22abc22509a20f942ab82a116e1155e38d8b7e8a2f30c463a44d1844a075c62b8b7507cb0e9c602424d83ae13fca4041cd87ca1f340238041008a075c0e981c5039a30140a988cb03420934a0e8c3712dd09363e68045180a075c465868303a60714020804702a62704235843b06c607340d0824d193210c4a45424d83ae2f5c5f18bdd0bde145a0ebc227049a075c268829505423362268cbf508270a5c1dc424d84521f340e98675038a1a0c2248c051586181c37d8db483af09343e681cd03ae104c6218c5d07be344c1248431264a30ac286870a882710440eb8229049a1f3419f81c5039a2eec62e8b45049230ac286855683af075c1f2c1c50cea1bea0ebc22903ae09343e68bbb188610c421783d507e6314461e8e0d0a9a48943d387d918c5075e0eb868508222524205824d067e2e7c5dd8b75183a4a2c36287af18a22e04631424d8f9a19f434281d70cea2dcc9088cfb1aba1344205824d18ba31446218c6307ca18f4209424d8f9a075c34292111aba102c26889490f9a) (ReplayFast.packedGroup 6 0x104e49384210c950a5614a84128967372c7348df91d02174473e44b183ee12ea257cfcb226a44e476b85d1223512a6904959088eb2c4449e84251625076608189c083474ab4a0a81a30ce5075eaa488cd08ea0762028c05103ad11a6028863288cf0144373443980a248aa214c05128a90f8e028939a877701449df43b380a21ba20dec05103790e1e02886b4870b1a7c6b841a1929607cc0a981a1039619ca1c1c05527d50de68a08fcd051642ba1b7d129227e165489e434f869e0de217fc2e70b550496294812516610ba6006822b007a2e3410580fb118a10a2115c059175d05b60068c88824f34dc337866d165d03569e1860a80f305c49924051824e05b403c8be101aa0e140288bd317b248645e78d2f179a0e3c1c88bdf1cfe2db20b6c22b00a205b4ade8c0682db0bfc1d3805105fe0e3c2f7822b02da0dbc5fe416d81aa0ba41c2807900a234bc0b68ba7172a48645d9416d81aa0e1434084df242212c4257860524e251bc1c6816d08762d521b7c051054230e217fc22b070a0354908805118220a8462c42e9889a08ae1c280d507c2484402280510456316414b829d19a633c40ce8cf9016302c40a2814b05fd08ae06a838524220f84108822b05d20dbc1d383931a550dbe06a838500f2014469783a71a96361490c8d8e85d301442d28079175a2e845d985ef09ce1dc43df8ab1174d08ae06a8449070a03541f08211242201e40288b9b1b0235f41c98d251a5e49a206ac22b01aa00bc1ce807900a20e0c6c2422b80a201e41d98d1681ab00341c2812700f201441158bc91a2e342c5c4863d243233f41ec8b6501aa491c5fc40d5896212bc0bf8195033212a41698781244a1dc41b784e701aa340a115c3e3001a0e1403c822b1b3e2e9c1dd8c0b18a600ec1c38d4f010e259c0ca819901fe0ba21ddc0510542314a115c22b189a01e4028803b07070eec6c7422b80f201441c18bb318be0e6c6d3822b052e335a1c1c051070a10e41dd839b0f0200ec91295c5070631645bb8c3f0e4e30e21f1c12707c600ec5de43bb8a0e0eea1f1c0510a0e049c03c8be117b20eee3a3843886df021c042836e870f32e4ae24127824e0e1602880790d4e1e8437683850cd210e43c287ab053a2e0414588710dfa1224392438589ca1e82093c051024e14041c2803525ba49ac3a48785087235e41c28051024e00d4280926b0e921e1421c87452446314c14e828b19de32d43f4848905de3064647438580a20e141dd838707aa0f8c077846687c70e141dd838707aa0f8c2248c00879f136413c438787c60eec093805108920e1c5f58c0b08721e143d5829d17020a2c2ab8bf109122fca1c3c051070a0eec1f1844908ce0e1c6c28d2f1a620e3c6cd8e7f07222e9a1c3c12700f20144259863d08721e143d582a11702307c92183cf0c5e0e1a233cc3f054230021f1c385024e01441f18d4909ce1dcc3c184391a9d0f8e1dd84b3095e0f5469783e3096a2c44234846703924f5a28dc50f0a56152225acd2f096a50443378d36896b01e4317812700a20f542598b170c7a146a1f1c3d5161e0f5469784b507c5146e6bc95cf18a512d6234882f08cd0f8e25884af16310f3e21d8b168777049c02883b398660ecc68184e51a150ece68584390f0a1eac14e8b810516337c640848919450e160288127096a38343af878508720e146854387896212cc25795d316210e1625a8e0d0ebe1e1421c86b309ce35e462982a10892302a093c0791b1e01e40938d17070e34f41d98bb3071e369c73f8384876701e41c383911a790e1e03c81271a2e34bc1c2cd5700f601e40938d1700a212d425883b50ebe1acc3c284e7182a3602093c07900a2141c6c7839b024e369c6ab83831a7a1c9c1ce8bb286df32041dd8cfc824f57545b44079849601441c282490486092c0288079024e14441b386bd004e0dbc637829d17890dbe1b78c1f185a314c61f83bb2472304a1b7c051076601441b7829d19c50dbe25a84b100f60ed43b186c518260a842bc412784860924093838706de0f8c0c5829d18dd0e1e5ec838718a501e61248243049601441e7807908560fec28d8d0b1a620e0c6c2451b824e0924121836f07c6062c5e48bcd07062f4a1f1cc2d052e33021b7c36f19be2f1463e850711110dbe25884af0c8212a43c28749053a2ef4ae88c3280f31ab437e86ed10e21e843fb80790a120dba1e7c051079e14441b38011181a10c4ae481aa870b09241c283cf8dda0a7443843858492090c1eb83df0bfa0e141c38bc5051e2f021c3c3872b7d0ece14e8cee870f57443a29225053a2da46714385977a30cc60f8c2d18a6141c03c836f83161ac2134c6a304bd088e237845e80a301446d895bb06de35641118bb704d2346c1c283871a810e161118bb700a236c433183cf07f6005ca07839f1b5909a61b78d5904462edc3318d2f04d10dbe1b78d1b00a236c43318d130772088c5db802916d21d8c12186c5192e31a40c38da086df01446d88b690ec61be41218c652496325a111c0511b62198c36d8d1b18ca0dbc6ac822307c62f945b492252bc1088e33180511b62088c1c28dad0db60eca1c2c52908622fbc11593c328750dbe11180511b62198c36d8d1b0e4e0dbc6d64223ab6e35040288db10cc61b6c1c28d1a80a331940288aed1a350146028802d0a0a088c5f2947d0cc6))) (q (q (ReplayFast.packedGroup 6 0x70ca4343f58a0a0fd23a3c07109a11cbe02080bd0a221b6c5b988a50e5e199c121822500ea1c7c64e840b185e10f461d472f845222945b986db04861cbc8b391591fb641fc27f85531dc245946c88d6d0dde0c34912844916d64582397c229044a1cbc32047458112093a393c3bf11c11c9617586048c5f26ac317471f80d6384a376c17524811aa65dc840c8ba7069c6f0826489a3023c64444af8b1e5824501439985d2548c41e83a1220d0e2e167803127310d1e33786770cfe2cfc1a3429185260a441dc42e985d2091c48342e9800e1344174823f21e2090c7e58207073238c41c58059095e01d414d885d022512be1cc8e31008234e21c5d13722220e2c89384af11690ba62e9800705d212bc69c45d39dae41dc26891370ba609248788fcb0066493c37b86c30e3d174e7e584d1226e449c83b8ed70d5244e2174c3991c621b6c69c4007800e0e64718946522061bb42158229000e0e6471894652206174c1f986ed226e22d41fd911b05d244e4125824304923b5c83b90f129121f243b182ef0d8a21b439642e9800e0e64718946522061bb47e5854d11a60edc706807705d23b5a376d251224d174e01d8fca89a30e6491e4463aae625221ccc39908c644dc7e5802d1a7235745b9911b227244d42a686b70c7a44ea244c1ad09110e66376824908c644dc39291270ba60e6426891028e4b3b5c0148463226e1bb47e586fd2206339437b86c3049243c412190771dae1c7e91d91348ddb3f2c76b8463226e44e42828d390dda449c4c79077047e241a37ec3df00251bb625780128ba73b5c7e591270196446c2e986c30dee34a4284913a88c714d403394ff08c644e4158903d000e0e4c1cf86ed2222440c88d95a70d020fcc76b8e0d0052234c7e54463a4ea118c89380cb04863f2caa6907688c73f2c2318d130226092414d90f0856314d415846ed87260e7c8888d2f220512be1ea83e1095d1ba61ea8012878f383c6f5425f832e066c0ed41a586324e4438b81a4820326744db8101135d00de11f8560802700dc2a2842b006e10c4351850f06ce089c35e825f002a09142778013285211340df83c7088d1a5e4e184711395154634b869116c513a64e6806d12bd00de113850f24221af41b38011086210ac2748015102a099415b8113006e1542274c54909d201e499283d103962b1201bc2a1052a00da1a7c401069d1b9e78e829920511ad612e830b068d1ac614d829d07711ab6a3284df28dd00c614b8e58805700c40158dbe8a1b04440d6c407081606b409089aa8913143ca7b93210a910b6e0f782da88ab02e406992e32705113e1958836804b009421f86ad1d4110fe08982a1006d0096089803705421b6c7e8844f07aa00dc0898fcd1f8a18f438f8fbf07aa02542a88fcd04523f3c226800d008218240e68fcb0a1a0ec43318a3525e60e3c1398fc3145a016429f843f08aa00940e180930912006a286cfcb04523f3c302838f1f85113e01b8095045251947e685510c7a09940038609039a2cac1d8949f133506162828d6c806f19ec0c28e39022645047e980370db6451c123823f1dbe41f40c39462830b06147e94289834e09920c2d13b0cf6044c0c29145089a1434144844e8a1b1fa424481a905de41f41c891191a5e282c89183f30f91061608984ff05120a1422687e909120bbc83e8249048e451c5008ede82271ad43588f4d030a1ab474a81130d623d340c28f551e261ab474a8f510ba23d2c6978f490452376c1c88f4e830b1ab474a8f130d623d3412183df1e4e06147a9850d1e961b9c6c8850907711436288946704921432373ce110ddd06163588f4d1e4e06146ed83df1e2614ec37792250dce382c7a546e7830a376c3588f4d1a5e0e4c7a446b188221ac437382291bb51b9e1d18f4e8d633d4c7a683a11e9d061635881851e8d1b2e00684df09d22cea35ac9bb1e251ac667b8f12830b3c4c1148f5309fe2dcc74a88a51e9635b4124818482273d5408983d51e963d442e88f1282273d4c7898113249e1bbc912921b1e963d3c697838f1e911ab6123867a8d4f092433d4035883e523a017c035005e00ec6db46698cd20a5458346699bd632a46ea4627830a09922fcc10f03ce01b435342658bf227f416f82648bf309942fc8a1113fa33549be45f993fa09942fc896d0cd2284a2eec73f0f26358a16bc627253909964fe82d71426241441f884304ca509c4f883190bba1cb2132c2d7142a11fc238896d04ca2832353c4171a8d0b5e5098a151422241416b95ad12da01b421189fd0d360b3c98280b913ad0b5e4eb95ad12da01b421189fd0d3602e4ad093050a6a0b5c46489e88cd3357c48245f985be284c34b89050e221cec39e87cf0f6e108c5ce85410cca17e426785c1142d099650995ad05d6284413287970e82241434d95830e5a0c6441f88430bbb1b2c4eb4265920a28442ee928d26b250f41324663837e578a320c5e1129918ce4858961126a23e49a589528c5f0f5420745fd8bfa0e741cd8e888bfb465c1d38e568af3330c65d45698cee177459c455b8ef63bcc1c88dce8a47148c6e383891b85148e1d183911ddd141e8068297239905de283848302ed141e4da84771359139e59189968343040c0d044e58022005c04780748163010c0588b1e89b318f42b444b59cf218f473b41bb837625544ab849f12b9) (ReplayFast.packedGroup 6 0x53e472f40a5833a06649c880bd032a02941698716814b040c0528227276e067405e80a30a320ab4120824b02de195c46c8153062102961128043033206540ce93b7044e4e4405e81030b5622fc0528c988b5702f404d894913e626ac95e8d8282a711fc72f40a9820607cc0a989470152227a255c4ab0595016e02d8d350431164e0f881ef126d15e65a182d105be2ae22b4c3fb07dd156ea0f87b905d10db61cd82e8864300c41b641d98642076211dc62b0475123e196848e8aa311e42fc429185222a82261c69b0aa111a61f082108047008c40c444185ca1b2a07bc42101ed0f9e0188c7e861b156c3f142cd8986288a161cd07159d0ac605e87fa84ff104447142318af21df2111c5ab05861ad2105c28105323c42080c3b9050a09fc00d40ad8376108c2a54099801a10444a483bd01320d842be83e681330ef40ba844117aa0d8c05683e8803f007c01880991d6d01363978730807b1a3ca274007800e23bc4ce89b1136600f44db804d007a26dc194899c809b4c0c026897881071a3429a820b08d1001e00382b712f2267401e89b728720994195810111de07b404189b310ca14d43044007820223bc4ce81ed010600f44db89b30e22088c39f94390d9a001c132832b12f21dfc1d3886482032674041803d136e26cc1678223287209941958231020236bc4bc4231933a00f44db943904ca0cac3518083136617243328231152504064ce803d136e0b3c111943904ca0cac47789b30e221cdc19b868d056211a42c9810108520b9c6b284a713310ac64ce803d136e0b3c111943904ca0cac47789b303da020c4328978844723bc4d9899d0e221cf43db873b0f9e020c01e89b7136a15045ce86650d15082e2e48602810726cc21188ee807b267401e8dc111de26cc2118265064e4c2439e87b70e6e49f439f86cd0d3625e42c486b9288e0ac43bf403d807a527c132899d064e020c17689b3059e268439b87290d4205cc95a864f049a183c4cc871304b2086c16681c126e102160b98656810700f4350882b02e64ad4ac98d730c0500f645c899d13620b3c968873f0f26212439e87b70d9a26cc477934312f1005630480132b961824a3c8013193218da008c03d002600440b98608802305cc01e86db010614441b3801500222b1c15b82490a221af401e86810412189a041c431007902062b48602807b00f428882490496282435e826527463264186403d8a2254840d5824904961af40d38265061a1d8ca228c9880432d94114824b004200f41058085044a13f488f9143220e41e467282650dde1bcc9119261048e2f2c87a403d8416020c040947719fe18a401e822505d244ac03ac389222900f667f9477007a2e1430286c7044637a2010c719007a082ca3b807504220204041802102260ba41cd8247053643b2314c03d0c511c6601e820b28ee01d410880810106008401282e9074218da363c20b0c0a020404180208c530844012802100e9188e12380568b3b02e45d195910a6a16743c545af817207b434d958310ca1cdc29a859da4fa57c411645238b121b1c366927d0f7657e412b450da7ba0b7416f89cc89574ae42f18c4088372adc20d4437886e0b7c51f4437946e0b5452f441b952e0b54580440386924c1c2a843b595b6108c496423d847e08f2164cad903aa2b5a146cbdb127625aa12ec97105ba281a04cc2811d3d00ee2bf841a805f177c2a382c8804f00c44984005800a00ec0198ee6800b2df47f64003804e188c1f9862f00060014017802d051900be317862307e6000c00280271b9e372c017877b07e60fec04c402f889200ba013c62f0c460fcc0018005005e00a40198e011bf611246fc8df7004e37cc697856a800b104401785350dd200142248099006638046f98dfb004e37da04ccdd31b8a02646e64207828a052c0ed40999b92009e2d2800080070974317802f07e6188c01385eb0892026401680331ba6372c6e48dc71b9a1694260850d19b6143c29185290002371420183db1ba218f455887c50f821e1c93084ab0c5205fc6dc82070b3a08fc20c8dbe8003000c0008487086e1c641da450d806600b46e583a11b9d026631785af1bea37e404c83a11bf90266317802f04ba16bc6fa882d0a52143c0138e01001a1434006862f1bea36dc01786231bf637e426084491bee16942f588291bfe100c31e8ab10b3a1f144ae8787013212aa286ccdb044e0f6c28645af80523aac1d18eae84bb572c31184270c5e00bc2248d130822097435183f30bd650e495e88af118e1dac32786fb037e125c2d7802d1ba200cc6e985ad1b9637246e68ab10f7e156c91283fb26fe37122d7c7811b6e37ec13280990b5d1e06014828c805f00bc68c8def00523a9212ec02f004e14d466d80051a3237ba03ec69f00fa0972317c2252b290e0e0a183828c473a3c11486230c110e2e006842f0c5e10c21bcc38b06f11dce4e082e88ec71f345858417128504fe23f8421027e513a0b4c47902d11cbe3c9942a89371a4424d95da85e7185412d8323060108162e0820483b305849f04057844a565402b867b0e5e1d8c9f5405780821cbc33d84490ec602f400b805500b2015c02985d7038e017c48381d9259e07d433782f311ad1d8e05e807119122174157824e880f101c49580e511551d462a58541102d1d3e8bc8ee522be45d42e88fe28e93)) (q (ReplayFast.packedGroup 6 0x91c75d94750dea1ec4558905281230d4c1c2824920260a042f7851d03fe0e3c1d38ff91bea0164224900b0b4a011c11280270cd6403c0048895200202447d0438585020d4c2f78249074e11241c28247044a371c7378e7728ea169437a87b1156239ca1c2c449052e091c89291291da644b42d2819486a747441408353074e39e21a9c249202a0e148da8449238a0d4c8eb82810a3a011c123823f1dfa425ca3a86ef071e2cdc8d184e52c1e01643354385a3ae17441238efc8503029c808838502e60a021c2c0a723a64754808823f048e425477d94750de649845c091ce8503475414b912a835b473400281ad0b9e11240b980a7008e03948e49051201a470c8e584fb03fe14741408385021248748e3817f1dee18f400480332366157c8498307173d0e160b991cb029a39c401691c70a82134a140c449238616941404195832a2ac2140c173047e141a0d6c2e9052e4032053c0470892089c1c2800d01fa08a414080a70c5604942f58d330222336c0d68271132a0f6c6ae82ef060e168428384b50d72425c77e91d71832488c377922920291ae635c9129052e403a35cc6b9225a0a5c80946b98a022ac444a87c71f421be46944507a39a471c8e588952125029e11382bb070a143c0538d3308821522053c385044e08a455f800d01fa011c428844905021c2413883070a0e336c053882307b612d2283c6b90722468c14b8ff88503141c2bd82810d7238b2140c70b0502385c1c890c88e1739e41c891a28af7003431581252ab6044466d81ad077e0ffc5e3450785d2473414090d6870b089c1c28506896b38b473b8e791ce639bc70485f311610e160238449063208a4124800d0af607ac38581110a8a0e1466d872f0b5212d401380e501c604240cd8aa707221ae4a6d88308e5f048459e470b8a6a18ac385804f004d1c2ea09870b03ad15ee071869709964edc9d18887182d141e11382bb8a0e0ba2002cfed231a0014843823f053a452a002c00523160aec124914a85773fb414e918c800b3fb4002914b05760a3c87f42bb8af61cba002c2bb1fda14141238ee7000a34ea2bdd18d0af63b9c123914b053a3fb22bdcfed005a0aec2828d3a857746341778fed0af63dac39890c30e924f7c15482bb2092089472892290dde48346a9822723111d267f6829721fd1cc61458fec8e5f0894728457b85423fb22bac89927ce4a322b4c4cb0e92133222dc569085d0ff605783b086f70e7417443799f8209244a790ec86af0d5c1bd82c3052e1e7a1abc157072e11241ca408f82921cbc9b8857b048e0cc418c857500e200fc00692b5028e4f7c04784110e8e0fb2047c03f00e2051c0a682290c12050c0818067004e10bc04783ef06ae156c0e68379003e00c42e8872a86af0d5c1bc408f829200fc0a6800d011e0ff41534357801a11241ea835708d61cc4166853f12b62bf43258c6d08b51cc6174841b124e192c4f88c848e5f15ec1988575029a01c401f84cf256a10c464c814727be009a2bdc6570aeb053410e8071028600fc00682490af615d41218aa5103e216a03ec69f00f91c961df840e8e33010ca624713853a39e214fc29f07720a746ea429f85360a7c700470b90ca1fca365c25f00c222fa363d3b713811ae61d18391221d1ad631093ce8d2f132c266866f2a1d0b6e2c480b9084a0b6a319c5cd04f7365c13d87ac882f1a5c20a84170c651a5e4978a5515c6313c4cf468783da078c48546078176161c936931a89b700cc26d45d999ee37aa263c1870abd01f608886072ab601f495a41b188e2509209cc1ef0842131c0d88138818b09fc2ec40c3818a030c72945a98d2e11fc2d44681a01a19169c78df48bab2a542ea8aea81330264056462b8a1e55fa314d13102e6003430d83330f11189e1c882e88c37187c30e8e1a8c1f040caf245f9883a1fba2f6d33f04c912d625a8e728bb339048b383a7109917265fb819d11c116e60208bec8b5751bc38487fe8aa708a40ab4527820604d20d1c103034514660d487e927aa222a281c327296512c639f85af0d9a4f121ffc5d90b710ece069920707650c462c386991e710b4e4748993083a186a152c2a50842108c4e342a591f2107c47b427d97624fac50d82a4845708948a3902f052a0b4c11491eb23ce0e3c8d882250ab60e848eb8605071a00341c1810304fa0be411581c522fa195c467427d80b211241a7422b85a608a48f591e70742475c10e838f236208941c194a70c0a0524831851d228e34bc8e08351001a01641158f0d205e0ab402081fd05f2232c85185ed0aa61bbc3cc85a104fa1914142422b85a608a48f591e707420e3c8eb91b107c211a4115870b0d590b4e114919b23ce0e6c8f542ad8a0a140a105c3151152213a0e3c25f038d06762948bee8333149c5f74195a8b651d20bec17d013505be343937e8203089c1ff40279262009c99b401b8036040414b820a82a71c2455f84b0817b1ae49dd8254814b11c41d440a381f6028c0578ad88147040c68080fb076202f407d80a307622bfca998af3014a0b3c08181f301f603e46bd8afd15d60474a20958f0e4a114205ec2e5152902961978abc8147040c0d34043808602bc21880a4808702940578225085650e4051819d017a066408180432722146445f82ed1356322a052c227276e067405e8103014a0b9c11280a30a32) (ReplayFast.packedGroup 6 0x174c7228e4d0bde112472185a5032a37b20d7cded00020a2402182a70dee1d2c0d78dbe800337b41258e4b060a092c72582411c0a153c6f68289008609fc1a48e3b057634bc7268e3f08560fcc1b3855708920d347238e4309ae14e400084d886cf0a846f6434d9c9a092c7258ded03fa112472380091c850d261258e4b15da37b2182c27f07c22bb471d427f84fe0a2614482271c4909fe13f8e408577212c72242a789fe14ec6c88dbe851337b414b8e4c846f451c14590b284474b549b4418f9b3a28245904189a95246a2058d163074a3912053c0b11fca029c02b8ded1fbe02c47f286fd025f0e9c02140b19fbe015c6f6812f1fba0e8c1c883a701623f6c7eb80431d4618ac69785eb024a3f647f083f31c1a1d7c3d882bb1fcd04be09784490aad04be2b18fdf00ae37b4077812f1fce3f8432b863d0162069c46a8973074e055c113804281633f7c02b8ded07460e9c7ed92110085029e0088fda8087088c87a817322f2010c053914f0a163f8a053c043012a088c87a8173014e02c41ea874e816302c40218095046d02c62ab8043012a0622021cee5044643d4053818f229e0f841448557008602c2144cfe3054245ea0c4c189051108de11b807a8447088c7f1423782e63f8c87a8223852e45ea0c7ccf71fc501ee77280ef1fc645e4053841100f6063c02b8d2f1c92455c1c8916e814f029c46f9166831f142c8a7407ba8ea1bcc93086f70d861bbc91285050066457c2e8807b0a9a46a4a358e0d24de15bcad881e102c6161c0c786df2429077603981f700e20a9a065c0cb1cbd06f64a480c4837705c43d193d1038202aa0d5c1e31e5d06060f680b909620d22076c00d138249dc5c3834c8197279c72e838f1ce90326072822280df13ac10b8994802301bc2488273002101be0378363002101be1248511048601bc20895a50192032c1148605043a015c2c089010415032e124851104860d9c0658641082201bcae595a50aee03245b981ab001a05cc0768521082e0b7c1ba8bf70a36311462340ed82e6569c0ce822c81971044037851106ce572cad28b73035600340b982370b721724121822d0a6251ec98c835502f210f2037cc990aee0d8c4a481ab001a10442888173019616e4333819f00de1524076946f185e101c7094121803204841be40cb8a2206ac0648c9906c6032c12481731891032e64c8577129200342088173097a102c20486711876347498c824517ee08b2064c84716e610440d58949001a14440b980c30816102433886790aaa54841b1806f01da1a9c4a4800d0822040c2dc8245072e0c1411640a5801a10441b18489129101f61ef801080df05cc7034051823207cc0df81dd2b5a0d7400680ef008e052c0a486090222556c29a8cdb089203f403e8f33092e01bc208842f07be1ba41c583f306d24c6469980cb0302029443e81bb00a21d4c3ac92790e82063c0b18af31aaa2d5a028c3f300a224cc49283ab05a200a489f9597223901461b58afb152a2bac57f8af30baa0eac19d81150d1a058c30980c9037a014452d436b86d62d7c5a98b4907520eac064845686d71a6c432889102c629f20ddca03145621944ef40a5908213143c787970eaa1d040dd80a5144227fc4f582d12a9506ee1b581bb227e4504aa9911c86d702946aa8ae9065a07520ddc0a515e20b44556418186ba06ec2a58463019227d40c08aaf06d60ea42388a1d05a2128c556418193ea1a6caa592f50e7e1cdc2c48793030206c450e8e7b031607545a3418193ea0cdc4f689df03020e1c08a8a7488c7152c1d587590e820dac7178e391c6e38ac388863d090e2be21b5c7590e822abc42088132b060b441a040cb8232052c304804719b6112403783df2b5a28bc374842f07e63ccc08880fd07164c64208955b037e125c006807d03e617ac6b380cb1daa3b7c76e8ed10b4a4dfc9138ab0819734cc79985350a962abc40982d1068254fc557881305a2032c2388eff1dea121c55440cb85262abc40984711a860b4451c406f8232052c30484491e6600340238cdb00fa03f408881f3038656b41ae80c508c60264591840b1006357498c836b009234cc2bd93df05de052c0a481290dca359c001823f0a12032c03786bb0746488c8ef8c19213114266fd8e33052e3a1a08cc2eb0abe56b408c8431085e0f54284800d0c12143c224806b1e6615ac72741198232011c0208156823356b43048cdb0b32044408c85528b33003400e8019195d157e175855f01ca011cad684490c120444799850f1c3204641c5856b8a5216aa08cc04706ba003406282291292056408c88028abf4ebc5c74509ab2a055a156c509055915261b08c608a3f02bc0d044638822118a283c7e720190f1e4fc839d078d13ee4bb80f313a912de98c88ac896b0cc4328447ba81216621edc4b701250e168dd91e11e0a17448124357961a2d4423d42bb8b4a2ac2140c5df287506b628f856b204104e60368138818b009c0488004814f015c06240918eae08941138091186a191438983a7053a4752048c057044e0312013c0050122086c15d8027043606b2013c2810436011c0138449014e0e5c027428184360a0410e851b06ad0d4e287854885030bac0d6c21f0c11029e363874c812300140d6809120b2029c7c882972075029e053809120aa41642f78f9102e6415c224904f0b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec39695a50d0a124c2248335044e461a164c5ab0a5214bc305413b859204ec0948d88859300142cc813195b604ec1da887302762b740988ad50e42294a146c16307c504ee00295ad125a04c456a800708f20ed409d8a9114a602e44c686c90dae0a346d9413b800a0b9c1404131800a24b4164839f02760ec4173800707d6294c56d83b5026202e4114852313190e7e16485e9125a2b746c48d6b076a083452980b90e1e2b6a16dc5bb0d5d0b2600282c92872001416484bf01463622164cadb076a0b2400284cf07623622164c2c905b6099456b8163117a00144968a5301722a4446884672b5a001a164c00515ba0b2454885cd07d62b7c52985890676184c2a0843880d300a403486c085b7049c00242c9824e2b5a0afc247111d00160028a52817b02e405e4005800a2b6c49680b915b2001c0af800708fe2b620afc06d0be102f60b0815f0179001616d843115b6294c2c4892315b20b2456d8a530b1224b405c81ef0be22e8ca79839f15ba0014175801485932b6456d8699124624b40f794f308e22b7456a83b10a4e04d4b02826501de234416442db92462b6c56c892d00ce10c452982db017208942a085f115ba0e6c00a800485130a249ba43df8cca4bd21d8c0ed0d3e4ad4ac986030c3a187c1b34085810a1a7c2bd8652872b1f84499414f829e029a1b5c03f27990d560b9824e84eb074413a434f8206100a19fc563197d068627081a0845708ac74641a581360692165c32b067d08f6120823c8563015c40e427580ba0d3a07bc06d01ed00be2a2802e834313bc2ab40cb839613b2022c22701f607cc081851f086232641129295165a032c04d81a112b2032c0228b8484e301441a9424b884e132a121c42509525542015d6090055082e53182308057163c01584ae83a7143421193e881db05cc0768e06833300c41e3832081db06640d481d304ea09c42d8820b043e03b4221824b049207241d8846b2632087445640ed81da082c0cc81d304ea13ac0b982cb03ee016a076c19903a605cc13a820b043e182407682710486085c384824b89c613ac125424384160664a3d804e841706640e9827509d6138c121827104920ac410581a907ad0b2e0cc81a9293e0f5a105c19903a609d42d884e309de13ac13881a902e61244165943b03ee2fbc2d5822d038a138c121824904150b2e0cc81d304ea09c427184eb02e603b4384824b8492090c427421793121dca0e9c0e503322e3a0cec639052a3c6a0ccc173049606740e9835504920dac10b8199002214443ab952109921c720ccc24b033206741aa81f5059609242c8836b849609241ca81d3042e0daa1aac35502e61a9a1aac24b0596074c160819d0332085c124835508860e5630e95c086ab0924675836b072a22b48c3842b0802208446842cb843a074e0ce824b02e606640e983df0cde0b2c9958123045a4fac41d845083a706741aa844302e6092c0cc81bf0382070c1658677045a074c13b824304920c521efc6fb04950d56125937102e6070416585e30bce0daa0cec24b02e606749db95a50d2e0f5c2db821706a90f5e22583e5089906760b983df07ae109c6a88a0e833305cc140817317de06645b3852b059607040ce9371189506765f781730a561a5c0ce804f0dfa0f5c507424b8bae05cc2bb857d080e092c10f861927aa4cac0e481c103a22a9c1f481110d522ee44a485ce87d3175c2be81730ac61dcc4e085d30a1a2c9417081eb1321092e2eb857d0aee0924076824b042e532c91f84b7076305cc00883df0ead092e0b9822d01db175c2bf857d0aee05cc1258229043a182435286a7070600fc9f5887b00b2262407682e8849705cc1248243043a092c3ab86db0896146402f424b82e6092c1d885d70afe0924208801112920fa41de80ad0dc917c621295e72b21175e21885d68bb71e9455985f08b7b16f464891e90be647722ebcc990b9d174e2088b088b9f05cc1248756814f029c7ea45c991821bb2182c1e3060a1c9220ac587082a2e722ccc4cf000d00ae0f68908801b003401541bb801a06ea061c00d01851526006854883bb00340ee4581801a1b2a2bdc00d0c3515ae0068850805f0034017455f801a1d1a2abc00d0e4d1556006871e85af003416b44d1801a13420d2c00d0349154e006871689cf0034273453d801a20520e2c00d038913b600684ec8a73003429e4521801a2f0a28dc00d1021142e00686d08a13003467444f9801a22aa27ac00d0cb11366006865a89af003445f44c5801a311225ec00d0f3512c600689f2892f00344d54491801a2b0a244c00d13ed083e006820e88c700344114457801a175a21ec00d114110b600687f8882f00344224179801a05e2203c00d0f39100e0068654848b003412243ab801a1afa1d4c00d085901ae006806a870f00346ba4375801a22721aac00d06a90dae0068ce686cf00345e3434d801a176a1a4c00d0e050c160068c3a82d700340b542bb801a4f42144c00d0fe109fe0068c5a83c7003427a41af83c6100a0cac0570eb900ae4048ac2800309fc0d78e3b000201f47254001835e38ec0008dbf0512010c13f84f91c8e06541ea8e3f0a9a00ac726863d0ade1e9c224922516d6390a015c0010aae00ac6f0827f035e38ec0ca83d51c7e15346df8e4728d61b143d787d91c9906560008dbf1c8e0a2402181af1c76) (ReplayFast.packedGroup 6 0x2bba06ecb0102e224dc0688afd075e0f1418880af08b2075c1d49372815b034457e89371602109434c80f102ba05ec5608339037e297c05c80dd134e043405640dd84ce188406e8aef26b20f0c33793010911037649b8a5f0172099c35a80d115fa164c1688a9904b60374167827e85a3099c35a82e504fd04360bd8ac106720574133862101a22bf42c989371602109421d8493075e0ef457280bb0b0e0fdc086923f153103c61338b0101a22bf449b92f3262a0ebc572889901e2297a133c00501a32b7406889a71a422b941688551126d03465808d2115ca161c49b80fb140e07841338b050d1a02ec0688ac102c2185409392b115de19b444993cf15320b9429e426796023484572893704ce0ebc44c876f0d9e2b94267893701762c0420e898d134d099e2bf826704e65572168c12715dd034656e8d5b15ba05ec3168499075e0bbc582876905a2281c40680d105523592068c93703c22c043468a5f017204ec6908ae5083a226430384550f6a55dc3b787651aa61b3c3d986ff01a2567c9058c1885a324dc580822f14be4a4438a876d11322b94690813a85073c7c14c902c84eb14e418b4211844a00520ffc64323d5068e02281a283bb0a2c85441db86ba0054313910c838b401c14590d282ef18f40bb85d120360e9c6fb41b9884e4eda0cfc3f107de0ef42174191832210842118b5e81eb03d4360419192c2107c4ae418380220e8c17440839526020c39b417d8846107c4ad41778b4a15342438b6b0ebe1ec435987850b8e10d423984a482b309d40ed40e782fa225a06bc2830509022637784d52b5d01f68d2808900fa46b2069cb8b000102de05b80d2818f209441340ada4a62bba051c97701462752044c3a7071e3982043c3a7204501f6742839123b901d616e82e88067022c0634025804208a40084021802a00447e08b93004a0de4884803302fe00847669105031643b411f90730a9e32c431e910a80430904123802120e643b41ec90fd220a0a6c32181130eea0bc42d181912202429c177848501ce51a42db821d27aa111a019c015002200940198ecd048e43b4120907306f23f045c99107043a40e428e807507b208443ef4075a1da4424882864321fa0d442d192ab05de16844f74033802a00cc11f90ed002a319c7e040339f8200cc1bc910928c641ca012c399002b004403e80250112005403a808707ba2d9404ed3b71931021e0438c9905d208a41d083890906445400386ad02b2117a043c07505d208a41d0838908ee11f47e79115010e181421195a5129225441df83710a9101d6114807505d217d42ed81770e5501d611480751932010407689490cce067c2dc80af013a0df42de80ad0b1a1522056c9490816571c0e58375092a10b495a80ac813b155420440758bd60ba4ad293b72746133426581bf0cda09041238057062a035a00ac01100fa060c1748229002a0e8488f4015802201f4012801500ea06e4043c2e904520e8476d913d0066134c8a2407583721414174822901da165476d836f09820e242119115013a181465695a500a2256a00ac07d00220ba4020822907ba2d94043834f0c0a00542ca8074802b0f7400a8b2683730ba411481b883070ba4114818303730e847e7418385d208a41d081771db6451414e862282ef141426d4089a25e3f1c31b8027144d00960088229004a0104174860901120f5469784e50892157c22b817681130044114821d004a01f40448fcf1fa63f347c68fc503fe14740048fc881130044012807d08d208a410e81fd01123b6c75c8edf1da23b6428e800908923b52044c01101da01f411482e9067e1044a3a86ef244a022489e85bd223a0fd41c781850bf606e47064089a8ea1bcc93086f50f6217445ad91230c7a0f3a03ec01101da02248908183004a157c03e4183802203b489682290306450a044c011045203b48a18089225a060e1d082e8811300440768fd1004a11a476e913f04560e0c2088229228613fc02082e9043a156c81f851d00fa0524038838f051636446b685fb21661bbc37881830cd6489435580890a8641ec650948880fb08a4076914305d218141c791168023176471380111c5a071403e8e36838b37ac0ee8dbd1c720a740e241dd83ba380ca3a86f324c238cc2a787d91c71077611f8001053a38e2008c011047e0772008c0111b7a091c0ee40119bd6176471380111c6e380c2a78e3912d232c20eec0011c720a746f541c5848e00020dcc1e1194106be2c68560801f056404681f7035e03f408292b1024e06e4338800f00d60f2410d856a835f133c0d780fb02b20b3c0778265027625bc1f588d106961cfc37081dd038a2c6c3718b2883bb2c745d48b2a838b25bc0e28423128a1b8c49f41c58a820fac4b7813b06961cf43db873b0f9e2e745c186650b0616143458445117622dc2e182da835f0bac0acc4cf01f609940fb808d02b2054c3848d2d020a56b4958866d027625bc46881af0e761c8c0e2826512de04ec58a8aa31656514c1688ac927a609645a08312838b04ec43b82e908ee2c5c5898a9d0b821504319408d811a0be40a681f70aaa06e2046c14d0396077404681c508de03ec076824f099e0cd2007d2b10cda003c1a495a50d0a126425e807325290d2600792b10cda569408286850979003e958866d01f607dc9b8800f002e016404d8349070e)) (q (ReplayFast.packedGroup 6 0x31201bc50f089218ac092806109f251e4076822700be556c1ff8367077e00da030c52904e218ac090947900c202bca6240618a5209c4113862b00c2011c443850f01da136422483e5120e50e48fe8da30b5221d431f4101a61e160206cc38b096101d60cf8756805f089c088955b045214d4080802f05020bec34480d903d601d412d847f083e0ba431c8aab05ba04e42c4891084b7096c16e885f072a37e414b8e8284b70ba4008847900da254203ac25b16922bec23c807484b711fc174863905ba04e449a40d9854a096c4e389bf134a273c23880d884b70a9403f825b1396268c4c083290301096e03f825b130e25dc4be832908e227c212dc1eb288e2e8c3de885f0b521d04194930684af08a4053890680c3087c11481012bde018455a425584aa029e053828f05263fdc1ce8e00814f00041ce80a7052e454212ac05100d509368db901f1e0237948ef4005800e00141f582dd0c6a145c39f810f0f262c4423a884884870d1c43c423d855a47ba11cc59d1649088611c84d683ff07d4120823d09de2e920b7c9210652244208ac4ab27bd0366194953e80d7002c41a806b01b2004c07d82a304321504a748a05065a2c0a06cc0d9082201ac005883501da068c32b802b0cf60b3c17282a310fa0d0410c854108fa2e5c3fa8b02821b08841d38ddf053637d206cc06b001620d41ac86b10b8a0e84667406b8002002c0ab82270086008e1d38358801701ac00780ed02061124ad292b12a6e109c1ea83e10cde19b42499299021a002c665807d2b4e0ddc6b584eb132a2212005c66f2532004c00582a301b2240c8f9853d059e0b940b7854103fe008c0c58327022907fe2e081fe82df53a457a8a0509422c0a005c00100860e9c1c9915b22e645c4771916b22aa153428085a5001614541bb410d844e2fdc0a98c4681d3456c8b885d11dc501ae081835d089204340628431085e0f54517836100d62b1403583f301da195c08180e90486000402183a70ea2456c8b991711dc645ac2e4816f1c46554a121c3f301da0a8c06c887d261611f43a8817081d303b432b810319960a8c43e85bd08fa0514172814b06aa03a45bc410d81da195c0868191083208dc2e09176846f026464c412f825e0002011c9e5121a28942c48423004508ce1ef827a84331ac446d40db82fe03b409481f3020601146f49143015e4b2476d82890226019c01080db22661fa446142038456378c1508dfe83bf0a5421f419f804e18da0b8d1e523c63c0c8ee91b90a0218f468f40ab815605c40e0937282cf03b40cf41658b0e485208ac1e115e22b9c54d8af901760cec08a828c80d306cc0b28167048601a42f8409b81360dfa0ebc38523cd070e101828b2046405c004900282ef31ec2248177190d06d614a8282836327e41f38ae082fb10bc4a4863682f717f43fe417588b610c20aecdd918f60e9c2b9410d82fa2d74210895e81f300c411b40f199320ef44a440dd95162a3452680f9147900ce2028032810710949ed407f800e0434476833701ba077c078807f11ea239447c832702ba23dc00995cb0d4623f4208842711e2161c9b1849b010635520aec4bf01ba2394476832701e20a9497e410d91f223b434d80f101ba239403f88f511f64fa419394d9059623f400988f7054a1d0a078c07f11ea0374472849f094223dc00988fc80ff01fc15280dd11ca03c447e832d00fe104409388f32b9623b40ef93e911f617042e585b3184501fe06e88e501e223f4196810d11ee23e44738589090a201c40588ed03be35546d788650e7e1cdc2b385650eda49f439480071a4223c406089bd27060ebc03f865f26f623ac1318d60821b03c447e80dd11ca113c47640f181ba2394009859f11ee03b431088f911ce1624ac994f311f502ae0b880ab057503764768dc111fa037415288f7065252cca9f92fd11f611c4003849d11e606ec47a40dd802623f447c88ed065250e447d93e9159a1cf400387b7082a06e447840cb85be13ca05fc48305d102f62b280ad0d321bac3b080bd27fa4fec05a8d6e817b4a343c892070f161d940f794af17f6306c1c985f8815b14dc2c289b8812705c422c4023ab3a17fa00ed2b52655004e07686a10c9e187430f801306ce2ffa009c6a10df6070c0e093a3015a193c30e861f0cae093460492b510a60074267949f048e08fc05e80231102004c05f83fb0c0a08b45a584dd07ad008e35086fb038607040df93a3099e195c95a846b08da1fb41b8837300461fa41fd898905da13d404982e9112e0d94228827d078d02f610d80bd019611b41b988010431032e98c80bf881e0f4411989c5089902f626f85e50a623864119840e815b007421593a2803b4e8c3508273084e02b400e857f272a091c1e940ad84e611449d1842704e6133c350949f0afe53144e283d2812f02b458289371602034457e8425017e281c69f87910f6e1e2c394927d09461a6445388a314be162405c82b5184a095c12a9459027600a404b804b0a9e159c05e80cb1582233c3308428819702b458280d115fa02fc50384a3126e2c04985865f15ca0ebc2ba40bf81a200140b88b0101a22bf434c893719560374572930b077a4d6c99481750cee19e4219843b0196103c5778369263206c4238878f0ef202fc22e8a99021e06d44d340dd82e2034457e89371602037424a843b1afe) (ReplayFast.packedGroup 6 0x56040fd8a72810b0c640428a89287253aa049c03d13b24cfc539403d807a2a341d8803d151a004c542891d1516024c18c94b8812700f45468013150a02f404981a313c1024e5458093007a2a340098a850d3a0b7ca6c873f0f260c9c0768d9325be29fc239938d0c4a29da01ec0ad130600f44f0811b0242503439d87cf0c620cbc4c19439151603741c08a771002086c3f64121807a278408d81f5015a260c31894391516503439d87cf070229dc5338769015e06e48fc80dd23fa2094159882082372a1405689830d22048c48e403d815a260c48e8d550e7e1e4c08d803d1509046e6aa873f0d9a02b44c1891d03da046c545806d14ce2474ae58411084e1fbc537411b815a260c48e8d4d0127299c2088092815b18c408d8a3d05ca02b40558a8502a6046c51e8631015a02ac542807100e64ac43378146823718c448e81ed015a02ac5458a8505b2173407d89e1286e1ce43e185c119e621a423b8a7f024e29da056d5ad0c62046c4f0891d015a2a1208dc30f01f601345424093923a024c4f0811b00262a3434895cb151656944c1806d09061b4a08dc91d01262784542869d02362a3419393030e7e1e4c1d8942508fa2a2a08dca85123a024c05689e08127063c05793b701da2a141f8804d06ba0cbc0c68421018901a62a085c105be08ca026c11f009a298418d804d14c24c0c39f879312422a3408f884100d2279421280ab097e358c08d898680d32a3449080ab063a06ac4f88d770e7e127c3c98a831ac611c44c3960514f50136055811f009a01a448e89e108421b72034c11f012601a494289d480d34cfc0908069093a277423f89652c0a11c44ed40939222024c47f404d815601344888913027e01fc0a8c2eb07f904fe48e85dd28190136420804d14ce2974091851f1305048ea2787a9281901a618f8d76809b02ac08f804d024204eca8e811f0242216442a95910f161ca40bf812305ce0bac51b897700d20bca091c0af023e048442c88552b221e2c39481ef02fe18541fe897700d20bcca1a8303146e096411785df192a0eec3ee80bb0392070420b8a55078205aa090c425169d013621280ab097e046c026847f000d013625f8425023604840f7811f03760c8c091804d1aee127423f897e82470b9c400412188e211fc4be411b85d6040c1fe84310c6d02ae055811a823f047c5278a4d024202ac525812313a603ec4ba890f1abe2902091c90f149a04845288a4114860cac091811f149e02ac525813314923484ac08a448267355439f87350dc20cac092d5dd05724d92091c12114a21284524811f149e02ac5258127148e290c6908a4508c22932090ca4d023e293c4878013149607bc52082df1315047e09083b1023e2942090c01314a20484a1c89d282432904526890f0656290cac081fb1489047e526890f14961094520933f065227c497e89d31486127452481bb08e2291a026ca371482296402688dc8237011454740f7810a020e05e808313c60ccc0d1408394be0c9c52f808315161094a9f92fd2b0211c424f8a6914e229e454083bd26a102f617080bd010603dc34a89771b8213ec79f40f7817a297a065c0ed0cad02f605e89850d3a020c170813e817b370405e84b90a06259205ec421010502ae041804514c22a3423e80ca814b11f427b4083923e244416f81f113162472022c045123e2474488808300fe120419481e9026616549754083808a244c041891e8127128c19580a525f9020e48885c105be165c48c809306b623fa022c045010602ac28f8a688157011453484bf017a1fcc022898514be2a2c212808301562a0424e82dd0fa102f6022898514be2a2c16e84f2808b011405e898314ba0b8c07b40bd808a07bc170898a808b020c0f78103017a1094022847d1c2656443cb87410236047c21b87ac823f046c23e87f5146d046e08181f3023619cc0a840bd94ba011408181f303de11f405e8a3d0236054403386730166509c210870c817b0b6417e40838106278c4f0842513aa0b7c9be408381062974056c421089d020e99f813b267e297c2128859094602b4946878b0e521e343e1811f148221540f7832d0b82193411180830ace184405e85752616295208fc4a30d1e185419281e50fd637c46b086490b7e169a041ca5d01062962052c41f123901d64a48026807703941218bd0806f011cad2874c803700ec1138111006e006c10f8b8f2bde4f542ef81d10246517ca1d817d081a1ba4207403b844e00dc01d805f833a0ba201dc037045219a400d862b06ba0e8c03a86e91066113201bc21f04520d7401b803b044e017c05280c50d2e56942b482d30305029601d822717ee0d4c01b804704521ba490880a5157e1c2407e844108c608fc62340a5a4221ba4287803700762d9c1138bf701da011c11480611312186421e84c503a2510c11f89ee80c3004417481db0722444c7678fc30ba2445a02fc50f089200dc01d8b670a16089c292804700be0e2c07280fd023e085a02fc50f089200dc01d8b670a16089c2929479008e08a41ae80c5014a25241e084e7087a1d9c3b9403b844e014401b9479008e556c088803b00c2017ca1c942907ca31240df823480bf51e40768037008e0d7409086e9071608ec07280ff066a017a090c0c503422522030c1110a1e1124023835d069a09141b3943b19ea039406c838b0bc2))) (q (q (ReplayFast.packedGroup 6 0xf62188c99018900e619e80b9076500d667b8024803b0d0c5668686800f001c09d8007003a004c5308911006a25dc01e8a57024e296401c86a32872092c4ea8a550e36058c25080bb146e0cb42334039800e297c00e8035122225dc01c8a5d0026298434682e10b8201b42a08140806b007401c80070026298448884bf025256b40518a5f03c200d43718a58807b001c52e89110846007401c897708f2043c02286d50db200f43ea8a55084e572c52f82e10bfd01160f3806d297900f605d87768073001c077803912ee00f452f8045059e001c48881e714ba00740098a610d1a1504241806d0ae2108c3ed8a3714ae34241b483ad04090116003803d14be03bc01c897705c202fa01ec0ef0072001c00e943909f500e6003801d007256b452f4039800e007425f81290146004c530803514b2128452e854103ee4ac4337803908ee295c08e845f2532309c17281a91f0100e68ee801b08a100d60038a5d003a244495881270cda295c23b80851a424f3c52a853d0cba0b9451b401d807a001c0268a5f008a0c64055833313aa0cc408f891114ba1a640b0813b007210940f780ed0a8211f401a80a10f1e1e2c51b87cf0e520b9400e82151002295c44180690e0a17dc52c86b5043e05b4041842f1ef1020e1f9815b077a3dc2034c00714ba00f448881ef009a297c23e80350f1e1f3c2a084250d32295c441829928910136003804d07622982026c069009a03bc09a8229071901360038631008a00f4026832f1222297421289d5032604c434c831903aa296404a84a300d24c2c0b3842f00a23dda034c03d000e244452e84250d32011418c897707622984026832f13aa13ec251861703662cca022c03d00d2020c003891114ba10940f780950c620134022809312ee0c3c4ea84a3065a34fc0c992ff0f2203bc0d99207019a019c09a4093800e244452e8425012a0aac4ea80af0109020e01e80690c6201340228083012602940d385df05ce325416b8221167d0296003891112ee1a3c27d8138812700f403480830d1e001c488897726ae28da042c0070275020e01e8069008a18c402682eb05ae020c04285df1a66325410e81350e1204144468314810b00f40348045000e0bac318804d05ae020c30789d503523ccc52b8069065a00f4251847122d9020e6878313037e09fa034c0070196298201eca5b000f001c034803d010a020c47f8d5f13c5020e0498083002601a4003803d014a02b4435886f151e1da421180b5023d02b605280691abe00f2052c0830026001c03482dd007a3c9439d87cf1242247c24182048127244c0348007007a357c5344083800e01a401e81290072020c6af891a810b0214003817f014a020a042c327000e01a416e803d1e4a1cfc3708013010a247c547848f14d22a04690958114e10216009806901e60b7401e8f250e761b5c04289291241021603482f501e6201406e806905ba00f4792873b0dae24a2034c007007a021401e8093015a004ca7580b705be01a44908a6b2b4a109c4078a7280d300f404980ad002653ac05b80bd00d2244a05ec03d0d360b7c1a2873d0f6e04ac05e8415122902f6034803c816f004c003803d123e278c5478a69016e29c46908a81094204ca05bc69b2b061cf43db873f0eda1b340f6841d18361fbc1c98164815b001c0568083950e020c05540ad8126029616f802b007a1a6c2a080ad064e536439f8793014a246c43388630846215c23d82330b0616142e185bb00d21aba056c8ff05fa277a049c007007a024c07d80ad016e0ccc6d480bd05be150406d40bd81ee2a1a05bc0ab151102b607d8007007a011454380691235024e003803d010b01fc4c280391302004c4c3806983da108c0344039817a02aa003c03d007207c420f80930c52013418780ad000e56ac3cb8741065250346bb807e800f00e4056849d012618a402684bf065e001c48c8913010a50fa003c0ad065200e424e80930c520134187803d0d36048cac0800712fe4c2c4bd40ad812600e4314804d061e24844c382dd09e1024e01c80ed015a12d405b8093093a127c4f24093807203b405684b5016e033c01e80f513ca27742f6930b0916024c6bf89da81eb00e407680ad096a02dc067803d267e2a0c535930b0916024c6bf8a7a819f248425188fe816f00e407680ad096a00f420f80b71242113c47f40b7807200f407680ad096a53ac6bb40ad80720ec40264085815e069c2248166807300f40568423007202b4042811b10ce218c5328121130201b405a811f065e02bc07683290002015c1588175164102d6036817f03da185418f848d0e761cfc39b86d70d9a1ca44c680cf016e06cc0db80b506020b7413080f5026d048601c815114c9046ea1c8039807a02b41d894eb0072046c132958103f6276208dc0390d4600f405681ed076253ac983873f0d9a1cec36b95d92b02046c9588007049625ea08dc06d131a06dc1e640398072047c1d894eb015a00f4ac08a6d13be29940f693070e7e1cd43708085261629f425081248073277c01e80ad03da0ec4a7593070e6e1ca4042869b0c2a07640b08d45147609642ef82e7077600e496181b714ea260423c94d2815b246c04283b102de56b403f80ad281a1cfc370803d0d3603cc2478919024e05a448b40dd922e049c48c40ada87223fa042c3b1010a00f44908a8914d6) (ReplayFast.packedGroup 6 0x8f4377877100b60a148ed87d7237d016e1568001003e0a2c0e28ec702ee439a01bc173059e000400f805b006e0a2c060858b07f21dbc3a0801d00c60e9c2f78e1d193618f458240638002434443f8b4d0ba2437a006c06105d60f540058103028a11240b9800106c210bc27c83f3001a00dc0b88a1f190d0186005814b06ba009c26681030002007c11b8c79074a321a02ec2e505d6001c005844902060cd40b992b52532052c1ae80fd007e0cd40b98c09002600ac18c800b08920004029803508220f54217928907e600dc0b88c87059a14fc2c4886515fa2af454a8a030baa2bcc34987ca806f05cc000801f00b60a2c01b8e1d193636ec2e88e1480b7018402d4037805a05cc00083a7049a437c76285d121a100d61b0804706ba009c4148949078203c4073400b800201340b9801f013e0ee41458e9326de2e646978f370ba23cf2000c0350002006c00f800b006e19ec116860901ca017410a855300d60f9202ec67b006a000400f885b188e16d41208b3f062a1c241f24037801600d4000801b003e00dc072871900b30bac035400b848e0002004d09b1e062d648f14001801200d400d800b02e60ab400f821b006e011c07284490196016415482e705ca48fc084817f00ba00040218e8b23d23c2c83091eb0c8600b46c880890d6d00060b9801b055a007c02d83a7000208ac6e98e870c8636441ab86f7097e27ea02ec0350036002c004821b00b20aa400f829d0002010c15386ef241a354c1d3904280b300d400d803702e6007c6b2899527be138c177805900ba010c74591e523d23c2c8f5818b005a17446c391bf074642848ea83d5248501860b983a7003e08ac6e98e870ba239b202ec17300b6006c01b86bd074e007c1158dd31d0e174473683a107aa024202dc1730036007c0eb805d1a5e0b0a02cc01f053a000400d804309c600dc0b983a70d7a006c021801f22da02c41ea80e8806f007c358812f06b10026005821b006a006c0b982ad003e00dc02c804701ca1124443810901c648fc15482bd05ce28240cd832f04be310406184eb09c603ac04d86a5276e0b0c0bf81730892006c0fe86bd07aa016c004801f061a35b46708e6a8013331c8dc91d923c600248ee405b80b6007c18683a7071e35b472d405b803e12cc29d86ef241a354c82e904d030a3af202cc00b171e05cc01a801b003e3a3c11e86ef241a08fc10d805b00b22d8202ed1cd074a3a0a02dc00b171e0aa40b980350036007c747823d0dde483411f821b054211343f482ef00c201a402d8b591e560e9c6eb4019a57a0bfc00c8080806f002c01a82e5254200dc031804701ca081c4ca849700ba13ac300837e80d30a8400f8533040500de00582e5047e00d400f8069002603ec0fb8335022e0bbc2d084e300c600dc01a801b001605cc156801f0d7a0f54161801f061a01f46c886ef0dea1bcc91187b124c201bc03a8083213e4a4c8de40839702174484840758bde0e9c1c78ab11cc901be00f8a9f17021744847406980160b94950803506ba018c02380e5040e125c217807480c7002c1728b8e80b30aa401a801b05de09ac136805880c33a6c7968b591f09016e00f80611841016602c8f0b23d62d6485040598772007c02c805b16b2191c6a9903280c3354c748405b803e30846a98ebe80b3007c1018d5320c5013e15e86a5066a0c24185826b0796083a005c0350036007c11680590cf61824076824f001600d433d8047003618242248907189207fc1cb804f1381016601a801b003e08b402c806f00c2018c0fb815300b5018e01a824900b2112400d801f045a018403480e500c63024029805908920e5a031c01f26ba00d422487090ada2afc00d822d008e182407283350d4a032433f9299143e01f4031852d288501a600d801f05d20a5c74191e507260e5c8d54061806a006c00f822d0492016402380e5110e042410a82c109ae097c04580c300b2112400d801f045a1a0c034829700c101a602c84490036007c11686830585016600d801f0cd20a540ef81130c6e0a841d2914480af0f849db405580361822029c04706ba0e2c06c81bc806b014c1138035003e461c14e8b9080a700d40298907003e0154147829d166901561ce800080a7319c5149150806b00d402a823f044e091c02983310ab9014e00f8d1901da13f48f7833505de1bdc3a586ef244605ec3998d2700a5015602c805508a22fdc620830705de03b41238cf700ae0a5c8cd8eed16b2423202cc01f17220a5c3064057a0e644245ac8ecc80ab18244a0821f1a6600ba029c17b0e663064659875a809b0a841634035865e157200fc067003e0d7401a824700ae0a3c1084035803e0874020835d009a03b4033803501de0e0c2248103029a014400a828f052e00c40478057022a08fc184943f05f202cc2af8007007e0d7400a836107da146c2088927083615e42c4868d0302206c0f0846518aa2bda00fc04d006a05340a4801f055e09fa00fc04d006a05241c180ed003e014a01fc00f0079007e026823f006a08a410e80ed011e040c19a82ef0a26053401f8031003e03e40d8832116b20e6c83c403f829a00fc2af851b1281014e0228149029a09fa026c067044a01341ae801527620a3c02a805300ae071c14a404d844a08a401a827d27d6016445a828f032900d6112829500ce00d2022c2af0e89)) (q (ReplayFast.packedGroup 6 0x19ac1858497256213441b093cf129a1a2428d841b124e15e40c08af7006e206a014c0ed009200cc1f740258206008c0a18149043a01c4114806701da000c0148025008a05b2012c00700060c6411f80248053050c1628d6b294e12ac135867f00a60122012c029006200b41cd80248063192c20d892708261a6423e80b90302156450380972a0900a617480350052192c20d892704a217c2011c00300ba00c400d80110046018612a8906804700c400d8043007e000c384806101da091c0ba4019803200a494f802280630174001804b0002112433e401180220dec018406183ee34b4553405d8006055a02dc431085e51fc1824021805a0db4010400382e6089c0014001800206b202cc0010415015e0008506809f0004373404d80020732025c001046101260008794808f0004096404380024e7a01fc0010fa500f60008f9c806b00047c9403180023f02016c0011f9d00ae0008de6805300047d14027800236da011c0011d5d007e0008ea6803b00046f940198002400a00bc0011e2d003e0008fea801b0a8c16a83408017143411c93e8800b01fc05c89c9139a094c4d34003844a00040078019003a08c40069439003e010c0a780310c8618a40c881ad06d20b3c057818d000e0d548fe8449012208bc6d18ca7085e34bc0028d050b52002c001900300da0624757400d803a0064007821b002e0034003401f9932007a006c001046228240d683690086053c01886430322007c05781a706aa1124048822f1576329c6978d050019007e000823106ba053c218803d021a404200bc00105da06b4118814f03ea4b3c9db866f003e06e41b18057034e031c15f92a71882005c2779386803f07d42158209034a100427181c91689002e0008db70016347c6f9401d8002003c00f9439048e08c411f801d032e0d7401e92bd00c2016a00fc019001e05fc176821b003e091c11f832f00020aa43f689c11bf240847c98eaf1f46012c1098029294a1c0200fc00f0032000411881ad047e091c0fa82ed276e007c6978107032e11240bc8158803f4b3c337824705da086c19787ed00f2252ca808b4a80330064054800e8033057c007c00f0032007c000814f04620f941438b7b074e2e2a00fc001029e0a7c0118218803300040078019003e08c41f28047115e2ffc0718234803f00040078019138a0bb410d823107ca011c00f92b50a41006600c801d85ce009a00cc019001e0bb410d8247047e007419880010c623a3c3f6804313823c6c7578fa32aaa131c80f401d800208c417681f9000200ac0d6815d06c6013a00cc00f048e08fc10d801d0d4600040d6801902b9007617682a9000e004c19a82ef063200d400e802d12722c144d48c4f160500b62e0802d01a2281c49b89a715ee108c05c806d01e600de0b184a10c7500760008ca7000e3a3c0098319059e130c00e873b0e7e1cf436b86cd0f6e00dc0248589007e01344b189d108464d4a026c0010a82226c759938b1f4d01264e78a3312c22d8c241813c807f00046ff902b074a166a01bc0430c7a00c2016c00109d200b46ea4035800240b4700902f1f2a3adc7d48d530a9e1c1c951402d939a03cc518402b800210c464c8680801f00041188059000208fc1188001005a0d7401f8ca70892003c123810501fa052c17581ad008600c40158631066200d421783d507e64a247cf80e70ade01dc3d39225076e401c6f983a7200500ae18c8335287e001c04c802a8063000480f8dfb074e409a007c001005a091c1728013001e08fcad292b1084e08c4000866f066a04140a5844906c20f5494c8031254220e40d64031800219b43388561194e0bbc13a8cf50092078c28a8031006e010c7cf863d0ade1e9c3d592230f62013402e81c31f6901761d385ad04f101360008fa718323aca021c0011bfe021c81540378002380475b82852012407401480de8063000480c8fa520520804802402b8056152c3a8886513e900b61728027971e057200fc047005900367578d1f2005002e0008e010c7a37ea002c07f139e4ffc4d44001800a002c000801f0331002e00d80050016000401887e480170014000801f00162b4c008400b800a007c00d822d000200c41c9886103ba4462004c013182e4ac2002c009044e007c002800b048e461a005c0050012089c00f9187044e001411f801f02e62e44145817b1a3208f437b874b0de6498400084ad06be2e0483440058012089c000801f000a091c069800d008500160048173044e000400f800b000a01ec069800d874e2de2004c001053a035a002c2270436002c023835d000208fc004800d005a066c01b8027000a50e401e4005844e086c000801f05da362c00286fb0cde2d2c20b8d2f191900162298001009a0012013c00b06ba027401340378016011c071823f089200dc02e92bd287201861ea80ff085e0f6c02980c30b0101761ea817300020bb40bc86750a1100de0bf804701c611241ae8173055a009c9db803715764af402dc35d004e011c07f8949092e040425840378002007c63981cf10fd00b60718227021208d40708677115e2d2a006c17306662ffc95a89c50a420bb2004c22700160d7401f8227043608fc02e83310002129c177800b020605141758007063211240238173003e018420883d5001a4ac4336823504ea072c0328369006e327c6438009005a) (q (ReplayFast.packedGroup 4 0x365058427056d002e35180d4800b003c00680070012000c002800b003608b40008397089219ea005c011014e002a002c00f001a001c00480030632091c009801b045a08340008397089201340238004802703b400c400f802600340048003001e005400d82570021004e0768013048e000c00680150036006601f817500850056116947b0001004e0048003001f00bc304400d800e002400180670452087431780210a1a2c949f4898901724f544e085f080130024001800d0d4607dc13482c902320124114803e801b002400195950012000c09a8051002200fc021842f07e60fec0308009000604d4028804b0222151c02c85272ab603b4123823f0ac20eac19a82ef003200341ce801d004e4a7c015400d807a1f240074009804608a40338003000e002400a801303ee03ec3318e130042055425d800d0216106c49385790b12108c05c868d0302206c0f08c550072025c0b18af6802b0024001867b0006008c033822900420024331821d000e0c6412380150c96106c49380b90be24c4401840159c2603b495c8d6b088245fc33f85b102fa016c2064009804603b400181490286009400480450a7900260118025011a004c08180ef00e6087400380710452019c07680030632091c11f83350a720be4059802906ba0054004804d01ca) (ReplayFast.packedGroup 3 0xe0024001800b003601540028001045a0e5c224805f052219a41d3800d005900160018009000a002c02a801b00ce08749d88021131238f4007827d06d607fc01d400f800619ec0048bb1043a002c9d8800300aa006c0338021131238f4020927704de09dc3028247065e013402f81b504ba0e3c027801f030e005a006c66903a614349f481b50a8216bc03689a68017001400480030016012c01f80430022003c0068988801f03b400280030d460a04134955b0222151c59882f7048a0fec11f81ae8017019c11480210092002c0e9898900ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29976 : (runProg 6 (evenMask 217) (s29976,get4 s29976 0) p29976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h82 h84 h86 h88 h106 h108 h110 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1288 26)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3955,(R Z7265 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5143 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2010,Z6139,Z2010,Z2010⟩,⟨Z3097,(R (R Z6763 u82 82) u122 122),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z221 65),Z4466,(R Z7440 u110 110),(R u65 Z221 65)⟩,⟨(R u26 Z1292 26),(R Z5501 u87 87),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2261,Z6311,Z2261,Z2261⟩,⟨(R u127 Z3258 127),(R Z6876 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z496,(R Z4756 u72 72),Z7646,Z496⟩,⟨Z1470,(R (R Z5750 u96 96) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6543,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R (R Z7027 u108 108) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4962 u87 87),(R Z7736 u108 108),Z680⟩,⟨(R u36 Z1819 36),Z5982,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2800 u120 120),Z6667,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3742,(R Z7167 u110 110),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u72 72) u120 120),(R (R Z7284 u82 82) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),(R Z5180 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z2048 36),(R Z6176 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3153 127),Z6816,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4542 u96 96) u120 120),(R Z7487 u122 122),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1308 26),(R Z5621 u38 38),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2358,Z6410,Z2358,Z2358⟩,⟨(R u127 Z3293 127),(R Z6905 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4812 u72 72) u87 87),Z7665,(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),(R (R Z5811 u38 38) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2609 49),Z6572,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3574,(R Z7051 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R Z719 u110 110),(R Z5006 u96 96),Z7779,(R Z719 u110 110)⟩,⟨(R u36 Z1835 36),(R Z6011 u108 108),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2912,(R (R Z6699 u110 110) u122 122),Z2912,Z2912⟩,⟨Z3773,(R Z7195 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u38 38),(R Z7342 u122 122),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5443 u87 87) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2115 106),(R Z6204 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3196,Z6832,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z320 15),Z4636,(R Z7587 u122 122),(R u15 Z320 15)⟩,⟨Z1381,(R Z5661 u96 96),Z1381,Z1381⟩,⟨Z2465,Z6451,Z2465,Z2465⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩,⟨⟨Z591,(R (R Z4872 u38 38) u72 72),(R (R Z7684 u110 110) u122 122),Z591⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5853,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),(R Z6599 u122 122),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3619,Z7105,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z743 79),Z5045,(R Z7817 u122 122),(R u79 Z743 79)⟩,⟨Z1901,Z6055,Z1901,Z1901⟩,⟨(R u26 Z2978 26),Z6721,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3845,(R Z7228 u82 82),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4350 u87 87),(R Z7396 u122 122),(R u65 Z129 65)⟩,⟨(R u26 Z1241 26),(R (R Z5463 u87 87) u96 96),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2214,(R Z6228 u82 82),Z2214,Z2214⟩,⟨(R u63 Z3237 63),(R Z6852 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4726 u120 120),(R (R Z7626 u108 108) u122 122),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),(R Z5726 u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2526 113),Z6496,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z6985,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4902 u72 72) u120 120),Z7712,(R u15 Z621 15)⟩,⟨(R u106 Z1755 106),Z5871,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2750,(R Z6636 u108 108),Z2750,Z2750⟩,⟨Z3668,(R Z7123 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5099 u87 87) u120 120),(R (R (R Z7845 u108 108) u110 110) u122 122),(R u15 Z760 15)⟩,⟨Z1963,Z6095,Z1963,Z1963⟩,⟨(R u127 Z3056 127),(R Z6744 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3875,(R (R Z7244 u82 82) u110 110),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u72 72),(R (R Z7271 u82 82) u122 122),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2025,(R Z6152 u108 108),Z2025,Z2025⟩,⟨(R (R Z3121 u108 108) u122 122),Z6786,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4490,(R Z7448 u108 108),(R u65 Z232 65)⟩,⟨(R u26 Z1296 26),(R Z5505 u87 87),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2303,Z6323,Z2303,Z2303⟩,⟨Z3264,Z6881,Z3264,Z3264⟩⟩,⟨⟨(R Z506 u90 90),(R Z4764 u72 72),Z7650,(R Z506 u90 90)⟩,⟨Z1479,(R Z5792 u38 38),Z1479,Z1479⟩,⟨(R u49 Z2550 49),(R Z6552 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,(R (R Z7033 u110 110) u122 122),Z3521,Z3521⟩⟩,⟨⟨Z690,(R Z4980 u96 96),Z7751,Z690⟩,⟨(R u36 Z1823 36),Z5991,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2815 63),(R Z6678 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R Z7172 u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4078 u96 96),(R (R (R Z7289 u82 82) u110 110) u122 122),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5185,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z6188 u82 82),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u127 Z3164 127),Z6820,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4550 u96 96),Z7569,(R u86 Z290 86)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R Z2371 u42 42),Z6416,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3318,(R Z6909 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z565,(R (R Z4838 u72 72) u96 96),(R Z7669 u110 110),Z565⟩,⟨(R u26 Z1513 26),(R (R Z5815 u38 38) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2623 113),(R Z6582 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,Z7071,Z3589,Z3589⟩⟩,⟨⟨(R Z723 u110 110),(R Z5011 u96 96),(R Z7789 u108 108),(R Z723 u110 110)⟩,⟨(R u36 Z1839 36),(R Z6016 u110 110),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2926 49),Z6704,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3813,(R (R Z7201 u82 82) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z88,Z4174,Z7355,Z88⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5449 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 Z2171 106),(R Z6212 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3200,Z6836,Z3200,Z3200⟩⟩,⟨⟨Z354,Z4678,Z7598,Z354⟩,⟨Z1390,(R Z5678 u38 38),Z1390,Z1390⟩,⟨Z2500,Z6466,Z2500,Z2500⟩,⟨Z3394,(R Z6970 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z602,(R Z4879 u72 72),Z7688,Z602⟩,⟨(R Z1630 u24 24),(R Z5857 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6607,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3637,Z7109,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z747 79),Z5052,(R Z7824 u108 108),(R u79 Z747 79)⟩,⟨Z1912,Z6063,Z1912,Z1912⟩,⟨Z3018,Z6725,Z3018,Z3018⟩,⟨Z3854,(R Z7232 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4358 u87 87) u120 120),Z7413,Z146⟩,⟨Z1261,(R (R Z5479 u38 38) u87 87),Z1261,Z1261⟩,⟨(R Z2237 u108 108),Z6242,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3244 63),(R Z6858 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u72 72),(R Z7631 u122 122),(R u65 Z446 65)⟩,⟨Z1430,(R Z5738 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2530 113),Z6508,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R Z6996 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z634 15),Z4909,(R Z7717 u122 122),(R u15 Z634 15)⟩,⟨Z1765,(R Z5935 u108 108),Z1765,Z1765⟩,⟨(R Z2775 u22 22),Z6642,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3683,(R Z7127 u122 122),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z764 15),(R Z5118 u38 38),(R (R Z7850 u110 110) u122 122),(R u15 Z764 15)⟩,⟨(R Z1972 u110 110),(R Z6102 u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u127 Z3063 127),(R Z6751 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3881,(R Z7248 u82 82),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u72 72),(R Z7275 u82 82),(R u65 Z20 65)⟩,⟨Z935,(R Z5161 u38 38),Z935,Z935⟩,⟨Z2030,Z6159,Z2030,Z2030⟩,⟨(R u63 Z3125 63),Z6807,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4506,Z7465,(R u65 Z239 65)⟩,⟨(R u26 Z1300 26),(R (R Z5599 u38 38) u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2339,(R Z6336 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3268 63),Z6885,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7655 u108 108),(R u15 Z524 15)⟩,⟨Z1495,(R Z5803 u38 38),Z1495,Z1495⟩,⟨(R u113 Z2573 113),Z6559,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z7040 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z695,Z4987,(R Z7761 u108 108),Z695⟩,⟨(R u36 Z1827 36),Z5996,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6684 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3761,(R Z7181 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4110 u120 120),Z7296,(R u1 Z40 1)⟩,⟨Z1037,(R Z5190 u120 120),Z1037,Z1037⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R Z6194 u82 82),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z3177,(R Z6824 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z295 u72 72),(R Z4606 u38 38),Z7575,(R Z295 u72 72)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6430 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R (R Z6913 u82 82) u110 110),Z3323,Z3323⟩⟩,⟨⟨Z581,(R (R Z4853 u72 72) u96 96),(R Z7673 u108 108),Z581⟩,⟨(R u86 Z1535 86),(R Z5825 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2636 113),(R Z6587 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,Z7095,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z731 15),(R Z5025 u38 38),(R Z7796 u122 122),(R u15 Z731 15)⟩,⟨Z1886,Z6022,Z1886,Z1886⟩,⟨(R u113 Z2953 113),(R Z6711 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R Z7218 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4318 u87 87),(R Z7378 u108 108),(R u1 Z104 1)⟩,⟨Z1141,(R Z5453 u87 87),Z1141,Z1141⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z6218 u82 82) u110 110),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R Z3225 u122 122),Z6841,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4698 u120 120),(R Z7607 u108 108),(R Z377 u24 24)⟩,⟨(R u26 Z1395 26),(R Z5706 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2505 u108 108),Z6482,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3418,Z6974,Z3418,Z3418⟩⟩,⟨⟨Z612,(R Z4890 u72 72),(R Z7696 u122 122),Z612⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5862,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),(R Z6616 u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3651,(R Z7114 u110 110),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z751 79),Z5056,(R (R Z7829 u110 110) u122 122),(R u79 Z751 79)⟩,⟨Z1922,Z6075,Z1922,Z1922⟩,⟨(R u63 Z3031 63),Z6729,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3861,(R Z7236 u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4366 u87 87),Z7423,(R u84 Z175 84)⟩,⟨(R Z1282 u90 90),(R Z5486 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2247 36),Z6260,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3250 127),(R Z6864 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4743 u72 72),(R Z7638 u108 108),(R u26 Z465 26)⟩,⟨Z1452,(R Z5742 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z6523,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7004 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z648 79),Z4919,(R Z7725 u108 108),(R u79 Z648 79)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6651 u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3697,Z7149,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z768 15),Z5126,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1976 u110 110),Z6111,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3086,(R Z6755 u82 82),Z3086,Z3086⟩,⟨Z3885,(R (R Z7253 u82 82) u110 110),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u72 72),(R (R Z7279 u82 82) u110 110),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),Z5166,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2038,(R Z6170 u82 82),Z2038,Z2038⟩,⟨(R u63 Z3139 63),Z6812,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z258,(R Z4522 u96 96),(R (R Z7479 u108 108) u110 110),Z258⟩,⟨(R u26 Z1304 26),(R Z5606 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2345 u110 110),(R Z6348 u122 122),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3272 63),Z6894,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4808 u72 72) u87 87),(R Z7659 u122 122),(R u79 Z543 79)⟩,⟨Z1500,(R Z5807 u38 38),Z1500,Z1500⟩,⟨(R u49 Z2596 49),(R Z6566 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3555,(R Z7046 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z708,(R Z4993 u38 38),(R Z7767 u122 122),Z708⟩,⟨(R u36 Z1831 36),Z6002,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2882 u24 24),(R Z6690 u110 110),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3765,(R Z7190 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,Z7333,(R u1 Z44 1)⟩,⟨(R u86 Z1057 86),(R Z5437 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,(R Z6199 u82 82),Z2109,Z2109⟩,⟨Z3188,(R Z6828 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z308 15),(R Z4618 u38 38),(R Z7583 u108 108),(R u15 Z308 15)⟩,⟨Z1364,Z5652,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6440,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨Z587,(R (R Z4858 u72 72) u96 96),(R Z7680 u108 108),Z587⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5832 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2653 36),Z6592,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3615,Z7100,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z736 15),Z5030,(R Z7809 u108 108),(R u15 Z736 15)⟩,⟨(R Z1896 u38 38),(R Z6028 u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2961 u122 122),Z6716,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3830,(R Z7224 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4327 u87 87) u96 96),(R Z7382 u122 122),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5459 u87 87) u96 96),Z1235,Z1235⟩,⟨Z2197,(R Z6223 u82 82),Z2197,Z2197⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z6847 u122 122),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4706,(R Z7617 u122 122),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5721 u38 38) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6490 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R Z6978 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4898 u72 72) u120 120),Z7705,(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5867 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6627 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3660,Z7118,Z3660,Z3660⟩⟩,⟨⟨(R u79 Z755 79),(R Z5094 u87 87),(R Z7834 u108 108),(R u79 Z755 79)⟩,⟨Z1954,(R Z6087 u110 110),Z1954,Z1954⟩,⟨(R u127 Z3045 127),Z6735,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3866,(R Z7240 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4446,Z7431,(R u1 Z200 1)⟩,⟨Z1287,(R Z5497 u87 87),Z1287,Z1287⟩,⟨(R u36 Z2251 36),(R Z6292 u122 122),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3254 127),(R Z6868 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4748 u72 72) u120 120),(R Z7642 u122 122),(R Z481 u42 42)⟩,⟨Z1465,(R Z5746 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z6535,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R Z7018 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4957 u38 38) u87 87),Z7730,(R u79 Z659 79)⟩,⟨(R Z1813 u100 100),(R Z5964 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2796,(R Z6659 u110 110),Z2796,Z2796⟩,⟨Z3719,Z7155,Z3719,Z3719⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5136,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2002,Z6131,Z2002,Z2002⟩,⟨Z3093,(R (R Z6759 u82 82) u108 108),Z3093,Z3093⟩,⟨Z3923,(R Z7258 u82 82),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3963 u120 120),(R (R Z7267 u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5144 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z6142,Z2015,Z2015⟩,⟨(R (R Z3118 u108 108) u122 122),Z6781,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4470 u96 96),Z7441,(R u65 Z225 65)⟩,⟨(R u26 Z1293 26),(R Z5502 u87 87),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u36 Z2262 36),Z6312,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3259 127),(R (R Z6877 u108 108) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4757 u72 72) u96 96),(R Z7647 u108 108),(R u106 Z498 106)⟩,⟨Z1471,(R (R Z5751 u96 96) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6547,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,(R Z7028 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z686,(R (R Z4963 u87 87) u120 120),Z7738,Z686⟩,⟨(R u36 Z1820 36),Z5984,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2808 63),(R Z6672 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3745,(R (R Z7169 u110 110) u122 122),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u72 72),(R (R Z7285 u82 82) u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),Z5181,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z2049 36),(R Z6182 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3154 127),(R Z6817 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4545 u96 96),(R Z7488 u122 122),(R u86 Z281 86)⟩,⟨(R u26 Z1309 26),(R Z5623 u38 38),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2364,Z6411,Z2364,Z2364⟩,⟨(R u127 Z3296 127),(R Z6906 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4827 u72 72) u96 96),(R Z7666 u122 122),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),(R Z5812 u38 38),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),Z6574,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z7052 u82 82) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R Z720 u110 110),(R Z5008 u96 96),(R Z7781 u122 122),(R Z720 u110 110)⟩,⟨(R u36 Z1836 36),(R Z6012 u108 108),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2914 49),(R (R Z6700 u110 110) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3774,(R (R Z7197 u82 82) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4155 u38 38),(R Z7348 u108 108),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5445 u38 38) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2116 106),(R Z6206 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3197,Z6833,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z341 79),(R Z4638 u120 120),Z7590,(R u79 Z341 79)⟩,⟨Z1382,(R Z5662 u96 96),Z1382,Z1382⟩,⟨Z2477,Z6456,Z2477,Z2477⟩,⟨Z3378,Z6960,Z3378,Z3378⟩⟩,⟨⟨Z593,(R (R (R Z4873 u38 38) u72 72) u120 120),Z7685,Z593⟩,⟨(R Z1627 u24 24),(R Z5854 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2669 u20 20),(R Z6600 u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,(R Z7106 u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z744 79),Z5046,(R Z7818 u108 108),(R u79 Z744 79)⟩,⟨Z1905,Z6056,Z1905,Z1905⟩,⟨(R u26 Z2980 26),Z6722,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3847,(R Z7229 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4353 u87 87),(R Z7397 u122 122),(R u65 Z130 65)⟩,⟨(R u26 Z1242 26),(R (R Z5476 u38 38) u87 87),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2229,(R (R Z6230 u82 82) u122 122),Z2229,Z2229⟩,⟨(R u63 Z3238 63),Z6853,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4730,(R Z7627 u110 110),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5729 u96 96) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2527 113),Z6503,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z6987 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z622 15),(R Z4903 u72 72),(R Z7713 u108 108),(R u15 Z622 15)⟩,⟨(R u106 Z1756 106),(R Z5872 u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2753,(R Z6638 u110 110),Z2753,Z2753⟩,⟨Z3670,(R Z7124 u110 110),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z761 15),(R Z5100 u87 87),(R Z7846 u108 108),(R u15 Z761 15)⟩,⟨Z1966,(R Z6098 u122 122),Z1966,Z1966⟩,⟨(R u127 Z3057 127),Z6746,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3878,(R Z7245 u82 82),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3975 u72 72),(R Z7272 u82 82),(R u1 Z15 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5157 u38 38),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2027,(R Z6155 u110 110),Z2027,Z2027⟩,⟨(R Z3122 u108 108),(R Z6788 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4494,Z7450,(R u65 Z233 65)⟩,⟨(R u26 Z1297 26),(R (R Z5506 u87 87) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2304,Z6324,Z2304,Z2304⟩,⟨(R u63 Z3265 63),(R Z6882 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z512,(R (R Z4765 u72 72) u120 120),(R Z7651 u122 122),Z512⟩,⟨Z1480,(R (R Z5793 u38 38) u120 120),Z1480,Z1480⟩,⟨(R u49 Z2551 49),(R Z6555 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z7035 u122 122),Z3524,Z3524⟩⟩,⟨⟨Z691,(R Z4982 u38 38),Z7752,Z691⟩,⟨(R u36 Z1824 36),Z5992,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2826 63),(R Z6679 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7175 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u38 38),(R Z7290 u82 82),(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),(R Z5187 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R Z6190 u82 82),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3165 127),Z6821,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z291,(R Z4590 u38 38),Z7571,Z291⟩,⟨Z1343,Z5639,Z1343,Z1343⟩,⟨(R (R Z2374 u38 38) u42 42),Z6420,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3320,(R Z6910 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z569,(R Z4848 u72 72),Z7670,Z569⟩,⟨Z1516,(R Z5816 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R Z6583 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,(R Z7077 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z726 15),(R Z5021 u38 38),(R (R Z7790 u108 108) u122 122),(R u15 Z726 15)⟩,⟨(R u36 Z1841 36),Z6018,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u49 Z2927 49),(R Z6706 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3814,(R Z7215 u82 82),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4178 u120 120),(R Z7365 u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5450 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z6214 u82 82) u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3201,Z6837,Z3201,Z3201⟩⟩,⟨⟨Z366,(R Z4682 u120 120),(R Z7600 u108 108),Z366⟩,⟨Z1392,(R Z5679 u38 38),Z1392,Z1392⟩,⟨(R (R Z2501 u108 108) u110 110),Z6472,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3395,Z6971,Z3395,Z3395⟩⟩,⟨⟨Z603,(R (R Z4880 u72 72) u120 120),Z7690,Z603⟩,⟨(R Z1631 u24 24),Z5858,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R Z6611 u108 108),Z2700,Z2700⟩,⟨Z3639,Z7110,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),Z5053,(R Z7825 u108 108),(R u79 Z748 79)⟩,⟨Z1918,Z6066,Z1918,Z1918⟩,⟨(R u63 Z3024 63),(R Z6726 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3856,(R (R Z7233 u82 82) u108 108),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4361 u87 87),(R Z7418 u108 108),(R u36 Z154 36)⟩,⟨Z1273,(R (R Z5480 u38 38) u87 87),Z1273,Z1273⟩,⟨(R Z2238 u108 108),Z6244,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3247 63),Z6860,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4739 u72 72),(R Z7632 u122 122),(R u65 Z449 65)⟩,⟨(R u84 Z1440 84),(R Z5739 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2531 113),(R Z6516 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z6998,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),(R Z4910 u96 96),(R Z7718 u108 108),(R u79 Z645 79)⟩,⟨(R u36 Z1770 36),Z5954,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6644,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3684,Z7130,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z765 15),Z5121,(R Z7852 u122 122),(R u15 Z765 15)⟩,⟨Z1973,(R Z6103 u82 82),Z1973,Z1973⟩,⟨Z3071,(R Z6752 u82 82),Z3071,Z3071⟩,⟨Z3882,(R Z7249 u82 82),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u72 72),(R Z7276 u82 82),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R Z5162 u38 38) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z2035 36),Z6160,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3127 63),Z6809,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z244,Z4510,(R Z7469 u108 108),Z244⟩,⟨(R u26 Z1301 26),(R Z5600 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2342 u110 110),Z6338,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3269 63),Z6888,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4804 u38 38) u72 72) u87 87),(R Z7656 u110 110),(R u15 Z525 15)⟩,⟨Z1496,(R (R Z5804 u38 38) u120 120),Z1496,Z1496⟩,⟨(R (R Z2593 u82 82) u122 122),Z6560,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3540,(R Z7041 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z697,(R Z4988 u120 120),(R (R Z7762 u108 108) u122 122),Z697⟩,⟨(R u36 Z1828 36),Z5998,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2860,(R (R Z6686 u108 108) u122 122),Z2860,Z2860⟩,⟨Z3762,(R (R Z7183 u82 82) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R Z7306 u122 122),(R u1 Z41 1)⟩,⟨Z1038,(R Z5191 u120 120),Z1038,Z1038⟩,⟨Z2083,(R Z6195 u82 82),Z2083,Z2083⟩,⟨Z3182,(R Z6825 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z300,(R (R Z4610 u38 38) u120 120),Z7576,Z300⟩,⟨Z1356,Z5648,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z6914 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z583,(R (R Z4855 u72 72) u96 96),Z7675,Z583⟩,⟨(R u86 Z1546 86),Z5827,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2645,(R Z6588 u110 110),Z2645,Z2645⟩,⟨Z3596,Z7096,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5026 u38 38) u120 120),(R Z7798 u108 108),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),Z6023,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6712 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,(R Z7220 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4322 u87 87),(R Z7379 u110 110),(R u65 Z115 65)⟩,⟨Z1142,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1142,Z1142⟩,⟨Z2189,(R (R Z6219 u82 82) u110 110),Z2189,Z2189⟩,⟨(R (R Z3226 u110 110) u122 122),(R Z6843 u108 108),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R Z378 u24 24),Z4701,Z7609,(R Z378 u24 24)⟩,⟨(R u26 Z1397 26),Z5707,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2510 49),Z6483,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z6975,Z3420,Z3420⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4891 u72 72) u120 120),Z7698,(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5863 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3653,Z7115,Z3653,Z3653⟩⟩,⟨⟨(R u79 Z752 79),(R Z5090 u87 87),Z7830,(R u79 Z752 79)⟩,⟨Z1923,(R Z6083 u108 108),Z1923,Z1923⟩,⟨(R u63 Z3036 63),(R Z6730 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3862,(R (R Z7237 u82 82) u122 122),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4422,Z7424,(R u84 Z181 84)⟩,⟨(R Z1283 u90 90),(R Z5487 u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2248,(R Z6276 u108 108),Z2248,Z2248⟩,⟨(R u127 Z3251 127),(R Z6865 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4745 u72 72),(R Z7639 u110 110),(R u26 Z471 26)⟩,⟨Z1455,(R Z5743 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2538 113),(R Z6531 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z656 79),Z4920,(R (R Z7726 u108 108) u122 122),(R u79 Z656 79)⟩,⟨Z1809,Z5960,Z1809,Z1809⟩,⟨Z2787,(R Z6652 u122 122),Z2787,Z2787⟩,⟨Z3701,(R Z7151 u122 122),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z785 79),(R Z5127 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,Z6119,Z1977,Z1977⟩,⟨Z3087,(R Z6756 u82 82),Z3087,Z3087⟩,⟨Z3886,(R Z7254 u82 82),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u72 72),(R Z7280 u82 82),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5171,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2039,(R Z6172 u82 82),Z2039,Z2039⟩,⟨(R u63 Z3140 63),(R Z6813 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4530 u96 96),(R Z7480 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1305 26),(R Z5607 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2347,Z6404,Z2347,Z2347⟩,⟨(R u63 Z3273 63),Z6898,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4809 u72 72) u87 87),(R Z7662 u108 108),(R u79 Z544 79)⟩,⟨(R u26 Z1501 26),(R (R Z5808 u38 38) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2597 49),(R Z6567 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,(R (R Z7048 u82 82) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z709,Z5001,(R Z7768 u122 122),Z709⟩,⟨(R u36 Z1832 36),Z6007,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2883 u24 24),(R Z6691 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3767,(R Z7191 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,Z7336,(R u1 Z45 1)⟩,⟨(R u86 Z1058 86),(R Z5439 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2110 106),(R Z6200 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3189,Z6829,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z309 15),(R Z4619 u38 38),(R Z7584 u110 110),(R u15 Z309 15)⟩,⟨Z1369,(R (R Z5654 u38 38) u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6444,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,Z6925,Z3351,Z3351⟩⟩,⟨⟨Z588,(R (R Z4868 u38 38) u72 72),(R (R Z7681 u108 108) u122 122),Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5833,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2655 36),Z6594,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3616,(R Z7102 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z737 15),Z5034,(R (R Z7811 u108 108) u122 122),(R u15 Z737 15)⟩,⟨Z1897,(R Z6034 u82 82),Z1897,Z1897⟩,⟨(R u26 Z2969 26),Z6718,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3831,(R Z7225 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4334 u38 38) u87 87),(R Z7389 u108 108),(R u65 Z126 65)⟩,⟨(R u26 Z1236 26),(R (R Z5460 u87 87) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2205,(R Z6224 u82 82),Z2205,Z2205⟩,⟨(R u63 Z3232 63),Z6848,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4710 u120 120),(R (R Z7623 u108 108) u110 110),(R u1 Z415 1)⟩,⟨Z1404,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1404,Z1404⟩,⟨(R u49 Z2522 49),(R Z6492 u122 122),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,Z6979,Z3451,Z3451⟩⟩,⟨⟨(R Z617 u108 108),(R Z4899 u72 72),(R Z7707 u108 108),(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5868,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6628 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7119,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z757 79),(R Z5096 u87 87),(R Z7841 u122 122),(R u79 Z757 79)⟩,⟨Z1956,(R Z6088 u110 110),Z1956,Z1956⟩,⟨(R u127 Z3049 127),Z6736,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3868,(R Z7241 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4450,Z7432,(R u1 Z201 1)⟩,⟨(R u26 Z1289 26),(R Z5498 u87 87),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2252,Z6300,Z2252,Z2252⟩,⟨(R u127 Z3255 127),(R Z6873 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z486,(R Z4749 u72 72),Z7643,Z486⟩,⟨Z1467,(R (R Z5747 u96 96) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7019,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),(R Z4958 u87 87),(R Z7731 u122 122),(R u79 Z660 79)⟩,⟨(R Z1814 u100 100),Z5968,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2797 86),(R Z6660 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3733,(R Z7157 u122 122),Z3733,Z3733⟩⟩,⟨⟨Z811,Z5137,Z811,Z811⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨Z3094,(R (R Z6760 u82 82) u110 110),Z3094,Z3094⟩,⟨(R Z3931 u96 96),(R (R Z7260 u82 82) u108 108),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R (R Z7268 u82 82) u110 110),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5145 u96 96) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,(R Z6150 u108 108),Z2016,Z2016⟩,⟨(R Z3119 u122 122),Z6782,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4478 u38 38),(R Z7443 u122 122),(R u65 Z226 65)⟩,⟨(R u26 Z1294 26),(R (R Z5503 u87 87) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨(R u127 Z3261 127),(R Z6878 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4759 u38 38) u72 72),(R Z7648 u110 110),(R u106 Z500 106)⟩,⟨Z1473,(R Z5752 u96 96),Z1473,Z1473⟩,⟨(R u49 Z2548 49),Z6548,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R (R Z7030 u108 108) u122 122),Z3517,Z3517⟩⟩,⟨⟨Z688,(R Z4964 u87 87),(R Z7740 u122 122),Z688⟩,⟨(R u36 Z1821 36),Z5986,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2811 63),(R (R Z6675 u108 108) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3746,Z7170,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u72 72),(R (R (R Z7286 u82 82) u108 108) u122 122),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5182,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2050,(R Z6184 u82 82),Z2050,Z2050⟩,⟨(R u127 Z3162 127),Z6818,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z282,(R Z4546 u96 96),Z7567,Z282⟩,⟨(R u26 Z1310 26),(R Z5624 u38 38),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6412,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6907 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4834 u72 72),Z7667,(R u79 Z556 79)⟩,⟨Z1510,(R Z5813 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2621 113),Z6579,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,Z7069,Z3578,Z3578⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5009 u96 96) u120 120),(R (R Z7787 u108 108) u110 110),(R Z721 u110 110)⟩,⟨(R u36 Z1837 36),(R Z6014 u110 110),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2920 49),Z6702,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,(R (R Z7198 u82 82) u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4158,Z7351,(R u65 Z68 65)⟩,⟨(R u86 Z1111 86),(R Z5446 u87 87),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2121,(R Z6207 u82 82),Z2121,Z2121⟩,⟨Z3198,(R Z6834 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z344 79),Z4646,(R Z7593 u110 110),(R u79 Z344 79)⟩,⟨Z1388,(R Z5675 u38 38),Z1388,Z1388⟩,⟨Z2478,Z6460,Z2478,Z2478⟩,⟨Z3380,(R Z6966 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z594,(R (R Z4875 u38 38) u72 72),(R Z7686 u122 122),Z594⟩,⟨(R Z1628 u24 24),Z5855,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),Z6602,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3632,Z7107,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z745 79),Z5049,(R Z7822 u122 122),(R u79 Z745 79)⟩,⟨Z1906,Z6059,Z1906,Z1906⟩,⟨(R u26 Z2983 26),Z6723,(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3848,(R Z7230 u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z139,(R Z4354 u87 87),Z7411,Z139⟩,⟨(R u26 Z1245 26),(R (R Z5477 u38 38) u87 87),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2230,(R (R Z6231 u82 82) u122 122),Z2230,Z2230⟩,⟨(R u63 Z3241 63),Z6854,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u72 72),(R (R Z7629 u110 110) u122 122),(R u65 Z440 65)⟩,⟨(R u84 Z1428 84),(R Z5730 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2528 113),Z6506,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z6989,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z630 15),(R Z4906 u87 87),(R Z7714 u110 110),(R u15 Z630 15)⟩,⟨(R u106 Z1758 106),Z5915,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z6639 u110 110),Z2755,Z2755⟩,⟨Z3680,Z7125,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z762 15),(R Z5101 u87 87),(R (R Z7847 u108 108) u122 122),(R u15 Z762 15)⟩,⟨Z1969,(R Z6099 u122 122),Z1969,Z1969⟩,⟨(R u127 Z3061 127),(R Z6747 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3879,(R Z7246 u82 82),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u72 72),(R (R Z7273 u82 82) u108 108),(R u1 Z18 1)⟩,⟨Z917,(R Z5159 u38 38),Z917,Z917⟩,⟨Z2028,(R Z6156 u110 110),Z2028,Z2028⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6792 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z237 65),Z4498,(R Z7452 u122 122),(R u65 Z237 65)⟩,⟨(R u26 Z1298 26),(R (R Z5507 u87 87) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2318,Z6328,Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R Z6883 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4767 u72 72),Z7652,(R u15 Z518 15)⟩,⟨Z1490,(R Z5795 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R Z6556 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,(R Z7036 u122 122),Z3525,Z3525⟩⟩,⟨⟨Z692,Z4983,(R Z7753 u122 122),Z692⟩,⟨(R u36 Z1825 36),Z5994,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2846 127),(R Z6680 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7176 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R (R Z7291 u82 82) u122 122),(R u1 Z38 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5188,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6191 u82 82),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3166 127),Z6822,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4598 u38 38),(R Z7573 u108 108),(R u86 Z292 86)⟩,⟨Z1349,Z5642,Z1349,Z1349⟩,⟨Z2401,Z6423,Z2401,Z2401⟩,⟨Z3321,(R Z6911 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z579,(R (R (R Z4850 u38 38) u72 72) u96 96),Z7671,Z579⟩,⟨(R u26 Z1519 26),Z5823,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2632 113),(R Z6584 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,Z7079,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z727 15),(R Z5023 u38 38),(R Z7791 u110 110),(R u15 Z727 15)⟩,⟨(R u36 Z1843 36),Z6019,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2932 49),(R Z6707 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3816,(R Z7216 u82 82),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4182,(R Z7372 u108 108),(R u1 Z92 1)⟩,⟨(R u86 Z1122 86),(R (R Z5451 u87 87) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z6215 u82 82) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3203,(R Z6838 u122 122),Z3203,Z3203⟩⟩,⟨⟨Z375,Z4686,Z7602,Z375⟩,⟨Z1393,Z5694,Z1393,Z1393⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6474 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3397,Z6972,Z3397,Z3397⟩⟩,⟨⟨Z605,(R Z4881 u72 72),(R Z7692 u108 108),Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5859,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6612 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7111,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z749 79),(R Z5054 u120 120),(R (R Z7826 u108 108) u122 122),(R u79 Z749 79)⟩,⟨Z1919,Z6067,Z1919,Z1919⟩,⟨(R u63 Z3025 63),(R Z6727 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3858,(R (R Z7234 u82 82) u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4362 u87 87),Z7420,(R u36 Z159 36)⟩,⟨Z1274,(R Z5484 u87 87),Z1274,Z1274⟩,⟨(R Z2240 u108 108),Z6248,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3248 127),(R Z6862 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4740 u72 72) u96 96),Z7633,(R u65 Z452 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5740 u96 96) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6518 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z7000 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z646 79),(R Z4912 u38 38),(R (R Z7723 u108 108) u110 110),(R u79 Z646 79)⟩,⟨(R u36 Z1771 36),Z5955,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6647,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3686,(R Z7136 u122 122),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z766 15),Z5123,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1974 u110 110),(R Z6104 u82 82),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3082,(R Z6753 u82 82),Z3082,Z3082⟩,⟨Z3883,(R Z7250 u82 82),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4006 u72 72) u96 96),(R (R Z7277 u82 82) u122 122),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),(R Z5163 u38 38),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u36 Z2036 36),Z6163,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3128 63),Z6810,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z247,(R (R Z4518 u38 38) u96 96),Z7471,Z247⟩,⟨(R u26 Z1302 26),(R Z5604 u96 96),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2343 u110 110),Z6344,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3270 63),Z6889,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4805 u72 72) u87 87),Z7657,(R u15 Z531 15)⟩,⟨Z1497,(R Z5805 u38 38),Z1497,Z1497⟩,⟨Z2594,Z6562,Z2594,Z2594⟩,⟨Z3542,(R Z7042 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z702,Z4989,(R (R Z7765 u110 110) u122 122),Z702⟩,⟨(R u36 Z1829 36),Z5999,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2871,(R (R Z6687 u108 108) u122 122),Z2871,Z2871⟩,⟨Z3763,(R (R Z7187 u82 82) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4118,Z7320,(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z5192,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2104 u42 42),(R Z6196 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3183,Z6826,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z302 15),(R Z4614 u38 38),(R Z7577 u122 122),(R u15 Z302 15)⟩,⟨Z1361,Z5649,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6435 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z6915 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z585,(R (R (R Z4856 u72 72) u96 96) u120 120),(R (R Z7678 u108 108) u110 110),Z585⟩,⟨(R (R Z1549 u90 90) u96 96),Z5828,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2647,Z6590,Z2647,Z2647⟩,⟨Z3613,Z7098,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z734 15),(R Z5027 u38 38),(R Z7802 u122 122),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),(R Z6026 u122 122),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),Z6713,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,(R (R Z7222 u82 82) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4325 u87 87) u96 96),Z7380,(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R (R Z5456 u87 87) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R (R Z6220 u82 82) u110 110),Z2191,Z2191⟩,⟨(R Z3227 u110 110),Z6845,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z379 u24 24),Z4702,(R Z7611 u122 122),(R Z379 u24 24)⟩,⟨(R u26 Z1398 26),(R (R Z5719 u38 38) u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2514 49),Z6484,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z6976,Z3432,Z3432⟩⟩,⟨⟨(R Z614 u108 108),(R Z4894 u72 72),(R Z7700 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5864,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),Z6620,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3654,Z7116,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5091 u87 87) u96 96),(R Z7831 u122 122),(R u79 Z753 79)⟩,⟨Z1951,(R Z6084 u108 108),Z1951,Z1951⟩,⟨(R u63 Z3037 63),(R Z6731 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3863,(R Z7238 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4426 u96 96),Z7426,(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1285 u90 90),(R Z5495 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2249,(R Z6290 u122 122),Z2249,Z2249⟩,⟨(R u127 Z3252 127),Z6866,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4746 u72 72),Z7640,(R u26 Z473 26)⟩,⟨Z1456,(R (R Z5744 u96 96) u120 120),Z1456,Z1456⟩,⟨(R u113 Z2540 113),(R Z6532 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7015 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z657 79),(R Z4954 u87 87),(R Z7727 u110 110),(R u79 Z657 79)⟩,⟨Z1810,(R Z5962 u82 82),Z1810,Z1810⟩,⟨(R u86 Z2788 86),(R Z6655 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3703,(R Z7153 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z788 79),(R Z5129 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,Z6122,Z1978,Z1978⟩,⟨Z3091,(R Z6757 u82 82),Z3091,Z3091⟩,⟨(R Z3895 u72 72),(R Z7255 u82 82),(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u72 72),(R (R Z7282 u82 82) u122 122),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5178,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2040,(R Z6174 u82 82),Z2040,Z2040⟩,⟨(R u127 Z3151 127),(R Z6814 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4534 u96 96),(R (R Z7482 u108 108) u122 122),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1306 26),(R Z5619 u38 38),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2351,Z6407,Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R Z6900 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7663 u110 110),(R u79 Z545 79)⟩,⟨Z1503,(R Z5809 u38 38),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z6568 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R (R Z7049 u82 82) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z714,(R (R Z5003 u38 38) u96 96),Z7773,Z714⟩,⟨(R u36 Z1833 36),Z6008,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2884 u24 24),(R Z6692 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3769,(R Z7192 u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u96 96),(R Z7338 u108 108),(R u65 Z62 65)⟩,⟨(R Z1075 u87 87),(R (R Z5440 u87 87) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2112 106),(R Z6202 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3194,Z6830,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z314 15),Z4630,Z7585,(R u15 Z314 15)⟩,⟨Z1370,(R Z5659 u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6446 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z6927 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z589,(R (R Z4870 u38 38) u72 72),(R Z7682 u110 110),Z589⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5834,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2659 36),Z6595,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3617,(R Z7103 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z741 15),Z5043,Z7815,(R u15 Z741 15)⟩,⟨Z1899,(R Z6035 u82 82),Z1899,Z1899⟩,⟨(R u26 Z2972 26),Z6719,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3832,(R (R Z7226 u82 82) u122 122),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4338 u87 87),(R Z7390 u108 108),(R u65 Z127 65)⟩,⟨(R u26 Z1238 26),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2211,(R Z6226 u82 82),Z2211,Z2211⟩,⟨(R u63 Z3233 63),Z6849,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4714,(R Z7624 u108 108),(R u1 Z423 1)⟩,⟨(R u26 Z1406 26),(R (R Z5723 u38 38) u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2524 49),Z6494,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z6980,Z3452,Z3452⟩⟩,⟨⟨Z618,(R Z4900 u72 72),(R Z7708 u110 110),Z618⟩,⟨Z1712,(R Z5869 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6631,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7120,Z3665,Z3665⟩⟩,⟨⟨Z758,(R Z5097 u87 87),(R (R Z7843 u108 108) u110 110),Z758⟩,⟨Z1957,Z6090,Z1957,Z1957⟩,⟨(R u127 Z3050 127),Z6737,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3873,(R Z7242 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4458 u120 120),(R Z7433 u122 122),(R u1 Z211 1)⟩,⟨(R u26 Z1290 26),(R Z5499 u87 87),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u36 Z2259 36),Z6307,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3256 127),(R (R Z6874 u108 108) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4750 u72 72),Z7644,(R u106 Z489 106)⟩,⟨Z1468,(R Z5748 u96 96),Z1468,Z1468⟩,⟨(R u49 Z2544 49),Z6539,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z7021 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z669,(R Z4960 u87 87),(R Z7732 u122 122),Z669⟩,⟨(R Z1815 u100 100),Z5970,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2798 86),Z6663,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3735,(R Z7165 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5139 u38 38) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2007,Z6135,Z2007,Z2007⟩,⟨Z3095,(R Z6761 u82 82),Z3095,Z3095⟩,⟨(R Z3939 u38 38),(R Z7262 u82 82),(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3973 u72 72),(R Z7269 u82 82),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2024,(R Z6151 u108 108),Z2024,Z2024⟩,⟨(R (R Z3120 u108 108) u122 122),Z6783,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z227 65),Z4482,Z7446,(R u65 Z227 65)⟩,⟨(R u26 Z1295 26),(R Z5504 u87 87),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2300,Z6316,Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R (R Z6880 u110 110) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4763 u72 72),Z7649,(R u106 Z503 106)⟩,⟨Z1478,(R Z5791 u38 38),Z1478,Z1478⟩,⟨(R u49 Z2549 49),(R Z6551 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,(R Z7031 u110 110),Z3519,Z3519⟩⟩,⟨⟨Z689,(R Z4965 u87 87),(R Z7749 u108 108),Z689⟩,⟨(R u36 Z1822 36),Z5990,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2814 63),(R (R Z6676 u108 108) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3747,(R Z7171 u122 122),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z35,(R Z4062 u87 87),(R (R Z7287 u82 82) u110 110),Z35⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5184 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2058,(R Z6186 u82 82),Z2058,Z2058⟩,⟨(R u127 Z3163 127),Z6819,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4547 u96 96),Z7568,(R u86 Z283 86)⟩,⟨(R u26 Z1311 26),Z5630,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6414,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3317,(R Z6908 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),(R Z4836 u72 72),(R Z7668 u108 108),(R u79 Z557 79)⟩,⟨(R u26 Z1512 26),(R (R Z5814 u38 38) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2622 113),Z6580,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,Z7070,Z3579,Z3579⟩⟩,⟨⟨(R Z722 u110 110),(R Z5010 u96 96),(R Z7788 u108 108),(R Z722 u110 110)⟩,⟨(R u36 Z1838 36),(R Z6015 u110 110),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2921 49),Z6703,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,(R Z7199 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4170,(R Z7352 u122 122),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5448 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2135,(R Z6208 u82 82),Z2135,Z2135⟩,⟨Z3199,(R Z6835 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4674,(R Z7596 u122 122),(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,(R Z5676 u38 38),Z1389,Z1389⟩,⟨Z2479,Z6464,Z2479,Z2479⟩,⟨Z3392,Z6968,Z3392,Z3392⟩⟩,⟨⟨Z599,(R Z4877 u72 72),(R Z7687 u122 122),Z599⟩,⟨Z1629,Z5856,Z1629,Z1629⟩,⟨(R u84 Z2688 84),Z6604,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3635,Z7108,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z746 79),(R Z5051 u120 120),(R (R Z7823 u108 108) u110 110),(R u79 Z746 79)⟩,⟨Z1911,Z6062,Z1911,Z1911⟩,⟨(R Z2986 u42 42),Z6724,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3849,(R Z7231 u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z141,(R Z4355 u87 87),Z7412,Z141⟩,⟨Z1247,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1247,Z1247⟩,⟨(R Z2236 u108 108),(R (R Z6232 u82 82) u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3242 63),(R Z6855 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4736 u72 72) u87 87),Z7630,(R u65 Z441 65)⟩,⟨(R u84 Z1429 84),(R Z5731 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2529 113),Z6507,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,Z6994,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z632 15),Z4908,Z7715,(R u15 Z632 15)⟩,⟨(R Z1761 u100 100),(R Z5934 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2764,(R Z6640 u110 110),Z2764,Z2764⟩,⟨Z3682,Z7126,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z763 15),(R Z5116 u96 96),(R (R Z7848 u108 108) u122 122),(R u15 Z763 15)⟩,⟨(R Z1971 u110 110),(R Z6100 u122 122),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 Z3062 127),(R Z6749 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3880,(R (R Z7247 u82 82) u122 122),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3990 u72 72) u87 87),(R (R Z7274 u82 82) u110 110),(R u65 Z19 65)⟩,⟨Z934,(R Z5160 u38 38),Z934,Z934⟩,⟨Z2029,Z6158,Z2029,Z2029⟩,⟨Z3124,Z6806,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z238 65),(R Z4502 u120 120),(R Z7463 u108 108),(R u65 Z238 65)⟩,⟨(R u26 Z1299 26),(R Z5508 u87 87),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2319,(R Z6335 u110 110),Z2319,Z2319⟩,⟨(R u63 Z3267 63),(R Z6884 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4801 u72 72) u87 87),Z7653,(R u15 Z519 15)⟩,⟨Z1494,(R Z5802 u38 38),Z1494,Z1494⟩,⟨(R u113 Z2570 113),Z6558,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R Z7038 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z694,Z4985,(R Z7760 u108 108),Z694⟩,⟨(R u36 Z1826 36),Z5995,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2849 127),(R Z6683 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,(R Z7177 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R (R Z7292 u82 82) u122 122),(R u1 Z39 1)⟩,⟨Z1023,Z5189,Z1023,Z1023⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R Z6192 u82 82),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨Z3175,Z6823,Z3175,Z3175⟩⟩,⟨⟨(R u86 Z293 86),(R Z4602 u38 38),(R Z7574 u110 110),(R u86 Z293 86)⟩,⟨Z1350,Z5643,Z1350,Z1350⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6424,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R (R Z6912 u82 82) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z580,(R (R Z4851 u72 72) u96 96),(R Z7672 u122 122),Z580⟩,⟨(R u86 Z1534 86),Z5824,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),(R Z6586 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3594,(R Z7081 u122 122),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z728 15),(R Z5024 u38 38),(R Z7795 u122 122),(R u15 Z728 15)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z6708 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3817,(R Z7217 u82 82),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4186,Z7377,(R u1 Z102 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5452 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6216 u82 82) u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3224 u110 110) u122 122),Z6839,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R Z376 u24 24),Z4694,(R Z7604 u122 122),(R Z376 u24 24)⟩,⟨Z1394,Z5704,Z1394,Z1394⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6476 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3399,Z6973,Z3399,Z3399⟩⟩,⟨⟨Z608,(R Z4882 u72 72),Z7694,Z608⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5860 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6615 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7113 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z750 79),(R Z5055 u120 120),(R Z7827 u110 110),(R u79 Z750 79)⟩,⟨Z1920,Z6071,Z1920,Z1920⟩,⟨(R u63 Z3030 63),Z6728,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3860,(R Z7235 u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4363 u87 87),(R Z7422 u122 122),(R Z162 u20 20)⟩,⟨Z1277,(R (R Z5485 u87 87) u120 120),Z1277,Z1277⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨(R u127 Z3249 127),Z6863,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z459,(R (R Z4742 u38 38) u72 72),Z7636,Z459⟩,⟨Z1447,(R Z5741 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z6519 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z7002,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z647 79),Z4917,(R Z7724 u108 108),(R u79 Z647 79)⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6650 u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3688,(R Z7144 u122 122),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z767 15),Z5125,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1975 u110 110),Z6106,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3085,(R Z6754 u82 82),Z3085,Z3085⟩,⟨Z3884,(R (R Z7252 u82 82) u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u38 38) u72 72),(R (R Z7278 u82 82) u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R Z5164 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z2037 36),(R Z6166 u122 122),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3137 63),Z6811,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z249,(R (R Z4520 u38 38) u96 96),(R Z7473 u122 122),Z249⟩,⟨(R u26 Z1303 26),(R (R Z5605 u96 96) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2344 u110 110),(R Z6347 u122 122),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3271 63),Z6890,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4807 u72 72) u87 87),Z7658,(R u79 Z539 79)⟩,⟨Z1499,(R Z5806 u38 38),Z1499,Z1499⟩,⟨(R u49 Z2595 49),Z6563,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3543,(R Z7044 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z703,(R Z4991 u96 96),Z7766,Z703⟩,⟨(R u36 Z1830 36),Z6000,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2880,(R (R Z6688 u108 108) u122 122),Z2880,Z2880⟩,⟨Z3764,(R Z7189 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u87 87),Z7321,(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),(R (R Z5432 u87 87) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),(R Z6198 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3185,Z6827,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z305 15),(R Z4617 u38 38),Z7581,(R u15 Z305 15)⟩,⟨Z1362,(R Z5650 u120 120),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6438,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,(R (R Z6916 u82 82) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z586,(R (R Z4857 u72 72) u96 96),(R Z7679 u108 108),Z586⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5830,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6591,Z2652,Z2652⟩,⟨Z3614,Z7099,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z735 15),(R Z5028 u38 38),(R (R Z7808 u108 108) u110 110),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),(R Z6027 u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R Z6714 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R (R Z7223 u82 82) u110 110),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4326 u87 87) u96 96),Z7381,(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R Z5458 u87 87) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,(R Z6222 u82 82),Z2193,Z2193⟩,⟨(R (R Z3228 u110 110) u122 122),Z6846,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨Z406,Z4704,(R Z7613 u108 108),Z406⟩,⟨Z1400,(R (R Z5720 u38 38) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6487,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R Z6977 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z615 u108 108),(R Z4897 u72 72),Z7702,(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6623,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3656,(R Z7117 u122 122),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5093 u38 38) u87 87),(R Z7832 u122 122),(R u79 Z754 79)⟩,⟨Z1953,(R Z6086 u110 110),Z1953,Z1953⟩,⟨Z3042,Z6733,Z3042,Z3042⟩,⟨Z3864,(R Z7239 u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R Z4434 u38 38),(R Z7429 u108 108),Z194⟩,⟨(R Z1286 u90 90),(R (R Z5496 u87 87) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2250 36),(R Z6291 u122 122),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3253 127),Z6867,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4747 u72 72),Z7641,(R u26 Z476 26)⟩,⟨Z1464,(R Z5745 u96 96),Z1464,Z1464⟩,⟨Z2541,Z6534,Z2541,Z2541⟩,⟨Z3495,(R Z7017 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4955 u87 87) u96 96),(R (R Z7729 u110 110) u122 122),(R u79 Z658 79)⟩,⟨(R Z1812 u100 100),(R Z5963 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2789 86),(R Z6656 u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3716,(R Z7154 u110 110),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z791 79),(R Z5135 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2001,Z6130,Z2001,Z2001⟩,⟨Z3092,(R Z6758 u82 82),Z3092,Z3092⟩,⟨Z3903,(R (R Z7256 u82 82) u122 122),Z3903,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4034 u72 72),(R (R (R Z7283 u82 82) u108 108) u110 110),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5179,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u36 Z2047 36),(R Z6175 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3152 127),Z6815,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4538 u96 96),Z7486,(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1307 26),(R Z5620 u38 38),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,Z6408,Z2352,Z2352⟩,⟨(R u127 Z3291 127),(R Z6904 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4811 u72 72) u87 87),Z7664,(R u79 Z550 79)⟩,⟨Z1504,(R Z5810 u38 38),Z1504,Z1504⟩,⟨(R u49 Z2608 49),Z6570,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3572,(R Z7050 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z718,(R Z5004 u96 96),(R Z7777 u108 108),Z718⟩,⟨(R u36 Z1834 36),(R Z6010 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2885 u24 24),(R Z6695 u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3771,(R Z7194 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4153 u38 38),Z7341,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5441 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2113 106),(R Z6203 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3195,Z6831,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z317 15),Z4634,Z7586,(R u15 Z317 15)⟩,⟨Z1371,(R (R Z5660 u96 96) u120 120),Z1371,Z1371⟩,⟨Z2454,(R Z6448 u122 122),Z2454,Z2454⟩,⟨Z3372,(R Z6931 u122 122),Z3372,Z3372⟩⟩,⟨⟨Z590,(R (R Z4871 u38 38) u72 72),(R Z7683 u110 110),Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5835 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2661 36),Z6596,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3618,Z7104,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z742 79),(R Z5044 u120 120),(R Z7816 u122 122),(R u79 Z742 79)⟩,⟨Z1900,(R Z6036 u82 82),Z1900,Z1900⟩,⟨Z2976,Z6720,Z2976,Z2976⟩,⟨Z3842,(R Z7227 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4346 u87 87),(R (R Z7391 u108 108) u122 122),(R u65 Z128 65)⟩,⟨(R u26 Z1239 26),(R (R Z5462 u87 87) u96 96),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2212,(R Z6227 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3234 63),(R Z6851 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4722 u120 120),(R Z7625 u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1407 26),(R (R Z5724 u38 38) u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2525 113),Z6495,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,(R Z6981 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4901 u72 72) u120 120),Z7709,(R u15 Z619 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5870 u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6632,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,Z7121,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z759 15),(R Z5098 u87 87),(R (R Z7844 u108 108) u110 110),(R u15 Z759 15)⟩,⟨Z1962,Z6091,Z1962,Z1962⟩,⟨(R u127 Z3051 127),Z6741,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3874,(R (R Z7243 u82 82) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4462,Z7437,(R u1 Z213 1)⟩,⟨(R u26 Z1291 26),(R (R Z5500 u87 87) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u36 Z2260 36),Z6310,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3257 127),(R Z6875 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4753 u72 72) u87 87),Z7645,(R u106 Z492 106)⟩,⟨Z1469,(R Z5749 u96 96),Z1469,Z1469⟩,⟨(R u49 Z2545 49),Z6540,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,(R Z7026 u122 122),Z3501,Z3501⟩⟩,⟨⟨Z671,(R Z4961 u87 87),Z7734,Z671⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R u86 Z2799 86),Z6664,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3739,(R (R Z7166 u108 108) u122 122),Z3739,Z3739⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5142 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2009,Z6136,Z2009,Z2009⟩,⟨Z3096,(R Z6762 u82 82),Z3096,Z3096⟩,⟨Z3943,(R (R Z7264 u82 82) u122 122),Z3943,Z3943⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29976 ok29976)
