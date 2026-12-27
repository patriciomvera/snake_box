import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s36390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 6936741460621285212172) (lf 57349)) (node (lf 6509830173) (lf 1008923977362178134) (lf 8707854102468317904964) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1116998268757737516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 12818104356) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3539321) (lf 7231925398996240449556) (lf 10403029131)) (node (lf 1433647) (lf 1116971880478572560) (lf 1433647) (lf 1433647)) (node (lf 958547) (lf 1008919572671742004) (lf 958547) (lf 958547)) (node (lf 7986896951) (lf 990896933328093234) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 1116982327987077144) (lf 1098981670956531748) (lf 14161240211)) (node (lf 1581209) (lf 8855274908481676066840) (lf 1581209) (lf 1581209)) (node (lf 8191345281055680184474) (lf 9298122893429356281928) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 1062972121699680338) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 138549404860468) (lf 882798992432857130) (lf 14698373275)) (node (lf 516143) (lf 9297996768450533867548) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 134153237331976) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 882803388063301640) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7748479264659274694668) (lf 1597579)) (node (lf 8265006124671490523280) (lf 1135030264486920288) (lf 9003074072938827055186) (lf 8265006124671490523280)) (node (lf 1810573) (lf 1080983764853276716) (lf 1810573) (lf 1810573)) (node (lf 62129856946281) (lf 12818645028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 89620667195420) (lf 8707745989688981749780) (lf 9887580933094851559428)) (node (lf 16174817425) (lf 8265069165716397735952) (lf 16174817425) (lf 16174817425)) (node (lf 7852498965) (lf 7600923349557583544374) (lf 7852498965) (lf 7852498965)) (node (lf 13872528070710259515496) (lf 1062954528037240892) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 702645114753925252) (lf 1008895937198424092) (lf 1098999263142838308) (lf 702645114753925252)) (node (lf 138001394393259) (lf 7896134288639582126104) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 9150593980134220103758) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 1099008059235991647) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 981886984287633466) (lf 7305793456577180106802) (lf 86322065875085)) (node (lf 581699) (lf 7896134290838605381660) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1004410478438940684) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 909834881834975240) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 8707854071681992327180) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 8043465042451602014224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 9298023799943902789678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 115461539381286) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 900827137522073616) (lf 97859890626596) (lf 5301985295)) (node (lf 1089971177395601554) (lf 8264843990133075312664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 991319) (lf 8265105217603160948794) (lf 991319) (lf 991319)) (node (lf 16980598971) (lf 122608700686404) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 109964249595948) (lf 945859281344233510) (lf 14429659287)) (node (lf 33539064504365) (lf 9150666008041444212760) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 9298276029010826690656) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 801722100888010760) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939732) (lf 1080969474624847936) (lf 7453367414664683094076) (lf 8117414157133615939732)) (node (lf 98530627489893313900199942) (lf 95661001654316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 129749620686856) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133315338245) (lf 3342697) (lf 1098959680723779604) (lf 40133315338245)) (node (lf 1053937981793255562) (lf 1080943082922672144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079569) (lf 900825483422728244) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867061) (lf 1004418177033715754) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187983) (lf 89620398637080) (lf 93465468026916) (lf 1187983)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 8265123235300205346880) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672121417788) (lf 990902975072010314) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 1080959579020197934) (lf 134148204068902) (lf 1269787)) (node (lf 95509714830349899919687724) (lf 783712100559470620) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876163) (lf 105015977410568) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 120952453365768) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 1117002666804314179) (lf 8707854098070271393852) (lf 1319055)) (node (lf 7047028807) (lf 138546787024940) (lf 7047028807) (lf 7047028807)) (node (lf 62129722662957) (lf 891794096455729172) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424565) (lf 846753699786424332) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 765688909446594572) (lf 90119)) (node (lf 4362346513) (lf 1117010368419266646) (lf 9003074065242245660740) (lf 4362346513)) (node (lf 129207314800843) (lf 981894675969933356) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 105015977410596) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3391869) (lf 9002812830075578630164) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 8264979093723850162192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241804309) (lf 1080981565829988404) (lf 6241804309) (lf 6241804309)) (node (lf 16712130775) (lf 1062972119552196658) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465171) (lf 89620667007004) (lf 990899676335603748) (lf 29139004465171)) (node (lf 136352328237208) (lf 7600923333064909127704) (lf 136352328237208) (lf 136352328237208)) (node (lf 1810525) (lf 9298140907827865796680) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 122610311299164) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025421) (lf 900827140072210486) (lf 8707755008982864412714) (lf 33537051025421)) (node (lf 1564847) (lf 8043645193033766928412) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1004384090159480844) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 990889780730806280) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3293515) (lf 9002857861673805905932) (lf 1089541)) (node (lf 352291) (lf 1135043456478969976) (lf 352291) (lf 352291)) (node (lf 15906414733) (lf 1117024657037197356) (lf 15906414733) (lf 15906414733)) (node (lf 1657395039200723052) (lf 134153237332004) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537246859) (lf 123156241842243) (lf 9002902902068126203924) (lf 10537246859)) (node (lf 30240126951443) (lf 8265123208911926280208) (lf 30240126951443) (lf 30240126951443)) (node (lf 7986667591) (lf 9298059833138968330294) (lf 7986667591) (lf 7986667591)) (node (lf 2056315) (lf 891820484734795844) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 1116999920441557020) (lf 846770192460890150) (lf 85771907383428)) (node (lf 138001260109979) (lf 9150512885654113337368) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 9150566962934502342742) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 765688905285599240) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 1135009371618508858) (lf 9002893911361545863218) (lf 121508719730843)) (node (lf 1630403) (lf 8855401011470265925660) (lf 1630403) (lf 1630403)) (node (lf 135255904018630) (lf 945860934504169484) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440927) (lf 1062957271447273480) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 9003074034455920082956) (lf 1006706695)) (node (lf 1400875) (lf 9297843639466133225488) (lf 1400875) (lf 1400875)) (node (lf 1695889) (lf 9298059828740921819182) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 12818645030) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 1008885487810928656) (lf 115454224154660) (lf 13892706443)) (node (lf 33538661834773) (lf 783709901133545496) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272537) (lf 7896107289032050409536) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 1098986074036666436) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 119857706909740) (lf 891820483057057830) (lf 14429642887)) (node (lf 68723570860077) (lf 85765396987932) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 122610311200831) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 909808493555515400) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 1135012670153392192) (lf 8707746011679214305340) (lf 270363)) (node (lf 127008023060679) (lf 900815587817930796) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 122605478903828) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 666609713215078412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143286557491204) (lf 3309933) (lf 882786895388786708) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 7084333429808762830864) (lf 24741897609229) (lf 24741897609229)) (node (lf 7718264915) (lf 1008911876090232884) (lf 7718264915) (lf 7718264915)) (node (lf 139104933028069) (lf 122606955855914) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 878307490654584856) (lf 882803388063301668) (lf 1204243)) (node (lf 11437512784544503578646) (lf 9150368770466037219352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398278219) (lf 9298167925027583557696) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 122609103339594) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 102265520603188) (lf 8117369126630537445418) (lf 3959644179)) (node (lf 139100906021021) (lf 837755296490618908) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 122608700391432) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 97859890626568) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 1135017065582231619) (lf 9003074060844199149628) (lf 1269903)) (node (lf 4899512329) (lf 900822184887795756) (lf 4899512329) (lf 4899512329)) (node (lf 13429734148749317144620) (lf 1004418175557320724) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473719) (lf 990868890009763852) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7231925394598193938444) (lf 1204357)) (node (lf 10805813393) (lf 1080983768276009050) (lf 990902975675990090) (lf 10805813393)) (node (lf 1941707) (lf 1135017065582231596) (lf 1941707) (lf 1941707)) (node (lf 16175194287) (lf 122608700391460) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 846758100785922068) (lf 7453250302387237781643)) (node (lf 16040452239) (lf 9150449830861283524624) (lf 16040452239) (lf 16040452239)) (node (lf 761925) (lf 1135026961187029044) (lf 761925) (lf 761925)) (node (lf 16577781975) (lf 1004410481660166204) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 837759151358033948) (lf 108858631045156) (lf 1946361877)) (node (lf 67623924949035) (lf 9150449835259330035736) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 9150666034429723279432) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 1098999263142862940) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 1008906383028650038) (lf 1062942977796407338) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 9298023790048298139676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 122604942049292) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 882808885621522440) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 8707745985290935238668) (lf 4630585349)) (node (lf 29140078338053) (lf 6420151563962208682000) (lf 29140078338053) (lf 29140078338053)) (node (lf 12322920488879339913230) (lf 900815587817979950) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 105015306240038) (lf 1974511) (lf 1974511))) (node (node (lf 702640716170477700) (lf 89619861700624) (lf 945837292588253204) (lf 702640716170477700)) (node (lf 32439284424723) (lf 9298167898639304491024) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 8043645209526441345082) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 945863686705791044) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 4496719916) (lf 846774590507466790) (lf 1677910023)) (node (lf 9224227824150620029082) (lf 9150548914451132366872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 891789696731021320) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 927848738507571264) (lf 9002920932959310135346) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 9150566931048665137180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 990868890211549196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 1062958370958917640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 846758097832935444) (lf 2617368583)) (node (lf 90067113590792198824411146) (lf 7379400270195359711248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843401) (lf 837769590141796404) (lf 1843401) (lf 1843401)) (node (lf 16846315699) (lf 134153237332006) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 134148203528228) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 927825091356885016) (lf 64324987412501) (lf 64324987412501)) (node (lf 794697) (lf 9150485886046581620800) (lf 794697) (lf 794697)) (node (lf 68727732019293) (lf 990900776048754758) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13745439023113) (lf 136352529055788) (lf 107759119400998) (lf 13745439023113)) (node (lf 68723839311925) (lf 900805692213264412) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 81370235961352) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 1098959680723648520) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 963880284506996808) (lf 891816087292264508) (lf 221199)) (node (lf 7896134315035445444742) (lf 100059182432300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 1004396185324437524) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 7231790286609372577804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 81370840088596) (lf 1812045835)) (node (lf 59926403964941) (lf 837748699420852240) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092909203) (lf 927851479636181044) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355885498596) (lf 860290894866645042) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570453523) (lf 927848735823216664) (lf 97863514603556) (lf 5570453523)) (node (lf 16577388695) (lf 981868287690702872) (lf 16577388695) (lf 16577388695)) (node (lf 104576584825608357357895706) (lf 8043708267617806041160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 1098989372571549770) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 109955995164724) (lf 7453331375972059414570) (lf 10537361555)) (node (lf 1135012671898730652) (lf 981870486713958428) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 120959097602056) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 846770192460890120) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 1008919577168183374) (lf 9002902928456405270596) (lf 1564823)) (node (lf 13490503876) (lf 1116994970222805036) (lf 13490503876) (lf 13490503876)) (node (lf 139104396091627) (lf 105013293416468) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 765688905285812236) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 8707664920497642422284) (lf 1204359)) (node (lf 15100813465) (lf 1080987068958376032) (lf 9003074068540780544074) (lf 15100813465)) (node (lf 1810629) (lf 1008923970718318636) (lf 1810629) (lf 1810629)) (node (lf 16040911023) (lf 122609640030244) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 3473791) (lf 7453367392674450538516) (lf 15944059559941)) (node (lf 1974447) (lf 8265042144118633463824) (lf 1974447) (lf 1974447)) (node (lf 565269) (lf 1117024657037197364) (lf 565269) (lf 565269)) (node (lf 2039929) (lf 1004423675799896124) (lf 2039929) (lf 2039929))) (node (node (lf 3556941829) (lf 900827138327379996) (lf 115455700910116) (lf 3556941829)) (node (lf 103916399648939) (lf 8265042148516679974936) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 8265105228598277226574) (lf 6510321693) (lf 6510321693)) (node (lf 909407) (lf 134153237332072) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 864793393975787578) (lf 8117414167024857743410) (lf 85837127663781805736280084)) (node (lf 1581217) (lf 8265042150715703230492) (lf 1581217) (lf 1581217)) (node (lf 7449944167) (lf 860290892316508172) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 103361072824328) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 909804097522712588) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 7084234350616960499728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165199) (lf 7379562416274619760686) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 107758515421222) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 1062930883168501780) (lf 3154255887)) (node (lf 102816619585683) (lf 702645108243398680) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 8855337977568157040698) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 990899676537126980) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 102259078152236) (lf 1062947375842476070) (lf 5838921751)) (node (lf 35738222026805) (lf 9298140881439586730008) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 9298239996915272777818) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 1098955282677071880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730837) (lf 1008911876090232867) (lf 1062947375842918450) (lf 121508719730837)) (node (lf 1630279) (lf 9298167905236374257692) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 122604942589964) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 1098993765584617480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 945837291111481364) (lf 13355901063)) (node (lf 102816082649227) (lf 864770297587662864) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843345) (lf 900822184887795764) (lf 1843345) (lf 1843345)) (node (lf 8389566579) (lf 882810541734133802) (lf 8389566579) (lf 8389566579))) (node (node (lf 1224996691971784716) (lf 89620398571544) (lf 891806189405683748) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 1080947480969183256) (lf 64324987297813) (lf 64324987297813)) (node (lf 598041) (lf 9298086860234290741312) (lf 598041) (lf 598041)) (node (lf 68726792364093) (lf 945866985240674378) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330320810210796666888) (lf 900815593925050414) (lf 1062960569982205990) (lf 10330320810210796666888)) (node (lf 33538661785629) (lf 1008892084880769052) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 12818104328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 103358119837704) (lf 17249018097) (lf 17249018097))) (node (node (lf 778255) (lf 1008916274136809539) (lf 9002920938456868274236) (lf 778255)) (node (lf 1646665) (lf 113254932578348) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 1004406080929234964) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 9002677717688710758412) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2885902347) (lf 3539313) (lf 7231889370199221420052) (lf 2885902347)) (node (lf 59927477723149) (lf 963849490866274320) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970752647314) (lf 1080973869248479284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147507) (lf 882803389875388466) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 1008895936929988632) (lf 945859281344233508) (lf 14161191059)) (node (lf 16711688375) (lf 1134990677303001112) (lf 16711688375) (lf 16711688375)) (node (lf 138003407855819) (lf 8043744296414825070664) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 1004423677276291154) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 123156241842228) (lf 8707709972986590625834) (lf 12550627475)) (node (lf 1564735) (lf 1134992876326256668) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6980100104) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 93465468026888) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1117005970372755534) (lf 945863680867319876) (lf 1318945)) (node (lf 12175328519692063694914) (lf 963875879145439276) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 1062930883168428052) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 909804095509151756) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 7231889365801174908940) (lf 90117)) (node (lf 2214797329) (lf 1080981569252753494) (lf 9003002007648207601732) (lf 2214797329)) (node (lf 14698537163) (lf 1135012667535654956) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 105014769303588) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3187075) (lf 7305712375291212873748) (lf 11476770955)) (node (lf 25841409253391) (lf 1134986279256490000) (lf 25841409253391) (lf 25841409253391)) (node (lf 679957) (lf 1117005965339246644) (lf 679957) (lf 679957)) (node (lf 7986667575) (lf 1004423675128807474) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 891820483057057828) (lf 14161436819)) (node (lf 2040001) (lf 9150422813661565763608) (lf 2040001) (lf 2040001)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 1098993765584724050) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 138551552344116) (lf 8707746001783609655338) (lf 8043618171440365453450)) (node (lf 1581247) (lf 7379562406379015110684) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 134148203995144) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 891810587452260360) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3162443) (lf 8117414146134136815628) (lf 1335443)) (node (lf 1335331) (lf 1117024659922944112) (lf 1062970465587101788) (lf 1335331)) (node (lf 1941645) (lf 1080987063388209196) (lf 1941645) (lf 1941645)) (node (lf 70926084186217) (lf 14966128676) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652990688889487364) (lf 10939293740) (lf 9002893894868871446548) (lf 9887652990688889487364)) (node (lf 131954281660560) (lf 9150512881256066826256) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852302357) (lf 8265006136212335362102) (lf 7852302357) (lf 7852302357)) (node (lf 16712130805) (lf 1062972120223285308) (lf 16712130805) (lf 16712130805))) (node (node (lf 702645114753925252) (lf 1008913529384468508) (lf 129749620686884) (lf 702645114753925252)) (node (lf 138001394393243) (lf 8043708241229526974488) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 9298167932724164952142) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 1099008066416705644) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186389) (lf 1008908582051905594) (lf 8117450195821876772914) (lf 103914386186389)) (node (lf 614467) (lf 8265069172313467502620) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 891789698409218060) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 945863679390810120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 9003001976861882023948) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 8264825971336519286800) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695945) (lf 7600959373956556062766) (lf 1695945) (lf 1695945)) (node (lf 16577896691) (lf 122609640030246) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 103358119854116) (lf 9731956875)) (node (lf 1089973376418857106) (lf 8855139800492854706200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 712729) (lf 8265123232001670463546) (lf 712729) (lf 712729)) (node (lf 16846315739) (lf 1062957277017636932) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 113260637044780) (lf 990895278289027110) (lf 12282159251)) (node (lf 33539064504349) (lf 9298239960631389061144) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 12818571272) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 846758097832804360) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939724) (lf 1080971125838446656) (lf 7748515319844572790844) (lf 8117414157133615939724)) (node (lf 98531217785703672605851654) (lf 819750793317302316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 134148204068872) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 765693303332323348) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 1116971880478507024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1080987069697294480) (lf 927847081589604404) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8121131061) (lf 990896932791222314) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715085) (lf 878301993096364056) (lf 1062942977795899428) (lf 10805715085)) (node (lf 30239992635415) (lf 7379481339386699038744) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120770585) (lf 9298140903429819285568) (lf 8120770585) (lf 8120770585)) (node (lf 114852565098911132447113276) (lf 1004423676739420234) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946378259) (lf 1116988376039227438) (lf 1099008059235991590) (lf 1946378259)) (node (lf 95509714816837451367415836) (lf 7084333436405832597532) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 122608163454984) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 6979616776) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 1117002671837872200) (lf 9003002003250161090620) (lf 1564833)) (node (lf 4899528713) (lf 837769590141796396) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 909808494965243924) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506485) (lf 882782497342259212) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8707628891700623392780) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1135024766928781398) (lf 990900776652734534) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 1008916274136809516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 122608163455012) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3416479) (lf 7231970434992514236436) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 7379562399781945344016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852417093) (lf 1117010363385823284) (lf 7852417093) (lf 7852417093)) (node (lf 16712130743) (lf 1099000916571226162) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329107) (lf 783715955829489692) (lf 107759119400996) (lf 1946329107)) (node (lf 1531963) (lf 7896071238244798824472) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 8855446071655795523656) (lf 6510321755) (lf 6510321755)) (node (lf 9445872510601273245884) (lf 1062970465587028060) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129505521685) (lf 927841589735833654) (lf 909820590197129258) (lf 51129505521685)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 105012755988492) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 97863514603528) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7305793435686459179020) (lf 872488965)) (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 1062970471896088716) (lf 1135039055815114796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200723048) (lf 134148203995172) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720901) (lf 131952334995523) (lf 909808495569223700) (lf 86321394720901)) (node (lf 63225610018867) (lf 9298140877041540218896) (lf 63225610018867) (lf 63225610018867)) (node (lf 5839052823) (lf 8265069186607118663734) (lf 5839052823) (lf 5839052823)) (node (lf 8389615731) (lf 909834889686761540) (lf 8389615731) (lf 8389615731))) (node (node (lf 85772108734596) (lf 1134996726765027356) (lf 882798990016725030) (lf 85772108734596)) (node (lf 138001260044443) (lf 9298086838244058185752) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980386013) (lf 9298140915524447191126) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 801717702841434120) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 900825489529700416) (lf 891810589734125618) (lf 88521223348365)) (node (lf 1663171) (lf 9150548916650155622428) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 945832893937762316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 1098986069003108360) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 81366410887188) (lf 1543577607)) (node (lf 32438747504683) (lf 702640709660016656) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190345) (lf 8265069182209072152622) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 14966128678) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 1008895936393117712) (lf 120952453382180) (lf 11745222791)) (node (lf 64325524299827) (lf 83566373732376) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120885321) (lf 8043681241621995257920) (lf 8120885321) (lf 8120885321)) (node (lf 16846119099) (lf 1098986069003329604) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 123156241842220) (lf 909834881834975270) (lf 14429905047)) (node (lf 68723570860061) (lf 819740897712635932) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 105012755791880) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 945837291111350280) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 1135014321366990912) (lf 9002893916859104002108) (lf 270351)) (node (lf 118210990497927) (lf 927837185984806956) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 105013292875796) (lf 16040943819) (lf 16040943819)) (node (lf 3375405) (lf 6272559594774731063308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143287027277830) (lf 3342701) (lf 891794094777745428) (lf 9740205143287027277830)) (node (lf 59926403964965) (lf 7379481334988652527632) (lf 59926403964965) (lf 59926403964965)) (node (lf 63227757748243) (lf 1080969471201902644) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863588) (lf 1062954526829281322) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 900809545872900120) (lf 891810587452260388) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 864774695634239512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 67626206978123) (lf 9298239982621621616704) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 1062960575552520266) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107127827) (lf 105564055535668) (lf 801734199140040746) (lf 6107127827)) (node (lf 139101174472861) (lf 864776894657495068) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 111063492804616) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 107756703236104) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 1135017070347386952) (lf 8117459212916736180292) (lf 1564827)) (node (lf 57729259970569) (lf 981886979388424236) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314407980) (lf 990896931314827284) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506487) (lf 76972793561100) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 7748434228663000907788) (lf 1335429)) (node (lf 12953329821) (lf 1117012567442522202) (lf 8707854105766852788298) (lf 12953329821)) (node (lf 1663117) (lf 963883575726948396) (lf 1663117) (lf 1663117)) (node (lf 16040943823) (lf 111063492804644) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3359103) (lf 8707709960891962720276) (lf 1155085)) (node (lf 1071961176664260750) (lf 9298023783451228373008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 958557) (lf 1080987063388209204) (lf 958557) (lf 958557)) (node (lf 16577781943) (lf 909830485197799484) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556974613) (lf 864780749122306076) (lf 1062958370958917668) (lf 3556974613)) (node (lf 94905178124558541550665770) (lf 9298023787849274884120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 9298239987019668127816) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 1099000919389798492) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 1080963977066709046) (lf 1098971775352242218) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 7600959364060951412764) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 860280996711710732) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 891816085010481160) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 9002893890470824935436) (lf 1409392645)) (node (lf 55528894341157) (lf 684626311687372816) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 1008901980485484590) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 103358321360934) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 783715955024183312) (lf 9002956945263654748180) (lf 1171471)) (node (lf 63225878437907) (lf 9150666003643397701648) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 8265006138411358617658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332443) (lf 945863680263340100) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691192343) (lf 100066497314860) (lf 882803388063301670) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 9298122867041077215256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 9298276023513268551766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 909804095508938760) (lf 2023615) (lf 2023615))) (node (node (lf 121508719763613) (lf 963875884313002048) (lf 945853785262669874) (lf 121508719763613)) (node (lf 15369576645) (lf 9298140883638609985564) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 1004423672578670604) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195173) (lf 1098987168514752520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 882786895388770324) (lf 2617434119)) (node (lf 90068884532267570048622626) (lf 8264843985735028801552) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1974473) (lf 1008906378532012084) (lf 1974473) (lf 1974473)) (node (lf 16309182643) (lf 134155384815654) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 801734195516096548) (lf 1187857)) (node (lf 33538661720085) (lf 963853888912719896) (lf 33538661720085) (lf 33538661720085)) (node (lf 991329) (lf 9298059838636526469184) (lf 991329) (lf 991329)) (node (lf 70926889492573) (lf 1004423676470984774) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1677910025) (lf 138549404860460) (lf 1062957271447273510) (lf 1677910025)) (node (lf 35738221912093) (lf 927827290380140572) (lf 35738221912093) (lf 35738221912093)) (node (lf 827459) (lf 122605478772744) (lf 827459) (lf 827459)) (node (lf 17249050865) (lf 2550431752) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 981894683016511560) (lf 8707755018878469062716) (lf 778267)) (node (lf 8486430125394151096454) (lf 102258474123308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 860285395295158292) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 7748299120674179547148) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 1062930883167961108) (lf 2885787659)) (node (lf 33538124849165) (lf 864770297587728400) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970954113218) (lf 963880277192015924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908754148) (lf 846774592856358962) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 963859940656201752) (lf 1062947375842476068) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1008889885857579032) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 8265069196502723313736) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 1098989367538212938) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 109964249595956) (lf 7748479281151949111338) (lf 10537361547)) (node (lf 1135012671898730652) (lf 1008892084880834588) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 120952655151112) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 882798990016725000) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 1008919579315667022) (lf 909834883848290372) (lf 1826967)) (node (lf 1663051) (lf 1135009369000722476) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 81370840555540) (lf 16980484331) (lf 16980484331)) (node (lf 3440955) (lf 801717702841647116) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 9002812825677532119052) (lf 1335431)) (node (lf 12953329809) (lf 1117015863829921888) (lf 990907373722501202) (lf 12953329809)) (node (lf 1941701) (lf 1080981565829988396) (lf 1941701) (lf 1941701)) (node (lf 16040714415) (lf 120959097602084) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740152582149) (lf 3506559) (lf 7748515297854340235284) (lf 24740152582149)) (node (lf 1581201) (lf 8855337954478412857360) (lf 1581201) (lf 1581201)) (node (lf 958485) (lf 1135039055815114804) (lf 958485) (lf 958485)) (node (lf 8121147497) (lf 105015977771068) (lf 8121147497) (lf 8121147497))) (node (node (lf 83417800140907063963435012) (lf 927831143905607708) (lf 1098993765584617508) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 8855337958876459368472) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 9298122896727891165262) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 134148204068959) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 900822190994817082) (lf 846774593460338738) (lf 85837127663781805736280076)) (node (lf 2105537) (lf 8855337961075482624028) (lf 2105537) (lf 2105537)) (node (lf 7047274567) (lf 1004406080392364044) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1062952873400696840) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 945832894541742092) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 7379382255796850196496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714383) (lf 7600923345159537033262) (lf 16040714383) (lf 16040714383)) (node (lf 7986913395) (lf 122608700391462) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 1098959680724336660) (lf 5301739535)) (node (lf 133603213631667) (lf 7084252369413516525592) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 7896134307331279798330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 1004423676336767044) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 105564055535660) (lf 1098976173398310950) (lf 10268893331)) (node (lf 35738222026797) (lf 8855446045267516456984) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 9298276025712291807322) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 81366276538376) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730829) (lf 1008911880586788928) (lf 1098976173398753330) (lf 121508719730829)) (node (lf 47834058006599) (lf 9150666010240467468316) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 1062954524816015372) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 120953259130888) (lf 3326245) (lf 3326245)))) (node (node (node (lf 108861718642823) (lf 3211625) (lf 990873288056274964) (lf 108861718642823)) (node (lf 129205167055019) (lf 900799095143497744) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974417) (lf 1008908577555300404) (lf 1974417) (lf 1974417)) (node (lf 68727329415221) (lf 882798991828877354) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971784712) (lf 83567380365336) (lf 909820588183601188) (lf 1224996691971784712)) (node (lf 11363716799950764785700) (lf 1116976278525018136) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 991257) (lf 8043744292016778559552) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419804) (lf 945866978798223434) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893333) (lf 927837191689322542) (lf 1098993765584617510) (lf 10268893333)) (node (lf 68723570810925) (lf 1080949679992438812) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 105014769303560) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 107756703219720) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 1008916280780783688) (lf 945859282820808764) (lf 86441664369572614215221262)) (node (lf 4899528773) (lf 123151745187884) (lf 4899528773) (lf 4899528773)) (node (lf 62129722712109) (lf 882810540257738772) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522863) (lf 76968364376076) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5033385995) (lf 3252619) (lf 765693307493105684) (lf 5033385995)) (node (lf 11068316684945203691532) (lf 981863889644191760) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8929206034056095482002) (lf 1117002666804314164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 891810589130145842) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 990895278289027108) (lf 12013723795)) (node (lf 1499289) (lf 8264961083723387158552) (lf 1499289) (lf 1499289)) (node (lf 120410684874907) (lf 8265105225299742343240) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527069) (lf 115461539561554) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 131952334995508) (lf 9002857878166480322602) (lf 14698111123)) (node (lf 532543) (lf 7084387479601361141788) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 14966128648) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 1062942977795899400) (lf 3227913) (lf 3227913))) (node (node (lf 2214830105) (lf 1135020366734786638) (lf 8707809066472044118084) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 981890277923356716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 1062972117538930708) (lf 1957999) (lf 1957999)) (node (lf 3178813) (lf 990868890009780236) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 7305676342096147333132) (lf 286725)) (node (lf 4362346521) (lf 1080981571400237142) (lf 1062957271447568452) (lf 4362346521)) (node (lf 15772377291) (lf 927851479636181036) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 105015306240036) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 3219847) (lf 801722104512135188) (lf 13624254603)) (node (lf 61026049810471) (lf 8264961079325340647440) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241804357) (lf 1135020364117164084) (lf 6241804357) (lf 6241804357)) (node (lf 16712130803) (lf 105015306682418) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 909834881834975268) (lf 7748434236364146507923)) (node (lf 16711688345) (lf 9297996766251510611992) (lf 16711688345) (lf 16711688345)) (node (lf 9224371956933029609626) (lf 8855419050058031251528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 1099000918718709842) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 837769597188259894) (lf 9002893906963499352106) (lf 1286173)) (node (lf 1564859) (lf 7600923335263932383260) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 860268902083624972) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 909824986230177800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3195211) (lf 846753702739410956) (lf 1597587)) (node (lf 303139) (lf 1117024662070427760) (lf 1098999263142936668) (lf 303139)) (node (lf 15906611397) (lf 1117015860944044076) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242088) (lf 129755190755364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 109962102112323) (lf 891794097059708948) (lf 9887652997285959254020)) (node (lf 1466419) (lf 8265105194513416765456) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 1098983325056270396) (lf 17249018101) (lf 17249018101))) (node (node (lf 85772108734610) (lf 1080953531236483100) (lf 134148204068900) (lf 85772108734610)) (node (lf 102816351084699) (lf 8265069170114444247064) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 666609712007053320) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 882803390479368242) (lf 121506572230805)) (node (lf 680003) (lf 9150512887853136592924) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 909832137485139980) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 990899676335603720) (lf 3359007) (lf 3359007)))) (node (node (node (lf 107762072780933) (lf 3408225) (lf 1062926485121990668) (lf 107762072780933)) (node (lf 10847144907794593103878) (lf 8855121781696298680336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1843407) (lf 8265042160611307880494) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 120959097602086) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 107756703236132) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 9150287705672744402968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272585) (lf 9298167921729048674362) (lf 6510272585) (lf 6510272585)) (node (lf 16846315707) (lf 1062957271447494724) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 117658683621420) (lf 1062952873400696870) (lf 14429642899)) (node (lf 68723570860085) (lf 9298275989428408090648) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 122605479125012) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 882786895388639240) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414155484147122316) (lf 1116998271643877440) (lf 8117450201319434911804) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 837765192095219756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 105013292859412) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 1099008059235991560) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 801722100888158228) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 1134986279256424464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 963875879145439284) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1004423674591936554) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187981) (lf 837759151089598488) (lf 1098971775351734308) (lf 1187981)) (node (lf 65424633258023) (lf 7895990173451506008088) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449786056728) (lf 8855446067257749012544) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 114852675792886373586534460) (lf 111063493050442) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 6936777505910978658346) (lf 3959660571)) (node (lf 106115557187741) (lf 7379481341585722294300) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 107764957872136) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 129749620129800) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 1135017065582231587) (lf 1062952873401057340) (lf 1826977)) (node (lf 57729259986953) (lf 900819985864507436) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 1004413777510744084) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 891789696731217932) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 9002776796880513089548) (lf 1106053)) (node (lf 6510092321) (lf 1008926174237950042) (lf 1062958370959196230) (lf 6510092321)) (node (lf 1663173) (lf 1080973869248479276) (lf 1663173) (lf 1663173)) (node (lf 16175194343) (lf 107764957872164) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3473789) (lf 7453331363877431509012) (lf 13624369291)) (node (lf 11745452175) (lf 7600923328666862616592) (lf 11745452175) (lf 11745452175)) (node (lf 5570600981) (lf 1008926169741606964) (lf 5570600981) (lf 5570600981)) (node (lf 16577880279) (lf 882810542942093372) (lf 16577880279) (lf 16577880279))) (node (node (lf 3556941843) (lf 89620667072540) (lf 1062957271447273508) (lf 3556941843)) (node (lf 33539064487979) (lf 8265006119719660945432) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 9150593976835685220424) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 1062972122370768988) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 963870386754863158) (lf 8707854088174666743850) (lf 33537050976269)) (node (lf 1441187619047702560) (lf 8855301932278463594524) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6778560549) (lf 122604942032908) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 1062947375842476040) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 7748515293456293724172) (lf 1409359877)) (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1135043453861691436) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 134155384815652) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537279629) (lf 734170311808974864) (lf 9002920916466635718676) (lf 10537279629)) (node (lf 32439150206995) (lf 8855446040869469945872) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164807) (lf 7379562422871689527354) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 909834883244310596) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 95668450738220) (lf 1062942977795899430) (lf 1237015)) (node (lf 7010609527555859234970) (lf 8265105198911463276568) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 8855446079352376918102) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 846753699786227720) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638229) (lf 900827140743299136) (lf 9002902918560800620594) (lf 103914654638229)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1004418175020449804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 990900775847247880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 765693303332306964) (lf 2617319431)) (node (lf 58827026571307) (lf 702640710196887568) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893181585) (lf 9150593962542034059310) (lf 13893181585) (lf 13893181585)) (node (lf 16577880243) (lf 129755190755366) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 1008885487811190800) (lf 6979633188) (lf 13892706439)) (node (lf 29140480991253) (lf 864774695634173976) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839069209) (lf 8265042170506912530496) (lf 5839069209) (lf 5839069209)) (node (lf 9298289549712696230074) (lf 1099000917779185732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7896026202252887867526) (lf 131952334995500) (lf 945863679390810150) (lf 7896026202252887867526)) (node (lf 35738221977645) (lf 837755296490553372) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564941984) (lf 122604941836296) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 81370839941128) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 927851485340483656) (lf 7453376421863937851452) (lf 778273)) (node (lf 127008023109831) (lf 1008901980485435436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 122605478920212) (lf 16040943787) (lf 16040943787)) (node (lf 3391789) (lf 6567707499954620760076) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 945837291111497748) (lf 9740205143287027277828)) (node (lf 33538124898317) (lf 8264925050528321617936) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222074355730) (lf 1116998268757737524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 1062972119015325738) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 900827138058944536) (lf 945853783786012708) (lf 5570207763)) (node (lf 12282388631) (lf 900803493190074392) (lf 12282388631) (lf 12282388631)) (node (lf 51133398212635) (lf 9298276011418640646208) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180221) (lf 1062960569982378058) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959644171) (lf 109955995041827) (lf 7231970447087142141994) (lf 3959644171)) (node (lf 105565801365660) (lf 900805692213329948) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990891) (lf 111057050353672) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 129749620146184) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 963883583041880142) (lf 891820485338775620) (lf 1826971)) (node (lf 7047028745) (lf 1008908577555300396) (lf 7047028745) (lf 7047028745)) (node (lf 13429788191944845590572) (lf 990873288258060308) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 1062926485121433612) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 8117369110137863028748) (lf 1597573)) (node (lf 15100813469) (lf 1135026963804553306) (lf 1062960569982451786) (lf 15100813469)) (node (lf 15906611403) (lf 1008919572671741996) (lf 15906611403) (lf 15906611403)) (node (lf 16040943791) (lf 111057050353700) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 3383707) (lf 9002857866071852417044) (lf 15944059559947)) (node (lf 1581231) (lf 7600959357463881646096) (lf 1581231) (lf 1581231)) (node (lf 761877) (lf 1117015860944044084) (lf 761877) (lf 761877)) (node (lf 16577650871) (lf 1004418178241675324) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465157) (lf 878307490923020316) (lf 1098987168514752548) (lf 29139004465157)) (node (lf 94905178124558541550665754) (lf 7600959361861928157208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 9298276015816687157320) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 129755190755432) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 9003074050948594499626) (lf 85835946946058649289785356)) (node (lf 1441222253865320480) (lf 7896107269240841109532) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 134156258156740) (lf 860285394758287372) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522833) (lf 909830483788398600) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 891789699013197836) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 6715299469142098378768) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040714443) (lf 1116988373152989230) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 105015977410598) (lf 1974509) (lf 1974509))) (node (node (lf 1140973579) (lf 89619861766160) (lf 990873288862040084) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 9298275985030361579536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 9298023806540972556346) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 1004418178778546244) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 100060054863916) (lf 891810587452260390) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 8265123213309972791320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 76972793364488) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 990889781536456754) (lf 103914386137229)) (node (lf 13490495621) (lf 8855446047466539712540) (lf 13490495621) (lf 13490495621)) (node (lf 13282196222757368004680) (lf 105012756545548) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227941) (lf 111057654333448) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 891794094777729044) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 9150287701274697891856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646737) (lf 1116992771199516724) (lf 1646737) (lf 1646737)) (node (lf 9224480056519836713138) (lf 860285396771553322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 878287699444989976) (lf 846770192460890148) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 981868287690637336) (lf 64325524299813) (lf 64325524299813)) (node (lf 794649) (lf 8265069192104676802624) (lf 794649) (lf 794649)) (node (lf 68727329366109) (lf 122608834904134) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893641) (lf 95668450787374) (lf 1098986069003108390) (lf 1677893641)) (node (lf 68723839311917) (lf 963856087935975452) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 12818087944) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 93461307228168) (lf 17249050849) (lf 17249050849))) (node (node (lf 188431) (lf 1008916274136809507) (lf 909830485801779260) (lf 188431)) (node (lf 8486466154191170060422) (lf 105557411659820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 1004400583371014164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440943) (lf 666609717644263436) (lf 3440943) (lf 3440943)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 1098959680723795988) (lf 5033271307)) (node (lf 59927477723173) (lf 900799095143563280) (lf 59927477723173) (lf 59927477723173)) (node (lf 981902380672499858) (lf 981894675969933364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105316) (lf 1004406082942500914) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10403094675) (lf 963877532842246168) (lf 1098976173398310948) (lf 10403094675)) (node (lf 1581239) (lf 1080947480969248792) (lf 1581239) (lf 1581239)) (node (lf 138003542139091) (lf 9150512912042392404040) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 990907379560972370) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550643867) (lf 113260637044788) (lf 8117414162626811232298) (lf 12550643867)) (node (lf 138551150198940) (lf 1080949679992504348) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 122610311200776) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 891806189405683720) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 1080977171206242382) (lf 9002920942854914785348) (lf 1564815)) (node (lf 58829979639883) (lf 900825483422728236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 122605479460884) (lf 16980517101) (lf 16980517101)) (node (lf 3473723) (lf 846753699786440716) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 7231970430594467725324) (lf 1204363)) (node (lf 15100813457) (lf 1117015865977405536) (lf 9003002015344788996178) (lf 15100813457)) (node (lf 1613965) (lf 1117010363385823276) (lf 1613965) (lf 1613965)) (node (lf 8855513644349823500462) (lf 120952655151140) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 3539327) (lf 8117450179329202356244) (lf 24740957921293)) (node (lf 1974465) (lf 9150485859658302554128) (lf 1974465) (lf 1974465)) (node (lf 7852499013) (lf 1135043453861691444) (lf 7852499013) (lf 7852499013)) (node (lf 70926621122665) (lf 122608163815484) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321931657363) (lf 963877533110681628) (lf 120953259130916) (lf 86321931657363)) (node (lf 138001394393267) (lf 9150485864056349065240) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 8265123242996786741326) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 134155384815720) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 927843788759089210) (lf 8707709977384637136946) (lf 85837127663780156267462668)) (node (lf 17248559265) (lf 9150485866255372320796) (lf 17248559265) (lf 17248559265)) (node (lf 7047274535) (lf 882810539720867852) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1098981670956531720) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 9002956940865608237068) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 7600743184681767469072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405532717255) (lf 8265006131814288850990) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 108864469516326) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 878307490117713936) (lf 9003074038853966594068) (lf 3154239499)) (node (lf 837769598262853778) (lf 7379400274593406222360) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794711) (lf 8265069188806141919290) (lf 794711) (lf 794711)) (node (lf 16980599019) (lf 107764958167108) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 107215269134380) (lf 882808885621522470) (lf 10268893319)) (node (lf 35738222026781) (lf 9150593950447406153752) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 81366410756104) (lf 8658067577) (lf 8658067577))) (node (node (lf 6936696433977169445004) (lf 1008911876090257472) (lf 9003074055346641010738) (lf 6936696433977169445004)) (node (lf 56630687948871) (lf 9298239962830412316700) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266891) (lf 1062926485121916940) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 1062970465587003400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3228009) (lf 81370840072212) (lf 13745036271623)) (node (lf 837765199679471754) (lf 927820693310373904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079625) (lf 1116994970222805044) (lf 16175079625) (lf 16175079625)) (node (lf 7852679221) (lf 1004410480452206634) (lf 7852679221) (lf 7852679221))) (node (node (lf 1224996691971768328) (lf 107212584615960) (lf 945849385739436068) (lf 1224996691971768328)) (node (lf 11363716799950764785684) (lf 1134990677302935576) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120967241) (lf 8265105220901695832128) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672658419772) (lf 1004418179181199434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805780629) (lf 1008901984982138926) (lf 1062970465587003430) (lf 10805780629)) (node (lf 68723570810909) (lf 1116978477548273692) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 105015306240008) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 108856349065224) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 1080973872671359048) (lf 9002956967253887303740) (lf 1319067)) (node (lf 57729259987013) (lf 131948911951916) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 882786897200971796) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162419) (lf 765688905285795852) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 8707628896098669903892) (lf 5033517067)) (node (lf 11068532865973856059428) (lf 1008885487811067920) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 761939) (lf 1135017065582231604) (lf 761939) (lf 761939)) (node (lf 8121147447) (lf 909832140035276850) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1080953530968047640) (lf 103361072824356) (lf 14161207443)) (node (lf 2039991) (lf 7084387477402337886232) (lf 2039991) (lf 2039991)) (node (lf 138003407855771) (lf 8855401035659521736776) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527037) (lf 122609640210514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 136350381572148) (lf 7305793452179133595690) (lf 12550627467)) (node (lf 516155) (lf 7379535384781250838556) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 129755190755336) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 1098971775351734280) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 9002956971651933814852) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 1008911876090232876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 1098983322371915796) (lf 7584211051) (lf 7584211051)) (node (lf 3277117) (lf 1062926485121449996) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 8117333081340843999244) (lf 548869)) (node (lf 6509830169) (lf 1117010366271782998) (lf 1098986069003403332) (lf 6509830169)) (node (lf 14698504331) (lf 963880277192015916) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 122607492284452) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3375485) (lf 8707664924895688933396) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 7379535378184181071888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852499027) (lf 1008923970718318644) (lf 7852499027) (lf 7852499027)) (node (lf 16712130791) (lf 1062954527366152242) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 945863679390810148) (lf 1220629)) (node (lf 2039961) (lf 7379562404179991855128) (lf 2039961) (lf 2039961)) (node (lf 9224371956382669815962) (lf 9150566955237920948296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 120959097700444) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237069845) (lf 864791194952532022) (lf 891806191687614506) (lf 51129237069845)) (node (lf 1564855) (lf 7896071240443822080028) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 666609717040283660) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 945853783786012680) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 8707709956493916209164) (lf 7158066364012550996100)) (node (lf 319523) (lf 1135039058432458864) (lf 1099008059235991656) (lf 319523)) (node (lf 14832672909) (lf 1135030259721961516) (lf 14832672909) (lf 14832672909)) (node (lf 1657386792662171752) (lf 129757338239012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 113260637044803) (lf 8707754996888236507156) (lf 86321394720907)) (node (lf 32439284441139) (lf 9150548910053085855760) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 9150485880549023481910) (lf 5839151175) (lf 5839151175)) (node (lf 140754200477940) (lf 1098981670956818492) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 83572884127876) (lf 1116982328255512604) (lf 1099008059235991588) (lf 83572884127876)) (node (lf 138001260109995) (lf 8855364980474223640600) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 8855419057754612645974) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 76968229961736) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 1116994973108994106) (lf 8707746006181656166450) (lf 103914386186381)) (node (lf 1614019) (lf 8265105201110486532124) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 909804096918732812) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 107759119400968) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1098955282677825548) (lf 1105927)) (node (lf 10847144912192639614982) (lf 9150269686876188377104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1974479) (lf 9150485876150976970798) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 122610311200806) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 981874338628845584) (lf 111055640772644) (lf 11745222795)) (node (lf 33538661834789) (lf 9297861658262689251352) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967255) (lf 7600959383852160712768) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 1062972120760156228) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 117660831105068) (lf 1098981670956531750) (lf 12282159239)) (node (lf 33539064438813) (lf 783712100156801052) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 12818571300) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 891794094777597960) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615890572) (lf 1116999922857476160) (lf 882808888037507132) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 864786790262095916) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 81370236092436) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 666609713080860684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 846758097832951828) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 783705503489703952) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 981890277923356724) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028083) (lf 105014769811498) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319057) (lf 864780748853870616) (lf 846774590507466788) (lf 1319057)) (node (lf 65424633159703) (lf 8264925054926368129048) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 111057654505546) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 100066497314868) (lf 7748434245155675324458) (lf 6107144219)) (node (lf 139101174472891) (lf 8264925057125391384604) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 107758515421192) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 134148203511816) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 1135017068199903304) (lf 1098981670956892220) (lf 1269911)) (node (lf 7047028805) (lf 864793387331960876) (lf 7047028805) (lf 7047028805)) (node (lf 13429788193594314408036) (lf 945860935041040404) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 909804095509135372) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 6936777489418304241676) (lf 1138821)) (node (lf 10805813401) (lf 1008926176385433690) (lf 1098987168515031110) (lf 10805813401)) (node (lf 1810635) (lf 1117002666804314156) (lf 1810635) (lf 1810635)) (node (lf 16175194319) (lf 107758515421220) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3506557) (lf 8117414150532183326740) (lf 13624500363)) (node (lf 16040452267) (lf 8265006115321614434320) (lf 16040452267) (lf 16040452267)) (node (lf 7852417045) (lf 1117012562409111604) (lf 7852417045) (lf 7852417045)) (node (lf 16577880247) (lf 882808887433527356) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 1098986069003108388) (lf 29139004497941)) (node (lf 32439015923739) (lf 8855301930079440338968) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 9298167929425630068808) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 1098999268176199772) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 981884785264377910) (lf 9003001993354556440618) (lf 51129237020685)) (node (lf 1441222253865320508) (lf 9150449837458353291292) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16443613413) (lf 105012756004876) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 1098976173398310920) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 882782499758440460) (lf 2483101701)) (node (lf 1466531) (lf 684626311150501904) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 864786790262145070) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 105014769303590) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 8117513229723985657876) (lf 10537246853)) (node (lf 63225878454323) (lf 9150593946049359642640) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 7600923351756606799930) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 1004413780731969604) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 10939170860) (lf 1098971775351734310) (lf 1677910035)) (node (lf 9224227824150620029098) (lf 8855401009271242670104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 882782497342062600) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 927847087293972544) (lf 909824988243640370) (lf 121506840682645)) (node (lf 1613893) (lf 8855419025868775440412) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 990896930777956364) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 108858631045128) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 801722100888141844) (lf 4764803079)) (node (lf 58827831894059) (lf 7084252365015470014480) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174932113) (lf 9298167915131978907694) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 129757338239014) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 129749620146212) (lf 13892968591)) (node (lf 64324987412517) (lf 900803493190008856) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885273) (lf 8855337980866691924032) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 1004418178912763974) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 136350381572140) (lf 990899676335603750) (lf 1253401)) (node (lf 35738221977629) (lf 864776894657429532) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 105013292728328) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 1062930883167813640) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 927851487487967304) (lf 8117459208518689669180) (lf 221207)) (node (lf 8486466157489772093634) (lf 1116988373152940076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 860280997248581652) (lf 16846250187) (lf 16846250187)) (node (lf 3457325) (lf 6936642381429482881036) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3375473) (lf 990873288056291348) (lf 1138699)) (node (lf 59927477723179) (lf 819734300642934800) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 1135012667535654964) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105330) (lf 1098971775352168490) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3422773267) (lf 927831143637172248) (lf 990889780730806308) (lf 3422773267)) (node (lf 16577388723) (lf 927825091356950552) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608357357961242) (lf 7896134315027861192776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 1062972121162809418) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 109962102112308) (lf 7305757423382114566186) (lf 6107389979)) (node (lf 138551351550138) (lf 927827290380206108) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925315) (lf 122609640030216) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 134148203528200) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 981897979403911246) (lf 8707755023276515573828) (lf 1237135)) (node (lf 13490512069) (lf 1080966172666970156) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314358828) (lf 1004423673115541524) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359035) (lf 1098955282677268492) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 801717706465624076) (lf 1138823)) (node (lf 10805780625) (lf 1080987066810892384) (lf 1098989367538286666) (lf 10805780625)) (node (lf 15906463885) (lf 1080977167783411756) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 115461539381284) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740152582155) (lf 3408255) (lf 7305793440084505690132) (lf 24740152582155)) (node (lf 1433745) (lf 8043681215233716191248) (lf 1433745) (lf 1433745)) (node (lf 958533) (lf 1135030259721961524) (lf 958533) (lf 958533)) (node (lf 9150697582724241866934) (lf 990896933999181884) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3557007381) (lf 900809546141335580) (lf 111057654333476) (lf 3557007381)) (node (lf 94905178124558541550600218) (lf 7896107267041817853976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 8043744299713359953998) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 129757338239080) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 1135007172595253302) (lf 7231970451485188653106) (lf 85837127537679366701088780)) (node (lf 1581245) (lf 8043681221830785957916) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 1004400582834143244) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 990895278289027080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 8707754992490189996044) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 6862873421732043227152) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16040714439) (lf 1135002771930906670) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 107764957872166) (lf 2105585) (lf 2105585))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 9003001981259928535060) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 702645107706527768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 8265042167208377647162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266875) (lf 990899682979577924) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691175955) (lf 102265520603180) (lf 97863514603558) (lf 3691175955)) (node (lf 1548349) (lf 8855419023669752184856) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 9298167939321234718810) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 1062926485121237000) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 981890282822516800) (lf 9003001997752602951730) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 9150593952646429409308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 76972794044428) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 1062960569982205960) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 909808493555646484) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 79168327221264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1974497) (lf 864793387331960884) (lf 1974497) (lf 1974497)) (node (lf 2007157) (lf 860290894329774122) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 83565836787736) (lf 882798990016725028) (lf 1224988445433233416)) (node (lf 64325524299797) (lf 1008889885857513496) (lf 64325524299797) (lf 64325524299797)) (node (lf 991305) (lf 9150512907644345892928) (lf 991305) (lf 991305)) (node (lf 68727329366077) (lf 1062972120894373958) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214797321) (lf 864786796906020910) (lf 1098987168514752550) (lf 2214797321)) (node (lf 68723839311901) (lf 981870486713892892) (lf 68723839311901) (lf 68723839311901)) (node (lf 942115) (lf 14965571592) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 97859890610184) (lf 17249050817) (lf 17249050817))) (node (node (lf 516111) (lf 1008916278633300040) (lf 8707773033276978577468) (lf 516111)) (node (lf 8486466157489704943750) (lf 109955995041836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 860290892853379092) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 8707529812508821061644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033287691) (lf 3506545) (lf 6936741465019331723284) (lf 5033287691)) (node (lf 59926403915789) (lf 927820693310439440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 1008916274136809524) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 882810542271004722) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 981891931351760920) (lf 882808885621522468) (lf 12013707411)) (node (lf 12953510041) (lf 1116976278525083672) (lf 12953510041) (lf 12953510041)) (node (lf 121510733439131) (lf 9298086864632337252424) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 990907373118521426) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 119857706909748) (lf 846770195413827626) (lf 14698127515)) (node (lf 138551351550108) (lf 1116978477548339228) (lf 138551351550108) (lf 138551351550108)) (node (lf 8929278100447367282850) (lf 12818645000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 945849385739436040) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627507527822) (lf 1117005968225271886) (lf 8117513256112264724548) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 927847081589604396) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 1062954525352886292) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 882782497342275596) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 7305757406889440149516) (lf 1335435)) (node (lf 15101075617) (lf 1135030262339436640) (lf 1062964968028962898) (lf 15101075617)) (node (lf 1941725) (lf 1008926169741606956) (lf 1941725) (lf 1941725)) (node (lf 1974385) (lf 122610311200804) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 89619861889040) (lf 882786897804951572) (lf 80999653353768227677749252)) (node (lf 1974417) (lf 9298059812248247402512) (lf 1974417) (lf 1974417)) (node (lf 6241689621) (lf 7379562420672666271798) (lf 6241689621) (lf 6241689621)) (node (lf 8121131113) (lf 1062952873400721468) (lf 8121131113) (lf 8121131113))) (node (node (lf 86321931657349) (lf 981874339434151964) (lf 1062970465587003428) (lf 86321931657349)) (node (lf 103916399583387) (lf 9298059816646293913624) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 8855446074954330406990) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 1099008064269221996) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 963872585778118714) (lf 9002857882564526833714) (lf 85837127663781805736230924)) (node (lf 565315) (lf 9298059818845317169180) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 882782499154460684) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 891820483057057800) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 990868890815528972) (lf 10000375941)) (node (lf 30239724199943) (lf 7895891089861657165840) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 9150449847353957941294) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 111063492804646) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 900809545336029200) (lf 93461307244580) (lf 3154239495)) (node (lf 1089973376620322978) (lf 8043483061248158040088) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 712777) (lf 9298086856935755857978) (lf 712777) (lf 712777)) (node (lf 16980599003) (lf 107759119622212) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282175639) (lf 109962102112300) (lf 891816085010481190) (lf 12282175639)) (node (lf 68723839311931) (lf 9298167903037351002136) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 9298240000213807661152) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 765693303332175880) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 1008913531800387648) (lf 7305793462074738245692) (lf 8117288054694580748428)) (node (lf 98531217821735768226848834) (lf 9298275991627431346204) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255266859) (lf 1098983321835044876) (lf 8255266859) (lf 8255266859)) (node (lf 3211559) (lf 1098999263142838280) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 1062930883167944724) (lf 13745036271621)) (node (lf 1053944579064422562) (lf 1008885487811002384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16174882961) (lf 1135009369000722484) (lf 16174882961) (lf 16174882961)) (node (lf 8389599349) (lf 909832139498405930) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 783715955561054232) (lf 990885382684229668) (lf 9731956877)) (node (lf 11363716799950764670996) (lf 783709901536215064) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510157849) (lf 9150548936441364922432) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672658288700) (lf 990902981514461258) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87971199107220) (lf 1008913530592428078) (lf 129749620686886) (lf 87971199107220)) (node (lf 68723570745373) (lf 1134992876326191132) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 122607492284424) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 115454224138248) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 1117002666804314147) (lf 990895279094595644) (lf 1319063)) (node (lf 40136939708425) (lf 136347495333932) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 1004410478975811604) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375413) (lf 801717702841630732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 6936777493816350752788) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 1080943082922737680) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 680005) (lf 981897974504865844) (lf 680005) (lf 680005)) (node (lf 7986896983) (lf 1004418177570586674) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 1080971123154092056) (lf 1062952873400696868) (lf 12013756563)) (node (lf 16711606425) (lf 8264979098121896673304) (lf 16711606425) (lf 16711606425)) (node (lf 9224371956933029675210) (lf 9150548940839411433544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 1062964973599031378) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111115) (lf 136352529055796) (lf 7748515309948968140842) (lf 14698111115)) (node (lf 516151) (lf 8264979100320919928860) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 129757338238984) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 846774590507466760) (lf 3326217) (lf 3326217))) (node (node (lf 4362346525) (lf 1008923975214694486) (lf 990899677141106756) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 1080969471201902636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 1099000914557960212) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 1098955282677284876) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc93d52a586fa4a9294fc3a1253d490e294924285270e2414944418a8a110212ec22d04b90986116826084bf08b412f44ff8a8213fa205c3ab081519d6117867485e70e1c1794473875a11ca19ac38506690cbe1c2832e865b0e141964263845a098a15ec22f05790b0611782c088eb0eb423a43d587520f5225dc543097512e62a184b8896f150c25b42c5845e0b1215fc22f057d0b0e11782c284cb08b413243d787520f5a1e9c3a907a50f3e1d483ce87a30ea41e84479875a11e2259c543096512d62a184b48a9b14fc2a645078a82141a281c5410a0514062a085008a0b15042825303875a4c0a978c22d25e149e62a19278a54708bc951532b837204923cdc87f0f35432e865849321a11e9e3d381da8fcf21fc3f3515ba656456a998c28d010e0982997c0cb018e009a996c4810936125c84d4477875a11da995d32b20da128c8a6532b891e122c834532982824c52993c48f23ed4c96100884f03321e8e40687a2a64705bc35c846709dd4c86360832ea63f136c26984c116594c76306860b0aed21f643f887ca637428c24191fca63342dc901848d24394c5e38f87270e0111de3298476a62b150c34883c90971456e83a915b091a4552989d09523ba12348e54477820611da988c5130a3234d2987c3f108660f5a810d0211f9e123480e530d807e17ba985c53f04321d542a64331870a0cc2984c2190a9948be5fd922f08ce34ba983c0f908f14c1670f847d1c314c0e2a0854308e50ad611582b4a6030eb407c8476a5ff1b0419852fd875a11da97dc59b009e16d497cc06924e7217c3bec8410ef91f4693987d0a5ef02e41454333870a0cca97ac3850d820cca979c17503854bc62e9808f04c54b7e96f92eaa5df15fc2da52ed8c3218542bb52eb845201cc12b52e987e210dc1eb52e7a47a0fc2972c4e319f54b8e26784c9099a3432970c43508154b7e3e28780a5bb050425b52db870a19143248334a5b307740f3815ea5af0e143228649065d205642088148f3321043cc52d58dfe19ba969c5650ace1b32968c11703314b3e3ab8706a59b180c1c080b905114b2e444888b10e14b2630185e30c510e463a18390a58f14dc3a58548a58b4acc3a887388fbb220c3ee52c3a586162c2c39208a58744342c1910e88f7040c23d42e986fe0ba2960c77910214a9e1bd92a6a57f00c41d852bd8752015c06783d6a577200495cc8950fa1065e29b8549032e4ade422879d91161e7295ad27310594ace35e86bb0aed4ac62e5861ca55f074406c52ad8d7e14a438352ab8a6e0834953854925532024425c84d10954a9e1068394a54b1ae40b783148d930e14364860b0e714a8e32981030581071e32185770d0e19c20e2c1c503ba071a946c559251a17b2950c58104754a7e2d1805507894a7691a929b80ce22163d98779910a1de294cc14f00d14a5e3608738a52b1d4c3805293a46a17ac948c8670f694a3e36a85eca51b218c4418850a517089401a827704794a262dc85e8a50f16ec13885e8a50b02c40d081ab03ed4a0e1d885ed2503204c433c87b10cd49fe13592348ee320543b8927d8f7248d2411c8231106203a1dbc82311061ec2010c021001e0eda11cc037045209a42c68238a4f7194436582c2a4f31a540a584b68f2f1edc4368796a4ef0294938c82311061e02095c6bf0a0504960958011024917be04180b08bd717bc2a885eaa4df49840ae8120a4c301840fb815b024149662dc85eca4a315dc30e86450e7148ee2aa85b280c303d407981f6800f001c030841d00c200c4017926e8f7b12c434b40058b3a00142da870ba4e21ef2030c031005e00ac92c4007817202ec030870b083a001a3dfc5450c3611023b5c26f21bd001e018802f000e000c20992510b720ff4412876b0f7e001486247c3834206ac05487c28e17107491d47098e121c74385523b806200bc8854fe7845e48ea3e1d24903ed1dd63ba87c2903f210440f406180c202ec018802f005600a40038003000249847f183a724ee3fbc2c98fe6a4ef00bc01580311fc610642498fe8a4eb1c6c315889324e7225443748199106208a3b3c7671031001600280010b3a0912938c88310b1436e2dd85b921b51f1644187c4a4df108c886526d803a04a27f3c3b7081a0fbc7f38fe50b720ff42cd83c324d7206c41252638b76498a934c14103ed499e2cd83c290b71dac42d481b8ed6206a41ac82710f620d2932c3a7076d498e43185eca4c300bc0158feaa4bf17b4411888310c5497639f862aa4b722143df52599fc6106c7f6525781ee04a2414c77110511f1e3df88850f8d495644187bc8f9321ec3e452538b3a16d2928c41d2209493e07c8128a49b0374925c8490f2321d43c85249828a05240135247828e050c0135245827a04ec01352438d7e05dc28152418172036a0ebc1d703a21ac418b86e1247f1fbc44a888687270dec1c9467581ee0b02337c6750abe19ba5fdc4d509a612f45984beb97f60d3419c8beb0a162fb25fdd23f06822fec2858bfca47f32cc2858cb0a47b0f5422183d6a47703dc32482c0a473077c0f381c2a46f07840f481c2a46b089411c5233a01e3f841679028a4631c9438e8175066148be91784d309823492917cd35097a34a2916c03f025148ae23f8491215d48a6914922b005600bc7e3522ba4523cec01a8f24a45300b401980391e4d) (ReplayFast.packedGroup 6 0x323c2299374a6a720c442a52f7852e30d2647d36d19324bdc19b8c8f06d611646368a810e9a08249db4c8fa6da4ec464e8c9925ee0cdc6478209276631b2647cc99193a1cfc97b936d0a5a0cdc5ef85e3272e31b41b7936102ea200c403886d10e618a49a98715191e1444370539799324bdc19b8365272d4ef603180da8f0702942da885b0f054ede9b0938b900e21cc40488310f264e2a9b6cc9526da134422a8c7aa6db326464a936d150218b419b92f706d631b41068bdf255214243a5814f276e320c9dc93bb8a16323a9dcc6bf26e705dc9b953b7a6c2201c439880910621e4c30080bb086218a4315939101b6178404d8898a76b0834954536d993a325464c92f7066e4db414d8c6d041a4ed4284850d191e05dc9b0934f26a54ed6636820d066e4aa29b6cc9d1932325419b8a8104164ed49b68c6ca76b4bdc19b93b386ca2f7c9cbcc5d26960a5461a52f7a72e326497b845719294e5e97b8c95272e4ec622c8a80a747180c9c75397866e2ddc0fe93b118da4d8c4038873101220c43c9874d25ee32540fe938ba72e4d1a97bcb77066e080497b8c99053a0a7c14c8bdf18da2a0461a809d0e9e4e4a97bcb7704024e8c19b92f715020a5c14d836d186a31b4360860326c64aa440485090a1e20c4647938b0302320c28280c1275b0fcc21752f796ee1d2c9d18201066e4eb4284850f191e1afc9d88c6d17be027497b53b1a7462ddc14a836717be30d462e93af813a4ea29d6cb77066e4adc5ef538f8e9a4e3a97bc36d27224e2c97b53ab8f76205a9d4c0b90496036496693a7a5721e2a9d2c0c108614e8e5bb8c9d17be0ddc14d8295053a2a0461a8c9903fa027405c86030e7e4e862f192bea73f146c95b539d83fe146c954539b8d96141a0b1c16303314ade100809d266a4adc42481d10f2203629ccc60126ad4e5e228844518f6320c3009395817610c41f2862aa72702e49c8c39326b603629c7d363271b4d3c314538b88064e260c085048f4f1e743d347a38f4622429c3c16f0d720c5a9aed2b90fde4d74144538583364cf406c538383c207bc0af538188061402991d3230a914abe957819aa6ff4d6c1c9537d82ee14129bdc601085d4de60b385150d5e13c29bbc7ff111d4dd62688c7aa6e7100c282537184ee4a2c9b7d2910bd94ade10092b6a6db145c9545353993a1cfc5ef836f0bc61b2c31485050c024d4a9afc73f26be4cd29a5c6b11116180c125886f25721fbc9a5828883af1ac437081d7110e4dae95c8288a6d3100c9b3c1810d9614129b2c72f097118b626a8af68c4f18b43878626a6c707fc9b0535f908a2124436887326bd4d863a68392a6bf1b8438a8628a6bb1c5418b535b8f2620229acc74f07254ade99a92b703354aa63a78393255215229abc0bb085d4d56439862aa6a7100c64153518c020eec218534f901621e29a6c765101d4d2e0e88316a693059c357846709dd4d1e06d80bb088a320a9a2c5492687212c43b52aba556036a9a0c82d0f154cfe304828aa67b1e443cf533b8d5e13ba99cd2cb0dc14c8e370931b90da2112987d3352496036a97dc0ad037d4bde05d8c82a5c31dbc3d6524da49a4cd2964c1db10a94afe06c862925571e5443c52a1878e12e294ec0bb01b54a3e081865305854a16006801902514a0e36f85830dc11f0e2a187c2a4cf00fc942523d87564c3a917c3ab25c122761cf928291374c7c917489987ca4bea0cbc201032d225e017929c912b4cb498d488b8e7e4b22444c583251d220e1bd92aa90ff14e4991487b87024bda1c8c37b072121d61cf92be909b0e849334841844a4a8211ac22504690e561bd839485130e0414442538452094a12bc22904ad0956114825488030e8c200483d841249022a4c5370a910efe1d083be878b0e841e242eb86fe0baa123c227048d090e1138242848b089c1224241844e0902145c38105150a1e1c0828687fb0e8c1fe431386fa0c4a11dc225047508de112823684a308a4128423d844a08f215bc22b056d0e3e1bd838e871b0dec1c6480d875248f21d8c39f07610f061d083c087870e841e1446d874a11b2278c53909e110be29e842e8f5320343d4480b901a202a3fcc80d0ff11fb640687ec8fb720343ed4795901a1e520edc84d03b51e8642687a09063213441847ff909a20f23c9c84d0f25002e3ff800a8f771ffc3dd47898ffe1e223bfc7ff0efd1dbe420876e8f0f21043c3487390ea21ca417c875105d1f5e43a87d68f9f21d43e747e190fe1f82436c88b111120ee445883a8fe3222c3f847cd91161f32429c89510a51dce44a87729073225441c482d912a20b23f7c8950fdd1f9644a87e48ffb21b43fe482790f6209a3c2c87b0f09214644188508ecb220c3b2471b91321c6a449c89d0e35215e44b871a90ab226c38d485391261c6a2acc8530ab1214642885588f5f215c2ac47ad90aa15620edc7ad03b51eae3d581da8f531ebc0ed47a58f52076a3b9c7a503b5002e3b9800a8edf1dbc005476d8eda002a3b4c76900151d963b2800aa66f10cc205431586fa0c5218bc37d062d13be29c84ee886314f421843fb87460fea1ffc3a307fd0fe61d183f8a45712649155331845a4cc2990c385264104ae2a0812aa61314fc98452dd8a864b7297fc38525fd4c1e1d69306a66b082c96353338e9e4a9a23dc65308f54a2e2c3928aa4f7)) (q (ReplayFast.packedGroup 6 0x522e1c28387057e4a8ca0786491c82372c2478e50a913053ca43c6990611521672682771b1d520e3239306a903180c314547fa8fe318419f8c58a8ff0d141a88caca8fb1d349c8c209272151ee23884baa8f308341058a8ca7c319449f054778d621b82a3ac71f097110be060842ea8e705040af531b83a2036a61ac50d0d5e1d041008c3506ba4c6aa38c0ad0422070aa37c069110a08ea062c1810d96140a061c0c3018a009aa36c75b28c951ae9ad8394a8d31a4c17954678e8214342a45465842a1532316c20b0c594f0e1af824b27851fce3f387f2a8c721cc38d52e58c0218a23cfc8730f3d4b8e9718b3d1632132c59652e3a5c64b946975461984a302c2718ad6a8a7134c2688b1ca8a35144a29545f89be13745624d338a1a146c5ab4d019a6634042638d070a1a3452680cb950a363402699c4dd098a34a42868d32a8a3137ca28545d8c02214aa2dc5e30dc951660a584baa8af143456354558d5e4c8aa29d45319fe138458b5453898e132458e545189ba1314598544f82e206f207ec10101fa07daa26c1c325e605cc131544b840a0e461a88390a8930e140ba81f6a88f05d4199544582ee101428254438e96178c357850d0dc150e61259438a6b3083440093588d0704e43415441867650fe1259386a87b06b4030543b8086049aa1cc2a722c950de18b9433072550d6106824b06761ae40b79359062e50ce3f88802a863020ca1753d3a7a60ec2a17c5c904c150b695d828892fb0da44be53b9841a4d623e7c52527711f2e125833b04fe1f2c3e792b9100e0a243878392a85705d497f54298c9219c2a13c1670a264b42a12d4010302326419954238d724fea540c85315014abe0fe87930f424abaa10c0bb03fa504e61a924ba496036222fc74b0416117a57bcaf701b105eea09817b0579507e0268246a8274a8ca0982bea83b1744131541b821e07ec0cc5419840230d2a0bc6af0dc1505607b82c324f6194c28154138ca2140a417c82f1091504615392a4a81f03dc15e540d829612e2a05c1410971502628b935ea6374c6c36f540785d21fb444941d78496075a991c741264550161d683ab0a014fee12592cd27f60c5aa01c24b25991a0e34182e8a803101c0bfc17f0a093276300878b0f2620b443b8c9ca7ff1cfc0fe85e3257f027495f53fd8f46066a9fdc7f10fa54d7e2f1935ea7f301342ce92e0a7ef00fc05853f582824a829f8c85b0ab14f8e0b4831482c704240b1476d904e1db29e9c5b52797216c40853c1870a4f8a9ddc35318f54e2e2d383d4a7130a5c13052f782ee148c0e152a98aba15b43384c9984c209742e99388992b4ce44454c8f8d7a098a641c83b108931ee1c9819b0f871e84404462d8176036222fc60101764afa0acc1590c5a117c63d84610f8518b60ac84590c592f7e0b28bde98db1f443144b7782e205cc013462d992a2ddc106862d18d92dde5bb8c9497bf0d2c9e04b7782b211246418b7701824bda5bbc1590892320c22a8c7b1932323c9c58b77042202b43168c6d26b22f7c95493d296ef32640ac845518f61124641938b16ee18b463693cb26b14e2e300874b1012201c4188873193b10c41f0862a8c5b0a6c0acc62d08ae0562645c17703853176323930095ef1e443d54a8190de18a20acc1590c5a08542968a810e761532540ca8118ba08241018c6d06022bda62eca810c5a32640ac852d042a323c9c58bdf19160a54636936118ba4f4a645c2a312ff1d842a6497d82ea4bd2316c62d08a631ec3e1c4d1192918b664a93f11502082c0ac93f50a2e32749dd8c6d0c5a024c3e1820f15ee137c63d8443190602ec4be47c38a1205649fb8a81041605641c48093191e07043e1897d81b21e4440393328f8702bc4bf897d016602ec3e18c831916110c2628c7a8c5b32540ac93f9041e18b29fccc8f192a4fd428493f902b14eee0ac8c8f04261d5c9fd8423255a4eea9fdc509191e4fe60e193f782ee4eea9fad3f119321d2c14a888318d94fce2c98670a7e30a8c180862ca7b7180c05c8833105a1e543ed886f27b54fbe30180b91086212495c879110e64f6e96693db01b14fb638f87270e0d4fae2f693e98f1221aa62ec74d191e4e2c211936106760d5462e8c9d27cf1d543608706a553142429892a906aa32729f2c68d0e7110be304842ea7c71b1419893e18c9a1ce29efc60905114f7610992f2a7b709c431453d98b6a4f5e42d87b2a7ab18fc42853d3a5e60cec62e53d18d7e148438353cf8eca1ec411e53cd8172180c95f53c783d24bd29e2c35707214d069a080d8a68f02e406c415982b22dda62ac72f052530d628d879b8e8215220acca8103fa4f1422b8451088a326463d8c830a7a180405d93c718da0c0417a829515ee31545ef8c3500c60dfc09993470f1e1e2c3c9879b105a1dcc43b81590862222c0c383e1193a14ac7dd53c788ae32640fe874d27164f2c9b053c5950232549e28c6d278e4f2e1a98bdea73b0d5c9ce53c984924b329e3ca81192a07f428c92a8a78b07f4647829d052a32645ef8c350e96027405c860327524afc06c8c5d0bae178c3c88c9d10921b0499a8509259d4f0e0b293c18d620c5a9dfc5c904bd4ede2c99264a4d3150c934536d8e864eca647cc8f26d94ece1c986e1276321b44014c8f88ae323a9b6d36d19294e5e08f811d004d4dd61258316a6db) (q (ReplayFast.packedGroup 6 0x142c6934ba98a7e150c313887910162ea466e8cdb8e9a0e3a5d4c5430a824ccc2858cda8c4b3c246dc853f0a8607940f685451d3a070c0c98ba717422e1c5d4874f254e18049a7862495cb150c5728ad296434d544034ae59c46150c29f8b2d0a8a2c845728b2f0c021d2c315887710f21e4c405933316160e5c14d8e9d147e09cc3164ae5853a0a7c14c8b0b147e2b943a7820d072a02ec40488010f264ae49a3826927bd555629f854500d20194aa9c3d901a6118aaa8d3b10dbd553eaa7847f2a9a36b2aa7c4991b1155362a185412a91552e3239302aa9303e423a447b875a11eaaa3c2d9047514be3aa852f28c9515e365818106654ece3a186af27652afe55f945715814a5e3a99296aa8b4f2c2d9554380aa0912aa0c245048e181433e9406aa7f09a47bd553daa7a0b3c1688f3aaa7b3d0416c8f56aa7715b4131527d8f0e49f2949c6d5252554e635f84feaa6f160491a47dda7ae48d215bc7dd056d54d602e809eaa6701d405155319f9254be2ce804d048954b603a85b907f94bae2dd827125d554ae3608702aa531674a0f55278b360f942da5525a4b61da2a2cc69528b1497e03a85b924be0ff2a8bc035005e3cba724cd952a2e0b1c7245517aa2e39266cc8e49092236baa8cd25b0f6539261c2838303723922a8bc58d007a545c11e87b9102a0ec41f38db489e713cc9834eb789c62eda6fec74f0a91373e6e78dfd1d6d0ad62c5863f04760ad43eec7dd0f613ade6ce8ddb070a0e0c24d84951d92549475b4dfd9b9e37f4a8c4e4d8ee620026fec491093237ac72684971bf931ee0ff8c7aaa4b06ec72455238b1a00f491a4dcf9b9e3a3424c8dd6aa4352a442a551f8df654762c786729b9f373c6ce951989323612a8bc26704ea364c7178dba9b9f54546f38dcf2a2e099ca8c55179bce39dc16383851c62545c72c55199c6239626e9c15500d1373e6e784991ba5373ea8c84991b9d546e19f8bd49b9f38c46e75519858e0e141339517861a2f4a440c80b11015456706951509323712a8ace0d1b1600fc23f8e1701f204a424881b71c35544e3a48394aa231574a6a4f198eea205a6f3cde7070a0e1ca0782bf0c9238a470684a31b893bee92a82449bcf0a946f3858d0b16533a6f3d5091bce38fc6f88efb091e543478c550f8b7617a2a86c385070e372aa85c2d9299d54261c28387281d3aae02680689bcf0e141c3940f1d5638fca848de71b0a12142108deaaa133aac71f9509091a36a2a84ce3f091a127c2108ef49d570a941c283871d56503ca6782d91bb53aae71f8eb1074a36746ac859d044e0e141c38389057a503c15f801d1bb618e42b6803904ca210472c87b110a216ec2e08ec3082e3aaaa83c0e52921541613b9234911316ec444550380ea13a41ff550187d60ec2a7fd2910bd153f61f294d6a99317a4a64886aa9f7029428a9258a9f3034ca4854f780ce49cc2d954f59b3a09a472c53aba7562102a79ce5904d6108c76154f180ea0ff2a63c5bb0b72399ca638ee49b4b364ca638da4a9df02949f49258a9db00e4a5c8d4ea9d708ec9d583b0a9d300f40188d54a9cf191c2bb54e58ada0992a71c0eb01da381471f8e16a9c301cc03a8e59298e3aaaa6fd4df0b0215fc70654df9d7a163471047a58fce1e92a6ec3eb25dd536e0788764a9b352043e8887aa9af013c03454d58ada19b2a4ac6fd2929534e0068019024d534637e8672a99f0e141c38ec91b9639daa66c0730145532e42d85b2a9931eec91a54c7870a0e24a62c5d3011e0992a61c4cf0b6953069f885b4a97f16ec42854bd859a2102a5dc5c107f952e6017802d1b8952de2708d24a96b16049ec8840a967132469a54b18b1652be167823aa95b221491a54ab8afa1a7c44c54a98a7a03040ed54a78b163c62a52c76f0f71528e1c483830c6a039415154a18f860662a4dc07529171ee43c380a4877f166c1df548580fa17041ff4e5180ea0292726c1bb070a0e0c724c6ff06e538fe1c283871c7b040c32982c49c6b38dc0514e31870a0e247224e2f870a0e249df4e01836a0db26e5c649057d35666ac8e009b1f01cc0524d59a91638c471e82cd058e372c71a94851ab20c1c7248581024a06d46c78035246a38bc71bc7850f6938be1c28389030a06d46c780a500de01cc03a8e2f1c7e174c1324d59a90a522c7188e3d059e39441638e351ab200bc71b87b9246a161ca518e4ca90b522c7188e3d059e39441638e35059a372c1c2838306da0dbc0da86fd290938de6ac802f0efa2054a4d8e370b1a5282a4dd48b1c6238f41668dcb07060e1c1848d59005e053c1678e510086164ca4d9264a9471bf433754a187d20ec271ece490b0238f471b803d10821ee4a4fc815293b0f9c1d85499836e48b2720c6fb0cdd38f66ac8e4107b239242c08387070600bc42087b90f661df442d8e3d0d320c240a794989c7b0f642da859b1c79526e1ec949980d2013c71ec3ef1c79525e5b58b69067e2de2a4ac38507060dba722c08304b939061c183871c820c24a4a92650832010c72284951b95525639287330b261a9a720ce49029e0c1c6ac802f10821ee43cc94951ca2164c337867124ca191c02180411c82372c6c780ed023606340c78e350dfe3912a4ace49060e1a7c0ac549387ca166c02783c4a9230e241c182a2a91f03e4093548d95e62bc6578850d15f1) (ReplayFast.packedGroup 6 0x187c699840d1d7648d43dc8787102a5334aa983b09cc300d42c08e609a6714fc2a085151a66307a72ec4692af23744abc840f081a3972730c86b0f76541272ece651cba1214aa68e609c9f0a4c1514d4584ee09a4736485d882211a2409c58f0dfa55623c4c0f7024111a642e846910263a8c7278edd1a8a01d42dc86250af61e2436785ed10d220547678f2324ed1e2642e846910263a8c72786250af6351476e80750b723b3c791853f0a8214cc0c280a50f12205c93bc419293a3842767c53f0a821ee43da87871d9d3c8e3128e4f1a8a15eca824eddaa9a3b7423f84191d5d3c761f588749d9f219c05285ed030a55aa727ce4f005635fa727c6251c9e205c3dd8ece9c9f35fc77786251e46389c7278075074608942c08765246a03a43dc87871e3a010ca808ec69e471ec47674f1d825206140524ecfaa6e389a727c04d1c9d3a8e409885d08d23b3c78e8ea304e6389a78ed54d1dfa10647808f2309163b1a77ec1b90a7e1504ab64ecf90ba106413b827910ba11a4aa6853f0a82384470c8e0b037214cc37f848b1c59351620c80351a893b062ce85b29a8b00dc7084813883e21722dec5c904c511a642e8de508d210646ef80370c4a15fc1ee83b1083e37ec03a881310ce14fc2a085bd030a14cc3678ec124b116f620f8dfb1bbe00dc312857f07ba0ec440b87891d820292234c85d1d9e21746f285bd1b9a089c1d186251e1215fc01b869d0762205420f8dfb0b721eb431c930308d237a234ec3eb1aa516f620c8ddf0c4a354c01b857f1b9a089c03a83a31e12351429a804d07d61a741d88dff101e2044aa5925510321d9442d8de9048e0ffc09b80f10b6a16cc2de87452a813b3e20c8dde8d3b15f4026802b00ea0fac1d8880f1022495440c885b048e09141ff83fb0b6a16cc33e80c10c0616f434e93530861217642e8ecf1dfa37ba784c59d1b993bf62498dfe9dd30fb46a94ed5973a143c6864ecf90ba3b3caa6847d09263c12769c59d1c753b3e42e8f132a9a120477c4e9d8b3a391a42ed54b1d3a21747678ef908fe3aea767c47d2a96388e2488eb49adf17242fc485daa9618942c9804324ca0f6420d83ef08a6217476e847d1dc52176aa58ed308fa3c046b78ecf0af600ac027859b1c46207442e83c49c47209c711485d8ef62174a6195549c471e147114ed380ea0e8caa58ef91e1a35d4769857b0b72013c2cd84a7078a207440d882707fe3be42348559044a4c1274ece9d1bdd3b0613b8dc89d3b552c23e8de89cd300d491a4e2390ce388a725c0f70585388e03a85b92a060ffc71182771c31388e03a94fa9beb3f9c7444db98b92163c37e8d7b8c6a17e2312d3551e121894aa5847d1df90f0e02a85a307852ea629881c091370bf47f346258c4a3ba478e8ba88c4b35ec6dc8f090c4a226c0aa84e92ad136e678e956691371894391853f0a861cc42a086a7113652cc694489b8a7e150c2a084cf296d18967258ec10c4a3c2444d957a8c4b39a47118ee91c963b042dc86250a7e15042108db900ea00dc76a8533030a4a9c6fa954d03723bf474e846704f249dc1ff4ed59c963b042108db91daa1bfc78ecf1d0946122cab4d5691be93b563678e4b1d82388c77480751cd216142dc85d70c4a1cac3918e9d0e0609e4aa585ed1dfa218c40c846707fd392e20c889b1dfa392c78e84871e11226eaa6889b03e607940af4e4b9c96164c44d862503e607942538ed502be010c78bc3ef24c939a678b8e69083e3c2420d8ec12a9655ee2428efc9cd33c5c78e8e691e1255ecaa68efd084a122c760557b9e3a37d425184251d8139a678b841b1cd155be1cb83769cd33c7424e8ec0911309c44444e238a8615047118efd0a8a39a4205801d08e939a67118efd0ada4c0a711ce23082636e2711c4111e2e388c13b8e69081e3a7478b80930e561c8c0f281ed1e121c1c0e186d903262d7a734c03508223c5c13b85872af239a4039956f030a49f405255798a821514abbc08f0ba6102aab7cba90a7e1504242848b2ade3c22abac39706e155ce07b95718c920b0aab7cf1d2adb1bfc299556b8d9e14caab2c0170161226e44d8e4b0c4a119c29f8541097a2cd244dc7230e6255943538df5113655a6aa68efcaacf1064760489b8a7e150c2a0889aaacb126c78e556386320dbaab0c5430a8211eaaafc5430a8215141e783d10aca005c205555d86320db2aadc2f306112ce607b8126957f2afcaad8b350a362ce2aadc50f0a2a2cfaaacc6490ce54f7e06093deaaaf17d42314ba9881a3b02312c62517524d5620c8ec126aa4a9c6fa5355aa9a4d525d4c4530c3e3c245d48423083a104c78b8ec11dd21614aab85b92ab2145c2f38869102a13441d855598a7e150c2a08d2509d2127c24e8efd1bea520c78e4ba99e1214fc2a185411b72556469285111a6217d460c8ba91e2d5566784850b0a8615042688cf89a57150c2a0850b1a55555e01e8e22a85b0304304942ca6ab11fc77e52a78946123478e8e4baa963bf2693c74d0c020824609cb2107292b963a59335268618aa312cae50a7e150c2a2862518363064609874b0c0218ac43c880b26660c045fc462595ca189478b8ba91b72039420e8ec10b0a151429f846307b235ec7118e4b005e21d402692c12aa92ea613b8e228c4b14fc2a185410bae108c20f8f090602189419b8ba91a5a)))) (q (q (ReplayFast.packedGroup 6 0x164c2154efb9df61ec2afccfc1240a0f7c90655f78e521c84afac3690e0d1dc601e8770aa87168caa155f3906210c2ae4d5c92b8d575607f95d4907720ec40155f181fa11e23b8c7711db949f601a927d299957be7a782cd1f1957ae0b393fd282d0ade31f82b69ed30b347b4553daa7a3d441668f8e876f57ac7a6419f876e0ffa0cec19d0392067aaf6c039246957ae1668f8aa22b06ec1bb50eba2463d941f5910ca0ab445482a82d121d557a62928700abcf137c58755d9abb22d0426a8d3cabcb2c4426a8ce6abc7060419a52c1a58201b2af0c04d2b65577e2ce952f2bbb1c2c2d955dbaa7a3d9aaecc4db09a62ceaaebcfb31f860f747d555d586360b0aae9c4df09c23442a29c4d528a53c067808066aba3427c8d690baab9f11e425d55cd8cfa04cc9645565801a5592ae5cad7098e2b4aae4c4e1099e3062860c2d12181571e56d8c2509923072adbc03f2b6d1f1e3e38244903f1f0440f929ea207440c7ad83db1eb9440e1f183e9220557161ef95b2ab8700b47ad55c1863e098aadfc4dd159d56f68238fd505a2405aaddc061024147be1f283eb23dd56e69398066ab6f06d409095b5803a02c2ad9c03100ce56c69608874ab5f05d419855ad861a46e2ad5c8151e392fcead5835106722fcaad5cbe7068a300a2d8c59d0b6156a633286631859569e07d82c0ab4b00c41f5804d2a5e3bbc0335545aa8a0ec2ad1c08b04c1554e0179552a45f172c917489d8b0a2272ac6c68d2b1939266f38e48a93b00dca4e42b5859e0ad2a2ac50d28a9536630194d8a8b71cfca2d54258d9650929a5c34926954e4e104939297f74c7c5fd54d1841653429aac50f26a9541601a9504a52f0e1494b4d2b8a2e34aaad0c58524b152a61c094a8ab3f08249a3539f86be4e7a9a4c51326913b762c68edcab2309c4ac8559d86a64d8aacdc02f2a6d545e01e9516a8f71a34a3d54458a4e51129e2c1ff27894bde10a92f6a6e7149c9b952438a82490aaccd5992b3626a419e892aab370cfc1ab8910ab3326644e4834b1225565e117822d2b2b0dbc1bb959382ea0cd278ec57f1e39564603985bb04a954d61d180752a6a1d92ac7c1b9025156362ba85732492009c1e584b8ab170184094540d8d2a5032ac4c67d05d120be2a4882f0861561e0bb850288df1b0c237558580b20f42ac1c1e703be06fa237c17708de149c28155818b96102aabfc52708f155f62d283d2aaf71cdc3978543029212e4ab6c05703ed55ae26884d5147555a6ab38d0f09b22cfaab3c4d109aa2c7aaafc127037d46b624e84a3216942a62ce8244a107420c16782cd2151420e84182d923595556aaa91bb05b24212aaac2cf059a42eaaa9d4ad00c939267248d9c91eb4f8416148f391e623d42bb554f83fe08241028a2c940f281c2648a1aaa8f044c5625541aa82045c0888aeaaa832aec0898b6aaa03119c28990ae97f72fec59e8bfb098634baa7dc2a705b94e5630080bb1012201c3c9883110e64e5406d54eb8c2615daa68c0b924964cd29ddc2010e9e4eea441c74f1105530e2f1873f0c5152de05d8601086125fe10f897ea967020c131546f8e421ca438053f18ea21a9a9e5c60115c94d560b3820103354d4e16c82d11c0d4bbe39581ed06624bbc19a530589aa134c44c53038c9219b2977c1b5261949de2c785c924ed4a9e28a8ba69ca710341f84e43903e1ee271dc41b1e193646729863d2a9a390c2348d91254e38ec24284211c8d4a9e213847d1c8d394e24d84831ca549fe1f78462a4ef1bf42fc524d836a4fda791c0392a8d3c260da81249ca7394caa58e429da7219c2f34e9d8b3a3c24729954b1d3a390c23f8ed29e131674240849b1e12390a74ec59d2a96390c241847d08d23a742138d909e13553431e4f01848a3bbe92a87769dd300fc0934ed7809a16d438582449bf7020c1304de58b1e53426efc77f10413626017804d28dd34e6aa78da08d3b163c338463d88d2362431e84231bf518f62348d891dae18947748dc9044a379434e8dff0c7a1894784858107461eb440a8d391bbe3b7601e83b09a7311a420e8d888d3b11a46c486250d3a34e26e8c8150761373601e94ea8d3b1a7476e85931bbd34e66f286251b9216041128f0908d2362469c855d0b26377c1cf803d0762203c40b925510a21eec7778dd12a6e09d46ec8dcd0476020c131826105020c646ea82ab04853bbe2c0927e9bcb16e42dd8de52af2374276ec3d90d3a377c767c04124c934e669c8dc908d236243128ecf083a377a76bc4131bc93b3e11285811e120e9401e83b1101e214431c881110b64bbc34c86708c7b150c2a0863d0c7e37a423d8dd49d47082c9264e6d845215eca5f4e619dde13a47804d339a662ef26a2c4690846553c20d8da08b634fc42d84545853e17e2234c4690a8a372269cd54b1bd111a62a28469081e387c69c840d1c2134e6aa684851c3121769e592ee8a8b11a4312885d0a8a1604abc8d451a7200d491a87b9102a0ec42068ec69cbb00740904d3987b2557c1f08ed6912f013444b45459cba11a4abc885d1a8a00d431285810a8a061469c45459cba11a4abc885d1a8a00d431285810a8a34e66c787870f7254122a2c46910ba151472e4d339a72143c69f45458b7601ccabc8d45006a18942c085451d9e54122a2c5bb2af2351401a85810a7e151473085e90bda) (ReplayFast.packedGroup 6 0x3f74b2256eda2465bb48224fdd84f209bc13a8fdcac8b59147f0826b2001591613b971ca65b591493c4895912a4cb424c847f21655ca687e902504d245da6e6c58d1b995c9e247902cae4b3f6c13690beae235c44133827320055bfeb9296ff20c15c9624584a320b157c6af8934e965f12f459753458e964d14314534fa69e5b5ab91cc0b276a2fd2b90cbf51106302ab8fc27320155c76138827921a95bbeb77827104ee3d52b8dc5a5086e1872b8cd34f26c15c5e79883dd1e695c561f583df241d4d3e9a796c6a97701f4a5d57138906125490e50af8936124c24090aeae23435c1368fe2ae1f09cc1338ff09e53099c794570d84da3d52b85c05525c15c2623f911aae0f162489257058b02489ab81c5850afe448ab80c5810b0e16349024fb99f723d147a5848b1ea13ee6b8084a3091a3ee2b80cfab091e3e8ab7fc48d22355bf601f96a09047208c1fe56fba20e414c247910eadf3135c25f8a08adef130467d56f5809a554ab79ccfb09862c62b4bc33d2d2d5bc6011822f2642060ab77cf2904d63c9ab76c269232154fe79b953f1ec95bae026929b805e4a6c11d56e9887a4ac2b73d10d2306099c8e452c188fe125c7dc522190ea00c496051fba442482424091faa44311fc24b9220ada755f4b6f801908f15ace13b936ead5b194cb5953eb80723d12051c5bb04e201cc9f580a2a587161496153ab9f36479487f91c900624eac78e4cada76a2b325becb7d17062fd41a38cacacf75ab4b3d4b218e9a2c849b14b7d96fa0d4c19e8be896fb2d4419d8b7cad2f059463d55e5abca136cb69567bad2e59eab72d02504ee43f2813d02722f209a487f56e381fa11d2b70c5af0c555a4e598969309b6130c67f56df8e5e1694b24968eabe308341028b188e6b1cdc39a95f0adbb42bc245909cabc31634af056db8b0249f2b6cc9250a1e2842b3bd4532cee2c6426b8b3cadaf1d341ca56d58b1a1dc2b69c4d316195b461a9838ca6874d0c31356cfa05e5b361ef9034ad971674a5a56c995b6137c607527d84d249f2b2ed3212cba4bfab63c74d0c515b165cc84e1157956fea3084e12b7d5b0e1d483a707e15ab6b4b820503fe2b02affd5ff067e0d5c5bf55ff998a0cf45dc41798e5205e4aff83348ff31cbcb56437d86fa19f415388930fda1fe40e7d589039e0c52123c055048d4c5698a8576ad830f1c25d56bf86860d145c856bd8a464df2b5dc0bb0172312a3f4c7d70fd15ae610281fb149d5ade210897e99631abc65856b590da1b6ab59c10308f15ac62908700ad5f1d0441756ad886e502aa56d4ad00d15aae2dc928cacef136cb3b55ff8e6e1cd407d95fead5342d488e82cd23695a9ea548808ad4b15ac2b8861cad472e2c659834b19d15a8607c8122ad3f19c438050f3a0be0b44879569d8c920b02b4dc7470e923392aa3c1172a8d5a661679086ad2f08341008207157531d663e8c770a1a31d2b4ad69507ce0fb47c85695a38e0fa47cc4ced86ba33b2b49cb1709822c72598c4d909ae12fc5985691a81a4b8ab47c5a5079d087610e854ca8a3156cb4752e3a8a24b8ab1ed6472c792e0619c834f06a22e02b3dcb0d03f62e2a66fccdf098259ea974d2e90b4a0fc25d5c4c517555a3e2ae861cad1b1614ad947c383fe0d3cb3287c303295a2e1a78351177d2ef61a783511779482e90583df23fd5a26040807f03ed5a1e02080b0ad0b003400780d0ad0703fc18d82bcad03015c1e9567f8b9a0982b3ec08b03ed59ee25f8cd099bf337c26b8cc8acf32b0408b8af2acef135426c8d0cac8b052cb2282f2aceb08b411789b72bc62662b39c01707a559c609682f299871abc661566f8b9a097ab36c34f284d59ae26a84d1159d59a64a0893f0aed599e4188808ac6b006c1e9560984321174306860f0e421cbca05854d2c1258d2b32c1ff069e0e4ab31c0b9179559862b3856d0c39597eb2f8b49067a2f4ab2fc34f06722d32b03c7e72c0d568e19795a3066159760be8260acb3596417947a38a3a1e8ab1dd63b15b61354612565b82ca0d0c968565983ce0cd2b2bc3c7096559562e185f8a9d7185ca75565396b60d5c615565186ba2d3ab27cc070982303ab26d64d181e136456d564d89b6135c567564b807e048a5fcc4c717f1592625b84b302920f4ab23c3ad075212cab22c22f075a194c2bb48dd91b223742bb4951929e25442bb56438d7205bc2775641ac8230942628c1cac8313742658c18ac7f12fc26b8c1cac7b492425c563b89b658e62698ad6ac6f191c3385635879e0f4ca3980192af60694094563382ee11e2b18c177037d58be19f86b12c5b197c36f562b8402293ab14c5250a09589e1b48702ac1b12e4b0684b2ac4b021c13056239a2a198c63e56218d5e059c3d1c6df0f460662b0fc66502b158760bb85270a09586e294937cac33007400c80d0ac2f420c82a83e52a79576e088811316e95556390872f0d4d4c969928548a107555484196172249377e02794931bbe019aa9ed53d2bb5585e16882d921e158561b382c2ac27207caa156119ec60b3c7c5560f89b6136468855d3aba6342c2718d3cac1b051423c555f803a05ccaaf560b83ce0bca3bcc1332b111da63bc8768ac1300341e95607854a5622841d55520b941568419054ac0b1484282560386b22e32b00c061029957fe07f81f6abfb06040bc8478abf7)) (q (ReplayFast.packedGroup 6 0x14d407493d701e21dc46f741519b660e8c03a853527ae05423b8ce83008655cc324812906660da43394535806a01dc112876f0f72566c312415188d236ca03dc0770b1a55843b84077844a38ec75d839f007a1634bb28d752f723b8c03b8db308d201d49eb88752f764d3203bd7b91dc635d4bb28e3b1d76163401e839f044a352429a809308463c3413a88751d32203c40b877f2f760394034968d029e080cadb8def27ae05443b2807b00ee2bdabddc04d1b215ee6abc8e6504d609a478684171b655d9671d8ebb1aea55861f586249c7710746d982771c7553ee07293f6a7af03b40758e832ac23be277dc7430bc65d949c647c78b1a0fa43b8454f80e6095677d85510a9e1f1c12a4efba46a1f7c3d885550f8a09523f2c5812b364f5ca9347df9df648d20e7c2a70d621cf433081cf0fbe221ca7d84950dbd073e3f287ef039d5ede05c8af6af6b1a2425957b38712186439c57b19e563ce41678f26af5f191c96e54018a4a5002bd6c1412f57083c0af57a9af421b722e3c6c30b8e14129fed3fd0dbd5e9e2c9866a88131b0c2bb84090a095e9632286472b0d5e8e0c086cb06615e86448880b07254a8634492a0a737164c93280130aed171e1d5858f0b8d1b1e0c0939a8d871b0c3638576af3f010c932579d8026008c0914e5d801e39721fdc53d0a720fea2e3c5c70aed18be40d83be8b8318bc39c407d8a7a14e403e85c108015e6e3ac97998d121a9abcbc7bb2a095e5629c85370a4e14b46815793a4be1994945536f8b764dba721ce43077d0fee40e8767104e203c1fd800307615e3629e85392f195e4600c92fcaf1f14f429c85b907f10efe29e853b077d5e3603a83faa62b0e9c1d9931487831d9ca494169809e0f0203cc7c500f2095c0b48764af1716e41ff57898cce19a4a755787870e1a2c39c577faefe0b641679080af0b45f48c083e51ee540567f482cf20295e0e6088bd70cc2303abc0c69109715076190941caeff414c16890e8aefb4f8415f5623ac3e588a4c1d61f1456198c4c1561f8cbe587abbdc64f0c961ce2bbcc68d0e72193c25d523fa47e0c5abbbc6450c861ce2bbac1fd06be02740cd57738d820cd2bb8c6af0a221b6abb7c2092edb0d541c952bf83fa4afabb5d43306254cfe060933eaed31e74401838caecf1a1c3428576aecb1c5436e546b841251ac06d576385520ba2bb0c6bf0d761c9c9f886692c1a0f24959575f8ea21c02baecfc705a23f7abadc66727e15d66257805907a901b634484b880d701b4000806aaeaf156c2af96492c1a11e400c83d2aeab0f3cb4797538b4e1ce2b4fc55d0ada5a7aba4c59124c9490e92186bf18ba1c02b9dc75b0a995cce08f811d07124cbc0fb8173272d5a7e35e969e927f5d2414a893eab2f070c0b9840a98ab0824b8c497398aa0bca49fd749071224fc29682150a7e153438f8721088a1144ba8811d023e25ccb23814128164b7464f932f24d251240bb8173260e15b4b994973842a115c296893f2e9214bc2a6844508a25d4438e853f2b2e25cab9ac55b24c9565eba8811f023a5cec1b79597265e056ca244973842a15343ad87210e3e14bc29f92f325ee070c91c923712e605ccb9a829300b608b49cb57498a5a5be622b897f08b20a8aa3fc05707a125ce33796472df227aca3f89732e92274aba8d2d9037d5d3e1048392ae9b08243a6974ba72a0e4aba4c6650a22478aba3c6030c521f4414556e18e8a5b82ba2c51108ce4872b9dc3ab074e15bc2b085f9085558fea3580d88f2f00e411d8797023558d68ff848923f153562c794d50bf1499e3a493909993191c239493f8a5a115c10a853f12fe1534297871d0e4a1d6c2228451083a104cb5e893f075202a40578c9f248a5cec9338057272d327e2b59634927f1c7ca0587250e3a1cec05680932c7e24fc6648c9f2e875d045eb8bf506a23042ba0d74118c20d5463e5741869a0d6c6694c9f85f65d0464f4cc9815a02a405780b324ce3324922493f927e22fc4b789cd13560d3405d9740ac7f5be4ba195972d2a58fc66f834d06aa2602ba1c0ad015202bc922815f24ce047499782a2a4cf02a4933815ea8c71804b8c537fa6fe0372664c8c10176273a64fccd1198e2fd46648ccf19a6332c64f853d0c0219ec357837f28c6530aba0d39115362a5454f8a5b0bc65cfe300938cae7b02eca3e4941927e2504013573ba8e656140af57398ab615942fc573784de43f2b9ad68f079e56141e8856500ae5124b99c2630525546e5e9951b17c157ae0fe835f013a57aab98c3510e865544a25572f8b8a17e2a1bc33b04961d34301972f0512072c0e89436ae5f1f4c95c87f110020c5c0e49360ae5b4f7c217972b90621f629c6c74d271a0e3ab81c225009a5296a528234a4cf02b493356a387525caaaffd5ff2d452e2628c850b171152762bf949cadfb1634b8156f7836e5bf2961c5d725855ae610196b8ad371d14b4d56058d7e58129d2c609274921060178840aa0b161ca82561b8d7e586aa3dc14528f551163639444a8570da4a155535805654d2973d6c325cd4ba6b6192e899ff5bdc68684bd19fd572e21b957cab93342c682850f1735571eae395c92b955cae2d2857691f35cac47c84cf13fd5cae27084c711e5409eb229026adef134cb7b571d897a13545695003a00609dc13890d6a007400c1358fe2ac8b) (q (ReplayFast.packedGroup 6 0x18049ff8946afaf1344b6189d0a3bb477423f91caa05b12f426188fa925314b449449d3897e274a5e2cbc5205a120481954a1890612648e14995a9425d3a46ac93d09b614b446a48bdaa2622f2471c3a9075a24f4be0945911c6136c4ca57d5af82136c26a852b14395f4e35787430dbd5f3e04e8c7aaf7b07b439c55b182ea0cb2236c53b0a7211b2200c00b105610029e7c225006a01d49e754c98c3e10b4231454f806a153a4fcc02f0b0e53224b2c6030c0227e4bde8964937f56c403442478b46091a4d6d7d3137e1344be7845513595f4e22c97cf917a0a8c22b89bf08a65f3abe8c0b904160362925c20b24961522be7c4d11359075e1a481d6af9b180c9a252d186b24b4245ec29711795f2e7618ebcaf9316e403d57c784164d12a0dc13306fe1e9ca0d57c587520eb429d853d11e224544f65355a67a4d52a3bc5e328ed410e89082cd236d405680a8a1d0e96289280ac7450e8e286245ec29511793ca67968f291e4d272e80a904293870eac1d69538936b147428b8922936309e431648bd853222f2474c1170cca1e8a45ed7bd117a26d447496c308c524f61d483ad122b050425a48e988a25ef44d889c30c0202ec4d6806311d224fc48a97c313964ffc49e57c38432271e3aa852b0a9926d64e188bd138e1d2c4da89beaf7f0864b9d49c7917a270cbde89b101760e9c1d489b5137e082c06d8c9d07e226b24dad7bd1362180405d97bf01b611443c58793135a20b443b93512dc226d44e397c18d12591abdfc1fd0406245449f88e8af7b186c1d483ab019e110290dd21b091a42d2bdcc3ad09a2136426b84bf11f6287483f8a008ed71dacbbfd1e122ea09ac87d476baefe1dac88f577f84ce09d48c6576b84965d92a02c177280947ae1f291eaaecb18b49d393de8f7f033c3df570b85320982b83d571251e03fc09557038c9e11cab80c20f289158c61079630adfb1ac4bb556bf8d7e11e2b46d09321fe0b648f4567dacfa0b5475e567dacfa4184165904eacfb0b2416b90f4ac032b2c26f8bd6ab6f1ce427c8ee2aaf355e427184dd15e555e663b84e115d9558621c9684aa8b08042879324aa570cfca3b550b8a360804991408d811a102a5e9d77f17a5539e1d483c929ce402a2e2c5c30b8a1ce2a7fc3c9265b1a5499654f58b1e53ce3238672a9c3576c561811715e934b626a8d2ca99f051480554cb8c8e11e2a52d7012dfa44342bd910aa92f199c33485768aab1ecc2aa94ca95fb2c4c1a28afca7cb4f94845849721294f9624c849b23954f5e3ab952aa75f428c249909ca6ff098412e85d106614d8e2d3868907ad4d361eb856508154d0e34f9154a563417416490f088e30ea41e48145096e11c42bb51838afe1674aa2508982960f5a83fc14120171a2425b4f138402143c2a4485d87d6217478e4bd397a6443a3f9c345054e50443f9868288d7013c1d287670eca11aca494f0d886a4ac277cd2730b69023e04785d304c13b8ebbd84789d93164c3394ec3859e0b5416c907e9d7b3af416682d3233d3af684a82c721113aee1048353013a4dfa758d35b01ad1e9609987a50ef13a6619e93629d1b15742b686729703525c5c096bf16f53a0e62f8c6f06762f82074c0e908f139de2b684789ccb150c9f24e59a7c20b120e5c14b0d2a0bca06ec4b107ad035e06b81cb01b939261bf81330f51391e0f181f102bd38f63a181670a2a31ea641c4230e0d13c62a48c8309e11c4e38983149c771b049674e378ab6159c3394e1f86b64d7a706d3432669073e1a281ce9c030e6c109852d0a9937be0bb961b0a524ab420b81c29bb70974043967c9b6707f49d74d9d8cca2d126bace491b153596b0081f698a33fb4133900a97a75dfc8d482cd21452f462bf9706978b11fc24b903c978700d411e8e37013d2f06116829292732ddc0de4935a006460c886826920610916a9282449263383449c8bd318a2538401a89351bb624c473b94cf05b22f12498cd59070e0b345e0893117a124d67068c51006a53845e989391ab2089c1c28387281e39dc5e08931126a2f441568ebd1aca0134a9295289263089c15882a7047e24c4a524bc1870e0e245e082a71785314649c8385070636746f38dcf1c6239dc72c830d1c023a325e9ce0d1b66367471894f2978b0e1c1c28e3d1d620e947068d591bce00d4a7080ed2e06359249cc9391b9e36cc6ed8e0d070a2f4c166950a927331447068d59044e0e141c383891aea2f1449c823f1bde538401a940f17a639dc15487650f62537c91a4def870a35d47068d9d1bce39dc6f78e8d058e2f4a6f7c385070638026bac385070635d46d98e8d1c023672628c385070e2f8c6d98de71b9e314473b4db39c1a024c13b94f51c5e3b0a628c387070a2f8c6ba8e8d1c1a0e0c628836d059e06d47648d9d292a09dc7614d759c1a09d41338ec31c5e39626a4c58729fe54123b8c2050412290a23ac5bb0bd9054611480730ec901de03b8e1e80f7089cb85407780ee01ec20e8eba80f701ec6ba40779aea36cc01a8077044a150c2a0877102a23c4c2c58d491dc655e47328073246a1ec42068ebb073e1d9424580e908ea3be26a4c1511e26162c6d9807507461dc401a8077044a48d43d8876527ae11a20a8c1510ee301347234535894e524a0a8cdb30e5607b40a88ee32af23994039807b1d76164caa58ef9074a) (ReplayFast.packedGroup 6 0x20c4a1580d9296e266c04b827704e2166c86990bf12de09161568244915b242c46188cf117e22b414a88bb040a180448e85af28da23420fcc45b052a116c4858451193e0a642b1801f002649940588a0303f23eb44ab89cd117e245c4ee8dd11355255e4ab88c313ea26bc48d89f70e9a02742d796cf1d75255e4ab88cf117622bc46886010b5e2c824abc22d1f76270448989c50c02248c04e85af12ae40241358fea9f7702ecba68925144602749334fad8aea158c2b8856b1162250c4a6893b2cd2253c10487452e95280e19b895b116624ec4898347133122ce5018909067a24da0fcc75b0026007c05884510ac649944858c9f053215d401185711f5a4bf47dd854d2f7e07e40ee81e1178217ec3948503081610ac2eb9015269e22ca501c33b06a62442459d79d0aea008c97e892511fa280c4598a10a02b5e742ba802325fa244c47389b3116626da7ddc5751216114464f875b1f5a14ac20f8fbb0026007c0588575045e158c2b8856b045a1c9c397829303d20cd41b99599204e59a425f89449f7715d42b186730d4d3eb6344806d2c1a077c28f854c9d7b0824b6b4963927627241a4899892c3250c19d899c92bb25344e0833b1349256e117822d065a0cbc0f4872917812566009856324c9255e05d9463122627143a292be92ab0824a31492d841251f405997190bf62f02485c0cf0c362f02481c6b902de237e10187452b9922ce088950088b7256446f890b12aa24b44b1895708b6115c22388b312ba256c04e874f120525664b1896112b23af4459845909a2257275ec0d30545258646f890b12aa24b44b1895708a6258422a84431166256c6e8c09d2e79237e6e888df127e257475e84d108a6256275ecdd111be24fc4ae8fad09a225626e8c95512c6255c6e8838d1d7a25843a684d512ba116422888b3088a25649ca895a9f5b258c22a82a29d7b115c26a895c9ba3258c4ab8205041a07fc46f895d127e242a609c60114570834b8c4a258c6a0a8a510c0e50161287614f80b092ab24b44b18957069a255250cc0932d2d284e1178a0fa3c643ec167919892c70c0c4b1830109b6237a505c73f0bc61b72389c2a70e260ba2504c73f28ed28161178ebd220124a60c089289403158c2ba86728c2b185414949fd860a19ba372c74928d51b8e372870d0dc527ce1b2945693db0814758839493d70dac96749e39ba21f024edc331065a274e2e88dfa93a32bd42f18af8939f343c5cc85151a05270e2ce85810b691a1e34385a8936b31dc4418c60935b1d0caa8838e9313168c03d4983806222724b2c497090247da4afc493092211f48fe49478a26147428c8d36927b08040ff81fd151d24a6117822d0d960cd2491c1ff03fa22ea48ec74d1825246648c8f9107ca471a48cc3df07ba3e6247fd3952dad23ee3ac86a691ef1464b2d48f3adde54fa478c7290e0923b61f591868f4f02e43d3977491c7098419948d5806226fa462c36705451ab635686ab0ab120fe39387048e77072491f43a78a7a0e9a2b9c76900d115be10296d68ad35c3cb9245619f4a3eb41ee8fba8a0f0d94ad843ada2d20b3c8c743ab872e42521d4c397204d05ae0b5933a874f1824a904025ad6a211200ac025002a24f4be088f0804b0ea41d68015096a077c28396470e3e153449e97c111f6136c50e40158a0e15a41d597bf0ac200542b98a20802b1584283856907565efc2b78923004a00544e18a0f0a260e9a2b9c5070ad20eacbdf856f004a00544da83a782520e9a1d5c3ab11fe11442b0883f0755158625e83ab8ade24742b485070ae615841d583ad2fae28044bf82190a9a26b4b9d873b0e3a1d540ff8a0909fe282c33589fd06ae147432f97132c410e9e28383a7075a2156915909d090647da2b7c56f0a0e51b4471850728da12f4462456f8ad215bc25e8507280a15cc2b083ad0ce2130450e8a13261628ac4c197448adf15a4476893f140115a628385730ac215bc2b488d510aa23cc500891928da23da48cc855123a15bc2b485610ae623cc2838025074e00541d68123022248ac84e890788fa426a42ac8552059240e05d939091ff12fc26089e291ef136c50448e3ad86238a478c4d5140923b62698a0891c75ee44e848d58a8e15cc2b0856f0ad240b426a88f2918b130450e8307205923063a1946a907f130450e4507907e141cb6197b913b5141e25e8506917b1d34315483f88a2141c42a84bf0a7614ac296851f13d622f44e993490982059c41f89e305fe262422c844506fe04e446089cf03fa02ec3d448bd897e246242ac451098612fc4764507918a5f0449e850710aa2354494485590aa136c26988fa90ab287426a89028a0f0ea4b23872f07560eb425a81ef0882079c393850711c60dfc33b893d2f825f544a389ed11e223dc2299015117a28745098a2b144a259429b86af10aa212c78948bd83f60ea41d5844106fe138450789f31432288429c81670c021abcae688530182200445e895e91ef276c27089e291e323ec48188f711e25f1448388ed0e8e1abc2298f1311fe5174421494788a2251abeac52b127a5f04bea88fb140b134c48149edaf8227b426f84e3143927b649e97c111f613744814947af82251c26d84d913c5251e49e97c11206135c47648c5afae2804462852d12392316beb8a0108ae28142958459088a282c46289ed0176))))) (q (q (q (ReplayFast.packedGroup 6 0x459247cc5071392082404d80b901a6228c1c0822f003e08b40098929065a1f540ba8a1502c2265c058892b0a720d4c04e8ff5201e0b8c726838c91b3200495c8809070202e4104887b05ce076a452c7432e9e4f1445748a38a0e24ec4a988a511b224249e288010fde20243d081ff125e228c49b8929284e252246cc50712a6229449d874311f224dc1c788010fde24bc451c6b1114608bc480893303960bf417d8945129e133c46c4901813608bc111822d054e4594873913123360c547bf824f047e566c01780790f6123e6117822d2b61229649d822f045a22941ab832d02ea2422477c2e510a52296452893a91cf19dcb38467b8cf6214a3f6c0371b1d1f56117822d065e0cb4393960a8ef344a4861826b22891c4e04d822d04960d2489445078536026c11785630ae208b417a87d50e260a744c987790a0e26142fc89330bc60d2412591788ef31f5438982f5053a243c2b1801f0ae208b400985f9016224cc1af90268e271f5404d838106020c0c47786030e7e23e445a815911c202e433e82030e26239c4b486b11202074c38d88930fae1fb4966830f0ef1240604d86030172080c473896927f624ba473c09b070208bc1168929065e0cb447389768e271f54389890d06be24ba389c22f045a1c4a47cc3010606158c2ba866d045e008c116801311f259f409087138a0e1c4a47cc7d506020c0c2b185750cda23bc30f822f0ae208b447c85071202073c33085f9126e178c8f44901813608bc11689a7054e4594125894e91f308bc0118013024228143308ec3124e2404087905091df23e414e88ef119d23e614e897a91df026c05c822f045a0a7447e8a230406073c4d289290a0e0cb4508892502c214e428a835d28351f5617a88d3132e0c043ea829d144d1f564828203060628a404d80b911de26a43ea895291df1d1404d8603070208bc1168929065e0cb450a88e78d52058429c95cc8fab24141818a290136092c96687d50fce1de422dc2a713010ef60b288e8848b084c64541f99222027445c41d590624e9204dc45b03f2075404d82951375026e22d829908b60a5c0fc81d5142e1d3422d890b13e2180447788e7115208bc111822d11960824b9e97192e9a5d3c04d809d012e09dc13885e31012248485f90d3143e1e4c418942b253a52dc4d18979009a584c1de824491df07e40ea894a91cf07540fc845b066e256c4d188e713760cec4a548e7852a116a0eac45b052e0752456c8ad11ce24dc1ac891091cf0d041a18908915b24bc4b4834712191c4e389892f12d20d244c047138e260d141ad89368e27254c1a089a888bf050403641d591ce0834456845b121607e414c846303aa230c458860108be22e419d93b52e32178c469850b118e1c4c28c88ae8e2708b4b0d8413081a1244801445f88b608bc80a41d588b6242c117845f128625849da892d0bc627ec0ea8929285627bc287891a83ab116c485894312c24ee440087ef10121e4c40287e7041a1d2c4ce8a0303a2075422d890b133a25d44778713131523be0fc845b121615d411785630ae215ac0e582fb05fa23e450388ee9407116c48588a7045e088c116939101b6025c04d827704e242fc869804d12ea0a9c1569525048124b622d845f12c24ee4401886d10021fbc4048793276a14244858943041a0dec1c58537045a5c6449685fb01260274149891b016607a491b80db12ea280c4ce836f1f5a27bcb0d8411081a124449a4fad82de50440ed898b02a60bec4774a03845e08b4494977313de510c4fd496192160cdc4ad896088bf116c10683d90c02117c7d68a032e313eb61ec845f1f5a1804106874b1f764ee440488070f2620c4439929d296e18ac015857b26093eee501845a9f5b116cb9e8a03866e256c49b85e1867224ba22fc38b08b608b42f0973d08be0cdc19d8355140609bc13a8fdd12b626a4298841d21be124486b45e18c0208343a5822d01364d3c2f0827904ee09c49dc90bf1012201c3c9883110e64a74a5b862b2c26131c264889891cf135422d829511ce0c1c26989c4915b116c14c88cf08b63eb414c81f9045e0a544e08fbb1252256c5088337276a22b4286942b144d3eee4e0874f129a02ec4ae93b527221424049809d124a3eec26a88fc9f77083c7dd9750a02b24a44ad88c7066e4ed4287850d115e50ac4694fbb8046004c09384d3060e288a7d6c90b053227d271ec31105c60b949644dd18a2e15225e0d56f2ee60db250cc7432edd27de05d946a93db14649da433d917622e419e88ae93cf18049a7496f8a2e4ed21b9c9c10e9e289c4d2894d0ac615c42fc822d06e62494813851b1431255e117822d2b2523fe47f8a0d0a26248247fc5190a16247a456d6d9142d229619f893683f3116c14b81f88dcb1b944928a271c7a2842372c74d0dca24ac50a816718f51b962f189091c7a25220fcc45b052a116c14c845103f214b449f88ad1216229447f89f5138223f405d80630dca51b451148ff921608b447f8943135e23bc104874d2dae018c4f6880728d6024c43980b32dde2f042fd96c691ff1804475893b11ce080c031929d0f2621dca61852f139123ae104874d11fd229622d829908a207e449f852d115a242c2ba822f0ac615c4111856b045a273445289dd135659a447580bb0c0208243a68d27269e5b5ca3585e31012017c02e89e70f26) (ReplayFast.packedGroup 6 0x26c125801f0026430c1428a2103f115169dc844f853626620fcc22f045a05b499089112c8a409c7f081f90bea269414d938f133102fe117822d02da4c8445640bd817e02f40b6809b05360a7445889091296253496686030e961f6495c884b10de4cd478986290a1225242eb86bf259d02fe05e894b017e02f404d844f053e24ec484894d1d32200495c93df08c311244a1444f845e08b40b69321013624ec48488b11166059405c93b926ba200215ac09b05630a0415140bf817a08bc116816d264224da05ec22f045a05b4990809b017a268c05f899911660ad49dc880125724f7c224899c817f08bc116816d2642026c00f8013053602c445c964508020a744d240bd889e0a6c2308347089e026c14f8545137622a450b959d0c0650dc40086b70d6a4ae414480bf017a0ac22a2c0e5045a0a7c04d96450a8a2704301874b089226bc63693de8a8b08b41a39645040205949dc88010fde0c5c38a844901364ee440092b927be0a7cb8c89f48a0f0b3483b4461889e08bc116816d26422484456822d01360a7c49291290c06228414d89131ee24ee4a1b804d10021adc35a82b1257202f414442b1845a435411791652252088c8bb8f710b3a160401787ad0ab21dbc92d82b1283d113e117822d02da4c8404d801f002602c4b2282b506e624844578401124a22b4227445b845a5c7c871444f82da08b42fa90268803180c3a58c6d25990dce117822d068e4594800809d11760bd445b82a711690ad6009801f016208bc116816d2642026c140838b11662894813416d813608bc00f8223045a004c28388a308b623e42a2844f0da60dcc058964508c21b9439d87a709ce1d0c452824b0e261ac4400880322ca435480092b90fde21b401a93df27860c5c36e88a112360744077816d056a100c144823f22e2181420044618a0e228c1b98013003e1b4c05888f908b6026c1168461049640043ea8913013a22ea3eac09b0496229440092b90fde4f7c9e1844512351186369844f0a8a1fd422d43738da6113c2a2845b1146026c1b984610faa092c3fac51d12211f562b18571114617e4369854511f2116c283822d22f2178c4d2892513822f7ca1993c486e71b4c227854508b6228c04d87a704960a7c1b947a79222146c4d1473b9226146c4dd43738da6151447c845b1146141c2b18571045a17e48bc85e306e6285a369c5630ae235ec11688f90136228c39d824b089e116c2838281204e45e404980ad0da60a8c2298447083a327c8bb916d22de0f744d59393117d1cee2a2845b089e158c2b887a70e7617e23d3c8a30136141c2a2845b089e23e4140822d204e02b4151873b88ae145c4d1444f8a8a23e422d88a30a0e1cec4cc844f0bc6269422b93b51345113e28385450e76266422788f908b6158c2b887a71af647823d3c52d0a4e268c4d0820d27651cee22788f91146026c116824b22ea1cec20f91788e7708b447c809b1146092c2ba80232c8a06dc83b84272afe45b42469172889f151447c845b1146141c04d801f045a004c22789131222092c3589437124a1cec50e96448e771ac43a1952b0e764db2227c54511f2116c45185070136113c4cc824b02ca1e9a227c8f908b6228c04d822d278a202440087a125721fbc9e1844f0faa09c4b22826b033a43ec213849921ed1f56451809b08b64f1440088030fde4f0c436854511f208bc00f80130dc6195c3fa87d5016207e491989688feb23e422d86e30cae151450989688fab23e4451822f0ac615c4116829f0bf2409c87f919d059e109c9d5444f8a8a23e404d85630ae208b49ef899d089e45e422385f8889f151422d88a3003e08b400985e32c8a269422780b08f4f4f0c3fb87f50fde1e843eb88872eea282445d89c1089e4f7c4d74545920208bc116832d02ea24a422d854508b21b96477851b0fa91516117822d065a05d42a2809312021e9c22d874302c20cbc354892911f231ec482829f0dc924169b6820d08b224822a2c5451203228c117822d065a05d447c8563003e15c400980b11af6409a477c91f0a1a24823eac51514191e9e117822d065a05840ba87d5125223e422d88a30a0e026c1c0801f002626dc4c389130a72145447788bb0162248c04e87a71fea0b8c80748ef8a0e08bc116832d02ea244c22d8929136e145429c87d5130e0cbc35488f911461514211877911f2116c4518507045a23bc8bc85e3053e2702477c507013623e422d88a3070208bc142829f13821cfc2f186e1233a23bc443454591f2228c2b18571045a151481348f988b6228c283822f045a0d541af89632b62244a22dc8a30a0e08bc11689c908b60cec1a989a92b6224aa22dc8a3013615d41178563045a260422d89a90496459486a82a7059e265c8bd82fd0cd9116e4c0845b11a6228c28389c9045e158c2b8822d065a05d40b0892b03fe0e3440487a111f2459486a829f059a17e40ca8093204d23e628389c9013608bc116832d02ea24ac0ff838d100220244948a150a721f544cb8161065e1aa422d88d3070223e41838a290e9219f44298603053e289a47cc507139224ac0ff898101360e040118013120a0484099810f03b60a0c833445b8136228c283822d139223e44d4833b0496116c4cb82fd21aa08bc8b285750ac619b44c082cf22f5116e04d88a30a0e08b44e488f913520cec125822f08b6)) (q (ReplayFast.packedGroup 6 0x17d4229844e85430a7c127c23f017e02f412782a1056a116c230893b1266141c4a593b910021fbca38817712925044497450788b2093a230c22d017e026c11f824b21aa44a412780d3017a02b4813844908aa106c64f916d1ee245bc2c6804d2b89116e05e853102d90ad612780bd015a02f40b68023002614c40e282fb024d0a8614d824f847e02fc05e816d013608bc11682b50eae084c6f782a105ea093c4c9943912f50a8615080bd02da0ad410987571bde08fc05f809b045e08b417a824f0496459419e898f054e25da19ec16f28450a8615a809b119e180c18182a10e8a2342150c23f017a05b410987571bde231c35c8539017e0c0c17a88d1116e0df445a423f81360a0411f833d054608bc116816d26420a8219ec29d02da18d411f822d045e4c8449b80bf204e115c4d180931172026c4cc874f272508fe117822d02da4c8449b822f045a05b49908459134608fc4d2874b0136180c05e80ad017e591431488791016151211fc0bd015a02fc117822d02da4c842fa9027126d02fe11f833d045e08b40b69321126e02f405f853128e205dc4a486b908b2252c3a58537015a48e404d8603070215d40118563003e15c42b5844908aa250c64f840b2cd2030422785d70c522a0443b867710624d44ae78944889f02f40b685310ac6004c932842a867b0cf41a0809b049602fc06980bd045a02b4b22856908b6112422a841b193e5c4422782730b1a401479483df2dd5113e05e816d0a6251c40bb8575004608b486f848506e711e486e433d813608fc30180bf017a08bc116816d26420e0405684590a6251c4b228569134605dc22484550a6e1d2c4d0899d133618a4060887710de20c495c842f26a24f7c4cf826704da072c7ef8fe9130a13ac1728a80847f02fc117822d02da4c8411f829b12b908fe14f80bf817e08fc19d85e0862b05b43a980bd0bea4ab44a4423f847e02fc49d834112d50c4622b894a817f08bc116816d264208fc05f8998847f0a74117822d02da4c8415a823f05430c0c18089a711ca138c4cd845109c2268a11fc16d017a0ad43ab82131bde08fc1a0824f81360e042ba85630ae215ac181830105ea22c44a6894912a2237449980b90c0614e4481423f817a05b415a8757042637bc04d8381116a25ec4bb80b90c0614e40b786b906060c0417a815911c2237c4b340bf92d20d3449b40bd817a08bc486822d02da4c8448880bf047e0a84127809a854308bc11691650a0e4352127c24b121108fe0118013025102f6127822f045a05b4990809b0502007c009823f017a22c419e80b1204e17d415140bd88b202f211fc38b0536093c117822d02da4c8404d801f002622c445c80b1047d093e04d83810aea08bc2b1801f0ae215ac00980d3017207f405f824f07160a840b280b106220bd41818301126624bc4a888dd054e39cc3d24311847e026a150c24f017e034c117822d02da4c84011801f002602c449b809d201e3f84180812112d20b347e7424f817e034c117822d02da4c8400f8013054202c412789370c6a409a127c311049e02fc18a81fd071a20243d0966d125d0c56069801f002602c41b943118542093c06980bd003e004c058816d062a0dcc188894886e707f404d80b9045a0274b2287ca862b05b4117822d26422684188c6350eaa4f42150c09b01a60ac2127c0d3045e08b40b693211332026c00f8013016224ec11fc24b06e5086e163906483f34ee495d828a826b180cb8c40bd817e07e44a5853712120804117822d02da4c8449b8165017a026c1c0821b2186439c1428283047e25343a58e3d12660bd409a423f845e08b40b69321126e439c188809b21860a0c142823f12661adc29b809b070208bc3a793b9101220040ed88e710a508fe04d8283050a14dc1c086d2843707e44a58909040208bc116816d264224dc0b280bd0136007c127823f062a0a8410d894d0c0614648a1844f0fb20a2c05984612de225246ac85750046158c2b8856b08f213548a088dd08ce49a44a244618a4a05b2227c84b04024b1a18ac93b01364ee440092b9267e118211fc0d30a6e08bc116816d264224dc04d8381050a0a0c18a8933047e0a6c49d874f277238f440481db02663dfc8cd85812aa50c5604d8283053604d611781cb128a14dc04d83810aea158c2b8856b12764ee440481db026a0bec46e424f83f2252c4848201045e08b40b69321126e059405e809b049e007c00980b1062a187c227867b201e17d46a4919c8cf7026c14288b1017214dc1c083110cf624cc369ce3d0e9e1ade14e893a8cf714dc04d8381045e072c4a2829d12761d3c9dc82fd100219ec4a7444f8c3e004c00f80b102da3fd42fa8d4922890c5604d88b10172252c29b8201045e08b40b69321126e059412786cf05022534151874b05ea24cc22783152e8e44c42c382a726e10c5617a893302da1d5c3a5809b0c0602e429b822f045a4c8449b83810aea158c2b8856b1c7a0c54099830111b90c563a585370ee6076c421886f0fee4cd431483150a12175c3548706889f026c05c8381045e3fd480782e315ed07e605e822f045a05b4990809b003e004c1258911134602fc0fc826904d6113c05888b9204e3fd405c82850c6a26943a592be889f0a7c117822d02da4c84488822f045a05b4990844f013608bc116816d26424e8c4d241f9817e) (q (ReplayFast.packedGroup 6 0x24ea0cdc09b017a0cdc4a589a31242027449481fd268e28343c681670f3a23fc0cd459f8f3a5dd2278c93712522522084c20b017a0cdc04d809d26aa4d1a03dc3a7055a058c05e833701360e0445788c3113e232c45c82010a7a03043048929118e059c28788b10bea0d9c46988b528321d04a2a86af2d5e30d442184f12a8a17942ee88530cb61f541fb81150212167c03d45f5817a0cdc9da88ba874f0e9c1568163017a0cdc04d88af1186232c458820102ca092c9ef87d90fa6212c3f893750e1a14642a443a7855a058c04d83a713e2252c490824b03fa02749ef93a7268d0e9e04d80b9055a087c05e8337053a0e9c48d89af12861d3c4a243a7817a0cdc04d83a7121224ec3a793b9276a4e4c40488010a1e02643c9883125721b8441e43a7817a0cdc04d824b2eca4f7c04e92b926b2244a156c2ad06270a7410f42ad843e058c05e833701360ab446188cb11764ee49da8809106210bc1f982af0a2e234a157c0bd01360da4b0d88b9116250d446342ad817a026c1d383bb055a287c4f883691346252c125972d27be0fcc3e9961b0fe2510450642ad813602e405e833704461d3c9dc9393101220043c992b90fde20f4015863b114e27ec1b48975133a250ca1a824b012e27bc14482872c3617d438a86070c0a0134189840d055a0abca5292e08c77026c05e83370e9e4e4c9dc88090f2620f40158801257220c49da8609085e4e949ef933f0c7613ac370463b87c602f419b93b910161d3c29b809b0702224c254929f103a209c2859484877702f419b809b135e27241b489991276092cb9693df07e61f4cb0d87f1287e26da1d3c6cd077618ec1d38986877702f419b809b137627c43a193932e9e2024400879310624ae441e93a5267e00ac1178991039627fc1dd824705fa1f0450d877d099e535a366c0bd066e026c1c086cd137627c43a1853d0c124e4cba788091002200c41892b910da10bc9ef87611346255c494894b0d5228341388853282e13b446c47618136092c4a546cd817a0cdc4b786cc8dc310bc9d293df267e0f8ca42882b104a1dfc40d94d709924a7a366c20b017a0cdc04d89af0d9a2664494893b136e519ca2a884310924ae43c893df04e218b2366c7410416374404d884325724f7c125893a874f08bc0e582fd1366131c4e2421f82c6087c492809b13ea285c05e8337074e289c3a086cd13820d944a689a512f61ac412593df0fa621b43d346cd942e27d41d38a270c7702f419b896e874f02f419b809b06d60da44e089a5129a4ee4125942c843f233c0b18a1713ea02f419b821f144e0e9c4f689c0874f02f404d8367129a269404e976a843f508404e894c82c7007c04d82810036034447e84572d4a27d44b28a27119e24940fe853d013602e429f83810aea008c00f857112f6058c1c1821f0ec218ec4d286b102ca1b8450881830d9a07dc39c812d0cee076c1d387f70e7a21e4511978713251b8628f897e8c7707f404d8929142225340b38515013a5dd499e934682c725ec51388cf124a07f404d86090a7a22ac05e833707020dc44e089290e86229450893931012200440186af0a2a025404c87a10ffe20c495c886d10a61b7c370816325064de49d2933f0b4218ecbe4496588ae233c47e892503fa27d405e809b0502253404e93470f164ae49ef824b118a269247ec09b0502115c1518457129a233c49f88fd017a08bc00d85630ae215ac116836b0bf228044bd845107a62774b0b8063036a23ca4b1d34b117125869a589a292bb22840af49398a4e05dc49c495bae3a2b5c2618c1892a30164ab6494f8a2a57aa4a2c09d272124e610892fa92674594873826b23390b4688082d121cd03360668026925b0d4c9da43bd8d620ef2493c20f03ce06f405380ab1141248e37f86472bfa4bfa41dc167267620ec9e244f182ce0804278490f84164c3a486c4b3281a1a34160490b8d7e1c0a482c20300c64aacb7049038086523a40fc81f048d24060168dd291f31694ba94015802a525a47bc0152735171e00a85c68813005420446c3802a1b0a477c0151271239e00a8b7691cb0054bb048e1802a5d9a46fc0152e65237600a978891a30054a7540c3802a030a45fc015272d22f600a92ec916f005498e48b3802a4b120e3c015038d22b600a92b29153005492848a3802a491a450c0152489221e00a9248804f00540134577802a15da43dd3b10dc521e61a294108feb5d747f747d5845e0b6486047cb8046004c09347a78cca145c36f477184d609dc7f8473b9fb609c485f47138a1e4eea372d12d04d23ff236ec1eb2f791b4e34c95be8d6f08241ca467b840223da2f0c3491411151624989648a0f180c45e4461866e59f222dc1372ec5032e065805a81bb169c06e444f8d7e58a218ac58d17a10c46106877085c71a14bad42b581065072150c0150502026c997424f84024c9211fc3e51bbd05be3a1962e82db126cb8940bf83fe59b205ec22d013608fc05e824b017e093c31a9177204e024c072845708a6111c20e8c9f22da45bc1ee88bf13ae5d944e640bd849e08fc05f80bd02da026c1c0822f0a6217d418a831127da14e40b782a1116202e410582b50126113c4a186090c5a2bdc3c5812d25721fbc179887b254a0b8c499444f888e093a15ac16d017a093c3a985f5255a007c2b882b5088e102a15ac24f02da) (ReplayFast.packedGroup 6 0xd6c288853f0a8232322b4c4ef0a1207940f681c12a9a070c29f8e950ad2104c2118e610db2309c13a8e188ad314fc2a08c1f1a6e0d6c64645078a7e150c2a08d3108ce34da278c517155513be28481e503da070c3958723190513a678282d91c3112ae2558dff1b920b3c6ea44aba6a63a2c1668e2c895314b4a3643f78ad244a47fa826921850fd631985c0877743cc16c9698875341241349194874f17cc2fb88e086e7136c26a8d2085cf33cc67a84e116290ac6486814509690abe0c086cb28ae0cc404792a30d8d0ab622382a280470274a0940018002008a111c6bf2bd1087e138912683f3566c01787b10f721ecc92a877d02cb216ca9482e10335058e9b795048003111c000410983fa02749c2407b86060a8a03cc0b9121d008e05e809b0502007e1cb82a28037145441d4001817a0cdc04d838100f6180c00d85370e96007c08480b90416008c0008c5528fa4ee40fc88091002201c3c992b910e620f49668507005601342dd82710af616741f685ed10c621a443287c524aa1df43c3885b25d654a40348d8f0b6a059471e87a48047082c05c874b0a6e180c419882d27b61f6c3ca886f259a0a2c06d80d9290218ac026802b0b7615ec1f685ed10c621a43e292550efa1e1c975952900d2363c0b28e48800301ec00f8109043e006c105809b0e9614dc3019399296e058c0118001268a13ac27682b08003026c17383f507ee0e8c05c822300024cd448794d12796210c015804f0af6166c41c85ed251a218c359807908d613ba000c09b05ce143c27584ed055a082c04d80b907721d2c29b809b0c060e0411780010c5649d443b886f0cee12a4a5492b9025a0abc14540018af6166c1f0925910c621a443287670f0e216c6c785b50002131c1e242e787ee082c05c874b0c064b34bb287d92572212c3c9886f1e26036ca40862b005615eca77402389ce006c084820b00f61d2c29b809b0aea008c11693ef0a9213ac27684e9055a0ac413b827106e50ac61dc809b0c060e0411794d90c522a0443b8677095252a409682af85ce0bcc25c898c855b082c04d80b90e9614dc30183810c5a2bdc3c58c9d09564ae4429828b05ce207a0b1c10900f6007c10f94b72732006c04d80b90e96180c0b187d910ee4b3414594810c5616742bd9485104a216c1f084d30b69087e05e809b13f626bc1b583671286246c6d9899c82c7082c04d80b9017a1e4c06c816313f626bc1b58943013a246a0b1c20b01721e4c06c80db0e964e64a5b807507c612f405c860302c621bc95c92cd05165214935929e82c7180ca40862b2f1649aca494109803e006c05e809b1186234c08488bb06d60d9c45788b1117222d412593df0fb21e8433d4109803e234c461801b013601ec30180bd066e4ed49dc820d2e322024400880710624ae4439842f27be141c1f9857b055e22bc0b1850f11725214125881924c5007e03d801b017a0cdc00f896f013622ec15688af28322124439888b1161007e03d801b0e96026c30180bd066e02e4105801f021218a49e6945510ee21bc3c988312572036c015821f01361b844d7421f8036082c03d874b0136007c08493cd0172180c31488770f26036c015886f257220c404980bd066e5154367861f0ac615c411685f90752026c37089428213178c49d83970179007e04d807b0c06006c05c874b0a6e02f419b8381273a3154a3e93b5277207e42f185df0da22024400880710a61e4c95c88730b4220f4966850700560fb4039869b0f05006e084801f003601ec10f80bd0136287c490836512c2252a10fc01f00f6006c700892b0e7e02f419b809b12124d2c2f1888b122221c4494886d123e1444a0b401f8136087c03d801b017a0cdc084836b06ce24844848911067a007c48f41098136042403d421f803601ec05e809b115e230c465821f11a60dac1b483bb117222c412594372e5a1aa435c83f32d7a231a10fc21f055b02f404d836512c622c210fc09b0213187c158401b80f6042400d88c3119622e44588165013602f419b934b0496234c9ef87d325721fc440083171d321ae445d88c7003f14844bf401b803604240c295750179006e03d8109055a087c00f801b12960c4e295897e80371d5c00d856b07b20f4c1c181fd013602e4140861f2d4a180c2ba809d1b664d1c4d1899d0f161e4c29f882d10ee4d44b70899f134e1a2439c86bf2c19087e04d893b1b66266200fc1fd013602e418980d90f164ae4966809b003e092c4d184511335007e011801b003e004c10f43138046006c00f8013013a087e10f894a855b026c05c80bd066e008c00d801f00261d344a2894312965d3410fc4511281066e2da948900d1042604d807b0212187c05e8281033623144a9419b80f604240b181fd013624a430f80bd066e02749a3878d0f3a066c50a94271301066e05e809b050223120b1c61f017a026c14088c511a50426494807b0212058c04d807b0c0602e49ff892e82c701ec39f89290616026c30180bd066e042405c81fd27fe13c40b386af11d1042639f80bd066e026c46388b10d5e14542f18c9480f7026c03d80b9074e0ab410f8163017a0cdc189819b0416042448d8913277220243c9883101b64e9422983e3122d042610580bd066e026c08484f1013a4d1c3c88849100e50649dc89c913321b04b3a4109817a0cdc2878109276a)))) (q (q (ReplayFast.packedGroup 6 0xe2437b85f30bee1e0c2bb498f8dda1bdc31548f980b223e24c6c20f0379262e4988d6107d63a6a4c3d5f923de3ea41ee8fb091db5e144c388ed1ee9261e1ee83df1ef125ae04e8b82923324644b591be930b16a445649818106276c12e497b810202c24bcc7510e0525de0f481e10381258e4bb8963170525de1aa8353173d25d60a681f692d747441f58f9292d3083c93449678de21da24b2c90120bd258e1af8cd292c343f41f58f5892af0b648144953809a1674a7b495181ee009a4a6c0e301be07da4a5c1670d5e4ff24a4c59329e5250e4a18a33022e28b24a1c111022629324a0c9411fda15ec7f549418b02161c822493ba5be533249bc21102ea06fa497c8ad0e0124aeabc81589253522c11a49258b163c8a48dc91b25e124863449648923f09dc2dc8d48882b10540ac419f8b72067a48dc0c52aed245e39182c0921f243c48b903704d2462248bc26b04ee40122e7c5cf081513f627e86dc92270cac13146c38d861412488c32b04c911a603a846888f74a3c9b3847a882b105426e84cb190d243e7f2911304e24362486d0df1fd209c488f48ffac82303c60384c7181523f628d850d172d23e6258938a827f0e1c09f81f691eb084437042d1af960b4482848dfa82e4ddc99d48d986324a3a469c7550a421532467c4ad09ea13dc465c62b00ee572a463c65f0a3a1b8a462c2a10525230e2be82cf253522ee2be92529173007409348b58e6222ce0d081f6916312dc96e8145024d22be75282cf1ce122ae45588af2166127484d48af890a121c85148abadba42da454c6c106ce1c12453c08b03ed2296109817506ca06f2432c1f711ce219244fc58f2a3a3a34321864507ea17e211bc587046d01de03b8950910b01dc47c43f580ee0fd243cc0772ef9219603b95ba8b8b01dc2e2486180ee56da41ec0771dc520ee03b9700907301dc6b2483380ee376a3fbc0771cb11fc603b97b28fb301dcb7147d580ee5de23e9c07711e91e9e03b88de8f2b01dcb44478380ee5dea3b4c0772eed1d8603b97548e7301dcbc3473180ee562a395c077252d1c8e03b93e08e1b01dca1e46e180ee512207ec07701f91b4603b93c08d9b01dc45946c980ee1b22359c07724dd19ee03b88a88cb701dc930406180ee0182315c0770e7107de03b81f68c4b1cf4b16460783fe0d3cbb480be8c0b2c3425e8b0a8beb01dc4a883d28a871d6cbcc453f811e4d9a255c18d04e62f0a234d28b006a38d220acc77098e31ca0f6c5a310a106ee0db812480ef07b403b84ab0376105423441bb8a7e355c0dd86990c4a364474e89c3296a218401e87bb1ad2355c0dd81ed00ee109c2128d4d251635fa20ac3af082912ae255853f837605640dd853f0a8613be26984c1190d12ae34c84ab03761c8c39886250d4e3a74aa585a11c32120c27745a1805e52d22a0d6f309d312f426a8b16895707b403b8419082911a620c8d6883e7159c33841e587465aaa0ddc1e503761c8c29f85430e621a9c5fd41e583da01dc0f981e502be041c0dd8541095603dca4c84e9092e11a46e144e988d23682255c4e9037612ac74584811cfd15062fa81ed00ee06e408384ab0086109c09480f708d2365a0ddd54b0c0a06ec31544158a8218920ddc625082a06ec2a0c3e70b41105631285810bea07b403b86ff1dfa12ac2c986730c92181c6af41bb9b2206ec3028039044a07b403b954b0a82105469c865b1ad23ad475781552f760e9407680750ed21a6a32dc4990c09150624c85408c7b09dcb6a45419ad2368476381552a0a221434d41bb83da01dc2a085f50dfe14fc0dd85328c0b17d40f680771dfa18f22fac4ab03da01dc2fa8d631aae357c1698d5301ee52642348d4c8beb189430284ab03da01dc2fa8e0709de1924083951f0c0e15ec71345f58c4a0fb43028d911d3a12ac2c08607020e17d46a2865b0b6a216443092550f7654a4acd82e104ea37d232dc58107da5eec74e84ab0a7e150c98f82fb06023f9c0fc82751d11181e31283ed2f763a740f9853f0a86079431e815f12024c7c77c460583da01dc32d860708fe1812303c6070cf51a6e0178eaa8cf712ac73a8e0b05b2376407b81ed00ee11a4a4c8d9a8c0f196c16a86070916384232dc4e91c323c1416a8e9489d31194aa5954d09d118ee07b958e8c67007413144ab89560b2c16482c71c5a13be0f680772a9611a470c8d8d084e11fc70844ab89de0b3408382a50956552c315c4831c3113be2fa84ef0c79181e0f6841900ed181620c8ecc89df11a40f680771dfa0a9430284ef03da01dc0dc839706da0394977460583da01dc77e954d1c32120471645f59bb207b403b954d1d2a11a46cd842708fe3a422e0c26b08e916861f68d688ae33b5468344a7894e4a7a274c5410a8612ac23d84e91bd115a6026890083db11f40f6954b1c4607b4aa58495083a15a20f6c7230e5614240f685710e0107b60f6853f0a82251c2d0850b0a222ee22d0c5410a7e251c5d98517175915c62e085712a9a124c6ff849f0b41170624384850b43106c76645719e0a127420d8eb483db12540f6456b817618049d041ed8c7a07b40da954d020e11a423e8dac8ad311a46d644ef9b860b3c6cb41ed89de07b425e8d2a8a0f0bfc33741ed83da14240f281c30ad215ac283841d090a3a422b5c53f0a86150460c8467183d141e27785690a0e) (q (ReplayFast.packedGroup 6 0x6a60d981a903ed3eb605e81b52f393e6639987250d4d39660d881a703ed2c5e3978b1694270b0cb3087d281f703ec72c4a07940e22b2508c061024d22ae50888ab0942284a7c9c75b0eaa19ba53cc58f0b8a1b9c2fc44c994fa28cc2648a789eff16049ec92348b9f1ba435f85cf0855388e375867289fb13f47114efdad3a19246b4c0ff01f635a415f4eb5aba23bf475a4f75acc21da273bce77081524ee2dd893a9ee3216c4e147dd938616043ee4f558dd63b32798c6e91d993c8e1af835318dd3c162e885cd13491f569b287d49dfb57448d6849f24493bee38a936c9ddf07842204a1b870e286a696c52903890b1619294e505892cbe6968b2f167534b62618d2c9dc7146428b8b9e9d9b1c9c38e86a6931316ec4c44ec78ada0982761c55f0bf13ad690384a123fd3abe75782d3058e4212757d19b059a4242164d0e920a60b2487b4eaba2d60b3483d4e9da22e46bc16690aa9d33077c0de4b778a8e2dda74ac02f295d12ae16984aa928b0d4c4a243bd868a0ef26ffc6bb2d7d2e461028e948a9f09a42a748ef817a23ba3d3c20f0f4d249e493965e96d32e446ff47bd8b4e1ef2493c34d16d117062c385c0915302f449340ab8ca202aa39ec7450e7903763ab88a8819704f4065405980b203724cac1fd132923a6a73806c8f4b0e8c9e7455786ba23a21bfc37f0f4911ae2ab846a9d2b180c9a74e9186aa3bea745c3532f9d3a26a7f940c9a9309dc6a44e7f8a52490a73ac20f2ea12ebe2488bae936726cc9d74e65a0d20b348994bdf853e00045ef4baf892e2eba730ce611cca0d441ab8b729ce70b5416590ee89d313442744ced99da2e3a509c489142647f2732cc6906ba2e2a730cbb919d20d3c64b46538ca657f49474e5981fe07da72bc0bd018539363a197a8940328046874e3d89a2134c6684e35910e12da5efc8b717bd284698c8a11264e22aa716c54709a233fa713cb6d18c20d5c63e4e2381fa20f2012c741004a1522504ca090c55381e5f08e0717a938665f9951a9bff37fcb288c029c232b3c60784e11815301e3a9870695a7440c4d582d3123102ae18e82be814f029c055802691eb0ddc47a836e899b301c56984cd15ad382eb358ad709b2302a612ce0b1816135c6124e0b89a2134c6074e0786ae2d2260cc6c1190d133656984cd1831380639487069bff0d441a78b5e95a7301c26284df15a537d6251848f23850e3e3a4838e983b307461284c11831307626984bd183937be7cc83e11f25301e5678c0b0992301a369c6d32d9251826f4c0c508ee1b2a6efc93706dd376e1348f709bb33fa413690de9bab09cc13390069ba72e445b5835516f136b67178dac9ba30d1c5b54dc988ee22525b4c33b06a62da26e1d175204609a487d4d759aea373a6d6ce091b3209a472b466b8ed219aa3eac7d52f0215da6d0c6910b51281e3488a069ad30e140fb4d639ad209d46b4826b22ed273e6b18f6491fb273c47e8519173d2ece2858bb29b3701640a083d69aaf355c8674d978b3a5774a944d5f9abe09ac13a91289b2316044a94d639ac63dea372c6e5219d363601e91829aff09ac13b90089af735ec7aa826f1eb135ee13582751ee135a6b9b90e098a3409c628826d04e6438a6b2c55d24c9358e1338f9a9abf42fc13790c29aaf44b413391449aa7174412f4d4d809e013489f4989874226226a2c5d10c5534ae3ac86a70e6634aa69fc22d02b6018402181f700b6022c0134d399fd609c48704d2b8eb21a9cbcd8d2a9a6f47247cd83eb23c934ce50a88ed04e2261a695c7270ec1338e1e7958528d1327e0e592e2863f28a46458385110a322c18f85f4992b440c4c3827714292e065c0835306be0d1c65a4c8b84be09742b29672990f1d4c3814b91869a0d641ad8b909907080c5294c7b80865d22639c08b2b8131b62508fa498ab096c18c8c358d1e0bca60fc4ad0c552f7e2ea857697a3022c1314471ab1a11c4a3d473d8e8e1cf469f45898b121634961912697871da43384baf936642da5bbcd330a3614345d746c9a8de1b32362c3850c561b243624b178e4e2c5a4c9c993106528a62e88a28962f175434746cb8d96578a58ac1a303ed2c2e0a581f6955717dc2f9868e829b005c0a64a298642097a513c78325f9280665b8ca5140231da512c3ed2105288e03b83d4944300740684a1f8ed219c42ad8696943b08440df49bb8dde26ea50dc68f0c55285650a971707d65b3250bc41f12fd2856815902f07ca3cba158d2a30561284e24f88aa942322ac2519318941b041401346c58d8a15da504ce650d2215da503c3c90b51181630284d509863372502c51119c1280e77780689403073c68649ff999a018c58649fb895e07da4fac50b0a2e338a278c50b09e127be1038a3893b70e2444292bc939b42e485083eb1e9d272624684a3207927163c189c181fa4bf2245cfd11fb2122c7e949bb8df218aa4dbc20f037d26ce24c849b092a480a4d7c88507a526ae4d5909f1e9a0f7c85249ab93560fac1ee8f4693573d141f290968d1f1a4c347857693530a0404d838904b20c7c45081f6934f3f047bc826b1ec5269635186a50c55268e1f683e11e6126865e9953d07d6420a4cfc5c90aed053600e814c933b443c34f910a92eb1c340d681a312e9266e391867493330c7c1b64997863e022c2de4993863e07da4c8c2810136) (ReplayFast.packedGroup 6 0xc9c315511ba2360a8a739c207237d374616082bf01fe4bd2585c92718ae37445ea4653870e39cc23b8653051a2c2a9b6c29105454d96168919a9bab37546e14a07940e2fea6b4c71f1ad14d761058a72a6b7082cb1552bb81f60af2676cced02b1446e95e8292a04f409c88d848320c1281e50381f11c7e4aea9acd129251d4d567938f2505b23ce2821d043216d4d4e10c9472a6a30fbca064ba594aa2e3c5dd895517491b0eaa481770d8549ae935923700b522c634688b0a69355543435283a5060c54887857d22154d0e70d818f1b890c76177831d0c554d0684582d923954cf61c282bc89fb03f427e532fa13e0b348d2468fabb21a3caf2532d85b226aa993c3dd1f054b8697081c4a64b3eac1678f80a63b07842a65319a9021f44966530f80ae0342982c06f01494bf626a8b069913131c644468f86224d3a15dc68f0576582c97f52fb8e2a4d128d7d1af1a8149ae05e926b1ce90b2e87890fd05964492503ca07141147763a2862888c311848ee4a21a50a1cc4510812889eb1e0c27a52f985c20c22977c12527c94bb68c2869f230109461868250a5c3049c07a81c2a5bf00c401d8f3aa59f1bc4964cf750ce11b0e98095490ace1b0a61ad511186a0c22963c1e903c206f2962c4db15cd476e21c83f0914722e409388a301ee0bca194c2ed05de0ca436e81f6a38b0e0c1c28b8099db5a2c6764e2d95fa43f2582d1c523b52bf634f9100819b2bf419c83511609032606480cc91e31c84478483f8e3e20fa0a3d32d05e6051c9734d2f9c5a135c25f8d2e9b430f346d052c392620fa41f38d76a57735a425b48af915e382295ac15b03ed4ace03b87a6835f06bc0d281f6a503072c7399278983f0b4c16a90a29173003c45c44f5a60e13d460f9280a557220c71e526f8122221a2a7c04d0a9d12ae03980d309553f7e9a191508fbf16743ef4a0f8c9e3f7c507464fa4de193a4fdc69f1d3513f627e872f095a289a27ec5c52e36289c27e89fa97232bb46188c7917223182278c4f114f94a7e87b9197059e472a94dc651288d4a5e6348c3315e62e44649432983ee0ca4860529391460bca948c6bf2e054a0e18a858b0b02481a503c729140d10ee15e8879057e03ec21d9660a5031e0c98051c5890a471a4afcf97238a0fac8ef454592be151293dd27b2b0d425e285851719213f7e24884931fbe443a19fc33f212e0d4419c8cc4a4df124424991caa43b050425b92038e3e49ba8f1d27917f50cfe19f8c68865f515cb56832e8a8b1514901847f2439193e8f1849723890cbe197832d0c9e57f293ac1770a0128165028ce8975b2ee42888baca4df1c9c3978a08a4d7070c0b988be827719d4160813b02bd39ce73996ac9c9707149798e4a9ce7515c9474a0f9ce6283a7abcf6705963d5a933c3812f6d48ae82e82d7224947c634f8fea9ce739cc89082c7236d35a6393872f0e6628224e4cd69058114ceb11866f1c4e23f429991e2922722142bb45e9a45617a23fbd5d72e2a47c41f292068c67022c48943278ba20c9c31987f6937f00c402689be8917122c4e49727206546b6026859d2359008e1058022a4c751142378576a4c310e42fa525b807600c47a148a780ee07dc2fa80c9004d17ae04388a6846f17ac94882369da73b4c3da5253802256d2928c0af01522282924c79527ed491e9238f3507ce3cba923c3e907da40ba922c01901a203ea921c98711da09ac8814b819702386291fc1c1084206f24b5c96b1515426e94e966301b535ee3448760939f35ec4e74e27a136389a6a2ce311a8a52ca915d28107611ade35b935b2b3d47f6360836ca3ef0a6404746c58b521b128f7c34906aa32ba8f0c1fd148546fe1058201145946be28a8d34a35b4be42d944738f0611ca553caa7154a130455751a38b0e4a4a553c4d3097a2a9a277c4ef02b1466e0ac84d309b62bca8cac41912fd462607d82c0a30f050450487d50e5e5ebcb51517b80861cc28bbc3ed1f3d45d650f862aa2e70fac31e43ad84d20eb28b8c5bb1a9145be1e5805aa2d754bc8b4d5ab0f814596a97870b117544fe30d913ea2830a7cab2844707a544fe0678292a25b18ac4428696a1cb112407385f480430084131421f9fde087c8725129a6ce5ab2889c5e316894426b258e5d01ea03cc4a693f6824710449b340e38246037c0718060a1e7178c68750efa5ca4ad4a5b494f8bc61cfc4a750d9900e21cc86c50e7a96e02ec9a050e38106437e147967ea1bb4ccc401886d1d2143662f1862694170d6c2f18a0b2596189a869c0ff0665430607d82c2a17f0b0495194ce9fdb3fb40c6905e9a7b5b5c1ca8bb3ad3634f24a3c9470a2e2eca19fcc5b067e325a84dd09b19a60d745c14907859a465a42ad22b10aa12544834baf975e26ca859c27320894276b7291e49d8715b4761509b86a20d3c5cf401b9732340c00d8d0ea12f32cc1a28ce8a07b142c28b8d08a06f41cc1669138a05b12248e1502badfe5bea813c48109364162599c4bd09aa2cca811cd3109862cfa4c2d46f130940568009108a00b13545844c51ac8a3142801c32106dd400690182cf23453fc6a1993869fd32dcc6468c690036325a18dc2ed063607da7f2d22704ee411a7eecfdd05aa3f7e16391a89fbb443c16590e89fa7443c240910688c3125c24091c285a311841684fbb9d5e43f274cc1e71d31))) (q (ReplayFast.packedGroup 6 0x309c28e8b58a02b164cbcf500d8e1235fa2c4c8f3126a16249104fdf97820cb27eec2791eb1028ea5280a2944f23cc49a83eb13dd27064e09661144d07ce2ad81f28147440ca8b80a29f7719bc14f858f08924b3a192c08b064a54ec86044bb9ad212ea7d9c93113173a844c5863d1c113e263248dd09a7f03ec69f4f5d8dea3dd49f94f579e463d627a6c32525753c8e7ab82c705aa3e3a6bfcb691afd3b566f78b51069e2fd2703cb7d25fe389a483c90721ed37be1a683591705196e32d901507d63e22644cc8902b1374e1358f729b87259c20a4d9ba37e35ba6bfcdd31c0d34fe8c49661122d34ce75792b11f752f9e5f38343169d34a66948f72939734cc1f383e9139534ce6998d399eb60fb48854d33a4fa4c94694c3ed230134066348bdb06a62dca5d2cb691ba62e9253cc293227e5a3a49dca15135600cc69988ed142a24ec4c340a3930e285405188ec8e3b1c9c38e8a7896f72dec5854cf993de23cc1f2890e97db2fac891858322492fae2c0857d0af6449a4c8cf8d1eca0b3c7e2496792ce272c1f18990975731ac4418c92974b4ddc5ed8bd7110613745ea830502b1272eb088fc29323444490782cf2355259e1f083ed162a3e0c1678fb28cb7447491282cf2369131638484c503d61cb48e28e970a062642262c709053e1d8c10b865b0892056c47f8c5110660cac3b08d3e875b23fc4f788f307da10541d684c50ae257246528cfb0272259a1d6c9cb075a24325cac88319a52bf613c8fea88d30b4457e8159161611a257ec2d125fe05646e9846988d21a7c57e91e904ee40a24f7d6ed13de34e258ac3ed07c23d724f7cd7f2dd926ce7e18f4d05b23d8a4d4c4152086420cb0b84c52b92259c2b842c583ee03ec1624145a31258940a2499d9bde0fb41f191d088d347548f290fd08d240924c8c8fd066634042658d31254e34924b3d69b0b5e340c5cc8c45199a33cc0b3966503fe5a9a262c4c509ba131c4b344c5898a3b542878baa898b341c2628d2892cf2e542878cf8913f0c444f7433f86220cfc1018a8e8d1f07ec8f0467b84d64032277c28d13510cfe18889ef16190ac6135916c84ab080c933423996b2309c1a58bec828f503415840ff8c6a0004a4880ff0b1e227c37886e7028e1a8c333891307e1051e07f86352922227c37d86e70de21bf42c780010ce250a42b3856d0c86191c4b3842308861044228867b09fe0a3c14a92d7028e0c248c384ef183a370c248847d17d6470a07fc63501fe0c0c151833f0ea252441f895551d9a4fc417188850d124af414985f7133d03fe19f86352922175c1ec841f01fe0a8c14083f10d1e053c17d930b0886108c20885452546267450786f70dda22146cd899126da0a3c11c8e75041e2c5211cc14f133a283c19b928306da4d9c19a81dd25b21cc40148239202a09545d242398762125c2488817139644848c787bb0471267694181591e465a6c7ef899d09a636249408c68867f18d4208841f067e0c1c7668ec30a8a2ebc092937d260d0cfe31a841f0886108cb9c8ec32506524400083f101fe0a8c19f868f05f6366c4d98baf0cea283a4d9c36f06ee05d473a820f25651a3e31a80ff0d1d0cfe20f841108a23b0c1ec81590d1e053c2a28f2313664c1c2699367067e0dbc3274f239b9a4e2c46a804d21951a3e22184510d1d03fe18080fe84ab0954a8b899c8a9f3f7494f42559fbe4bb412a869f221640bc2a78fa684ab47d48198fab221e01d4134804d04a9374e7918dd2a67b4c1c5d751f1a3e23fba347c5d70d1d27be10589ee922f4cf448b49138b8a244a5c3c1a3024103fe1cb80fe94bb131c5c347f18172030452e46938d261fc27dfd54f15753e267b08fbf059e3e22821d53d21064154a5590429a3314dc29d853d1a314d76937806ca623005447087f0a0b311fc82c4a0d91ce2832661c6b119854a0664089f714f946669ae8c68a253423c84bd0fb059a46620fcc58103f1033619f84d501993a5684b8c970a2232322b5c73f0ad50b1604582c4996b162c74a446984ee11a25f9ccb517e537661b293dc9b43185c6d04dd58e865db262ac36727ad25461178950933f08b44cf49dd80020a7c4ee4a1f8e3e287a238c55f08e12ec60fe938482c7161c0b14bad845a31524a5c515129522d601f88b48b8f163c2e34947928e2eb25d2d3111749281e86f83268d1f5764347860106e61b0e59484d31649194e45c85bc89fb46bc56e40ff883e104420d845108460fc42218653052a0e6c1cc84fd024a37540008bfb233603fc168856d0abe281c76144fd870648dc27e85448ca7000415183090d86088409291e30ca64d92361c309038a22e45d886c32502072c89485bc8d871b0c2af93009763478c184433386662edc5df850d17613756a2888f0989718046254dc39baa37646e1526f83ce07bc93748f191e259529cad70d1eb124a601a8928a7173d847b3849d1eb54de604e8b7296f70d64493834116f54dde5f08b490a362f6a8d7cc2d09c2309a869d13f054534ee86f862a996b0d341a0835b19690cce8d7851b0a1e34ea0a2c2c121a60afa07fc2f507060a541cc82d125460b0415f9189003a006407f8145285e034419987272d814dd69ba8359069e2ff29bacb59069a2e2a9b8d60317fd4dbe07b867525360af297ac4972e1146fe2e4965d277d12c625881f6864f) (q (ReplayFast.packedGroup 6 0x2f9e03392732a4d038e009803f015a038a266c4cd15e608146344be58026049400d4bab84c209742e895ae974b072cb494b7b8ba20982585d23925e620ca515c2cf2265255e7e789571fc125e605e93f11d9a0e9c4bc4a25930205d472244298852109c3844a1da68243da487cccd06a62e6247ecf6302aa41722d2c5a52dd1238e14f890f1755006e00d85898836107c5d744cd840e0834575414d83962fea00dc29b01c20a5c07280e7029a133422c8a1d11fa0bf422a8c511402004c14f8ecd12f235fc2248c8b055e1624168801b0a121064471890f2d2a178c63e458993923d342b385f4803735fc76682d12b460cc42b281e7079e402c2328fe90b12006c630458989be2bc42c44a1d88b2115449bc0131c15133622a814d01ca038414d84cd089224da507d5e7199d2676512953c926f3b3449b87511af64fc249bc37706de23d449b9585083212bc44a44cd88b21932234d31727e10b164f783ed11e5053607380e5052e038414d84690d960bf422c8455099a3144500808f00260a7c766955512f211046bf899d05a227240a3814d0589280674c8a01106526764ce8c7118fa31dc6308c790c02178c51544cd88aa004c48882d1028e1332500ce990dc10c9617683248297072c0a58325864a07da4c9d40d2d2523f622a864d802659da234c01308d20bf422c84552d2111a619b80e52452039c14b80e10536004c06983090d32116432686c908d228a44c98a0f03ce23f428484550832325463093b518ed243e009829f252e220c5758c2f040e5f3247ec1bf2ebe0dda364ccf9121e27bc47e88f28c9b116422a801306121a6491480d31222283c11796831392159c2af864d0d921424b90841922064cb43fb46c98d922802507d0552a7a420cb0b88fd8b36013c0338beb1df11b2e009845908aa59da00dc01b11fa220a29fc53f0d9508fe48789ef047e23ca0a6c14d1d8d280650e837693970f8c90649a987c644424c2c68927e124eeb298bfe922358045ed48e398d64ed464948a982aa417a3ecc92716f62f9c585464b97ae30445f281cf17d116268ef83ed1f2d158e38093171309131625685a70c961a5a10bd5b90b69004e2c485630026131410b8307015a19bc0f58531038516260728563002613140f58383042e070c284830708aa4aac20c841f0e5a1c943818385070e4b0c49f8a008ac7004c2b184c50e4a053c06981b5037251941838589292a1154612901512624b0ca6f8d752442355413b8d7c8b1313142b1801303e207d41c188f50372047c39687250e021154ba489310922125c7874563898a07c410b815e8a67068c95a44c581ca11540098217098a047c08e85332f3e31ec224893f0aba158c061815b0b1220ec0fb90c1034605cc0bb97570d12098c8c745898026047c08e80c30b1114ce262853301c2004c10b815b107607dc0d184550026085c14b830710663eec3378c510a5e3092328d3072cc220f2299c013098a047c08e80e1042e0a5c17d845501a60c1c0ad8533107607dc941940f1066068c49f8651248e272c3eac4d702b11946507815909a631da2c4c013023a047c10b815b0a6607dc0d1926a8a6706e472b81ae898b0c1c009821728e64e0c73a893908321f64009821702be22a473a92d51129120639087290e0511a618c92ba882b5b5499243d58b0e5acca82401388aa004c723838503ea1ccc1c48383029e034c183836d01ca0f540219749202a04a422c841901f24b7426243d59ab20e141c192c329be2df46cc8d611c123ecc6d696f4875b4aec33a86510ada238a0becd2f19fd04b697a8fd281fb22141ea40fb87d20f9c7b140a3839651a41eb408b89023e8a009c0e5060e0c0410b845508921164009808b01c245eca3990c111fe33fc20a8cdf069a2672045c4550026103420c841b042e0a5c22c8449060e0c040a7829f01c20db41bb917b26ce3d74a39922902be430447f812d011655744d4408b99f233fa009c217052e11642248455060e004c07080a31f76107c07d942f277e003c04594250e6249a43ec889481f70bec07d92a30a8903ee14b8307060230948c49425264214ca051c217052e0c1c17d918f011e10ac05180fb2d3a0b140a0815b1b91028e10b8297011e0c1c18082fb01a603f493481f7014623fc0ad866f08d103f60f392d9011620cc94282610aca15b41e995fd184a245448840a3811e49a40fb8ba511fe056c379846880270c041bb836d0d8211642248455060e0bec10b829f01c2028c7dd841f0be61bdc2fb8d3f002649a40fb95851b8633fa009c1e725b24a1439889af00261f5407e854481471154224845901c20c1c10b80a313260504ac290ca81471154224845901c20c041b6830b060e0bec10b814f01a6028c09d80fb25465a0cb4e85670c9a4b740fb90e511fe056c49d858881470ddc1b6829f17821b2c05192d50dea10ac964855d0119028e5e092d9250a0db40be80f50d960ddc360814f053e034c051871f0df210ac1d68e7725b9028e3678701135e142405185892e412e9697f966f1aa645d43814533974a5a54299518f98a230928c4cb7b0c9d432e47f8911992a33fa36ec08b0dba174448850c187a20f3c0069734a08701d4bc540fd83d607a407e4be1ac3e56a45f049c1a086146428b8b5e87770eec8de9127059a42f207ec0fd138140b624f902ca087) (ReplayFast.packedGroup 6 0x4b640e04b878d9e38641a4835518ad26b666189ac96bf004c000925081af024c06b44b1896218aa391c0f5170d0ca6391832896bb2d7413b82751fe92d768a282731ff92d6e0fd81ff15992d6601a87dc83af180c2f181d696af1c7c177891696ab480c2594b53803a003c12c88c48f93163cb979655134a53520cdd0f503361ee440a87c923523b741f48f8e8f932d4c3e491bd16ae43d42c3819b0f6a219c3d88819081a10648d891b700ea496436e85152f151f2620d91a92376066c3d9885b0f721df489d90f51f1e16741f5869b09b653720cdd1bb16aa2d5c8d48b5920360f9c7c787c90336467a3e4d0f504ea1f225accb5516ae46a41f38b5516ae46a487a8273233e3e3c0cdd0f5007a16041d8881110b6205c3bf880f24aa44ec2ce804d2a520b841cb819a96af43d420e901b04ee106c8de4b55a1ea1604a918e6923522d4e20e901a96a3004c08e92528f93108c8de447580e61f243c2886725d602941a58474969f06c49308e58969b2d2c7e183e71f552d2e1f483ed240d2d2694781ca968f3ac475e4ab788660fc2188c31107291a863a486a0943b307c50e4a4b809a31ea4e4c6c12be915962b2855d255224ba4c9d4b318e606fa493c001121322f415147eda7d21fb2482c33b18b123ee131825d0aca17341c486cc8dbb00d4a4d8e68829730145fa8a5b12aa3032067c0cf052a052a2c8d14721860b3c89840cf8b1e164406785f706ee107c6bf864e8297052c31a82a311f616440a580ff0db923ee0a586350ff30c0415144b9897212d438f87270a0a20f20a5c29b0ff1033e067814b0ff3004c2c7801b0b1e0e1c7cc830882970a6c067c6350b2203fc208841f0846163c2af855d0ab61fe4a4888fb019e118c254821528ca24fc18487210296393cb40940d1661052e184933102965a4a067c2a32922434c06787bf120a24249b481770a0a49d494787271d9a5d64aad4909a67a151247dc6350ff20a8ca48859101fe10442fb841f0846157c2ad88fb21a6033c3df85910b1e156c484836f132e249c0d68bae924f1b8451184af0a8924262c797430b22193a482c20f1cea14cca2648fb88c612a410a893f06122e9472595d50bea264a3fcc59101fe0c0436ec303083e25fcb3b460bac761144b26432986522722263c4c709324162263d1070906414a0bdd2a3018a05ea171c8bf17f505060a08b5105c6131c1838ab6828305046e442e389ae2d720a0c4c7156e004c525820b0a8e134c25e84d116ba2d545a8845f02824a841dc8b5301760b8c5af89c10e825abc2a487150c0221145ad886d2f36195c1828d7f0dbd0b8e2638ab720fe1a2417189090ea2239439c862b16924a8c5a58383070a2d3c5a6892706da0a9c73844c7898e1fe2265c0b90c062412263c4d908a22d42171c2e316a223ec5ae84c709c62ada263c8fb16ba0b8c5a884dd09962d645aa84c72c122d6a263c8fb16ba0b8c5a885fb0e5e5b8443b8831168e292c36e8ab7098e132c30594b68dbb2d1c52588fb16ba17ec1718b512dc221dc3c980630406241494e80b90db92d1e47d8b5d05c62d442d785fb00262adc14d8b4f040a247247dc2e316a218c45ad8b4711f62d4c0098a4b060a2d5a47dc8fb088a2d625abc8eb169d2d1e55b82e309b22d4247dc2e309a22d42305cb550772502a171c7210e5e24245a382e316b6182c306845d16b2376c5ae88fb060a00545ab8883169d376e1718b5b08ba134c5ac42e385c637262288b5885c7187c26982e296af142498489c0968f2adc26d8ab70ff21174171cb5b16ba1ca439085fb0e5e24245a3801314961a9c1828b4f041211445ac8883097a4d3c284850b13822d542eb870716ae0b8c334940b26520db445e96e926cd2d1e55b84510ff313545ac44c796a61cbc55b87f9098e2d623fcc44b0ff22d442658b54898f13745a893f5098e2d5236ecb470c362d4a195c83306561b742e695a29073491cb4a827304da20e41f690e09b87137c56e4d7b857a0afc00e953a9a7f3144b1d4d3ba83a34ea697c5bb04ad33fe7e58fd704d63f1a66fc7211c01325631582ef10f131ee01794ac907708b4450826304c20a8441d4be58a6207125c8c63529212bc61e684b887b70fa41ed49a9973629445c9895517050f6e1ed8fae91c73ca441cd39504e6376a37bcb1513523d8a376d6c517391b26978842a8ca345148b591c881c748141f48fc080371b2c32889790ca2037c20f801b01c6116422a85d705361bb46bf821128e24bcc14b817717e61b22376c0df0ca2106c20f864e8ca3006c06f829f08221b2c224845505fa004c41c86ed0dee0a5c5f282112c36038403094d30ca225d44d797b49073006c06f829f0822107c365844908aa0bf414d80132e723b0c1bb836f0422068c9b380e129a64c1c49088388d93004c14f8b9111c64a5c1d6c4df15e10696298870881bf1b2422c845501be2f9410882970d960bf400d801301c232540d288b9075a4dfc63d4c958d92116422a80df17ca084414b8013161631ee6288e0a8d93006c5f281b90d924c5c9f886ca985f5e7c21546c98d960a6c1b7801b17ca06e422c80df04220a5c22482fd0d32004c22a80e10e1a1b8445c94d3024e25d401480430856023c36483d3095e159406293368d93004c06986c91c152e46009829f1721037e00d8be50026084406f80611dd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1040078385071209dc135825d1b2509962eb861f00ce010c020800f0e5a0e1439281eb0712115c20c840d0e0214141ba83790b6e16e42dd82651cbd0de66a48daf1b7e12846c2437580ce01040f1804303d606fc6c59343128e386a0afc15f08b252420afc06700860a0c0f881e302be3e64b3b43618dda517c75b8ac085cb103403342858832019a141c45308aa5242128cd6f2d723efa04fc58504e21fb4a874067850a094404f8067126235546a782e5050635f2172d49509463602142c09f00ce24c41c287370e660a146be8375292a06e46c0849d1ae10a1604f8d5504a224c4141d2c30c79094604f8dcf115e352a0edc57f27a5027e49880311ab20e1c1c194df013e379c6ba95151b9e22bc6da8dbf1b2a0fac1678d8929125b2a04fcd5912620e1c1c1809f03b6034c0099487042d076e4988067013e076c1c4801e83b73564018861f1f8504de31a8e24813f388404f80d329222e4430f8f151bb6352204fcfe91ab1019e36b85d71c5e09446ac89310e6e07d41c182e510d2019c71086351c9e034c2c640678dae175c71782e510d209446ac804d126200c4a6f839f0e6e07d41bc838307d60d846a38e091c0601cc31a8e4f01a6004c03395a5042e254c3bb877b05060a1492a81510f0a4774a948137013e21dc5ad818903b50d866ac83eb0b3a01341c181f885cb1b5c1288d59009a24c46f38d752a2a373c4578db51b7e36541f588c30c6a53e2128c6d71c5e35dc2eb89311ab20e141bc838729d235846aa8d431ab6099ca9b87b10f6e1f143fe84ab115e54246a58d5d00e60b1c186825117c6095c142863505ca16fc5f78361150112ae6aa8d610dae38bc6ad94df1b9e353c2558b9090d3024c7508e82842f0134018857f0b3a0fac10b46d78dae21a4049898b1d4238924c5c27904ee3822434d5151b9e22bc6cc82751b751b5e6ac8e9b0b3a24c41cf88691bce35d4a8a8dcf007a54dc45787b10f6a36fc6cc8d951b76219c36b863f2b4239b46d248699262262c4988e9b10d238941f396d5126121a674d8931070a0e2443485b70b76097c70183e70c7921a649880371d3615fc80d949f10d1406e4988e9b0afe0e141c185ed0d9e315a74dcf151aee24c474d8e2104ea1f1a6bacd75115e373a750c2731b5a3a827fec2770f8d3fa61f495e09fbb3f7413a826720f93f7682f826f20990ac615896e69fb33ef41f692229fa7063c7de4fcb87da24027e1c3eb230537d66fa93129f7710ac221957697cf0f940278be683db0e840f64fb3809a0facad94faf84ea4172500d2c714010ac67d7827505613ebe86b826f21ed3e3e1e483f09ebb530c2f1873f26713d467938fdd1ec93d368798d0a9deb180c1454e3b821e0d3c16f4d3d8b360f842da45c58aee22b42e28706993314a4b564c35a99e49e41604a058e5e2812238c56d08e122d645788b4933754244cd422b874a08aa0cfc587033d2d5e5bd8c9895e31d5477a48b38e5e2d5a44fc3671c751a463488af0867f0cfc2a3889e8d1f0804347422d853e08b2058c03f016206ac45788b2978708342a3967b00264d6a451d303186915d69998d3c857715d415d47cb8f96228a2f4c5850bd1287e2c98bc28b9f1b9c2e74a058e66287a238c57508e1058e135816293eb27d45024f29915e492278cc8af22113be600a975e9deb1afcb584ec78bd60982758d27312013a96021924e9d2f38c45eb4d6f83f607f40ff8a388b93033c6b7422d845a38bc00d422d852e49dc2c78d6f045a50a46cd422d845a163c3a885c90dce4c446cd8261003a0bf4b4e4e8398a236b4a8a826d1c05075e39f81d69cef3fac870826d2e5139c62e1861c8b4f12dc25a85a707a5398e359820f0a65395e0aa8a4a8e8f395c3a387491999395e686874f19a1392e01480b12451391e135907a9c6329d404e8b6c9c330b6490343d587be550c78c887482cb05947a8419f80ea54140cf85b904ee1b7428a83d48fcb0f943f24165a176059483047e5809e00bc63d92350fca1ec41e0c4cf07810eae3e28d2e82cb41d40b283ab1fb2381c20e90a29c0f00bca9b87b310b616042ce83eb29ba0ffe26d8a4a8757059401795370f6220642c08589217a0eac8b990a28757103485685b900ea1b741ea83ff0832145485b4165a0ea05947ec827704e642f484a86350836428c1f5916b2bc20a04069801e82cb41d40b28423217905962c0802f009a167413a841d21460fac78e880f102e20441d581649c03464c8238269224937260f481e1037d0dd61b683750706263a53cd13f28fe29e25c3c7292b0e560219ec341067908ae11594da910f009c03b88872af612e2325c64b181d2d4640788171022059692a877f02c927ee9f68cdf0d9922bea5195090e4a1ccc5a886a70e5a0e141c18e070e0622bc0ac8b8713f63a92457c38507062fcc457458d8b1a0fa444b4b5196a2114ca834b5181264054a8a83871fce381c70083871fce381c80a89311c62124423f8e191b922d44a4c4e199d2e099c7314e079c6207ac1c181b51781380680a8931012654542c683871fce35640f583832586124423f8dc9029e292c6b88d61036e381a6edd4c71e29372601f81bb291e3bd235ac54d17f50d8639f874d06c10ace35a82b327c5051e0a38476837b52cc5e881bc99874b644c64c73a866504262bcbf3170f2e1c7414c1f841e) (ReplayFast.packedGroup 6 0x106c3848701125e0a8c932800f283a4c745084b0b99fe09c413b904c95730fb485c4a8194220a8a511ce3114292886166819a943f47f43804a1594ea318463c973d18e1284e7a78fd31e6d284630c8292941317dc29587550b261c0436087090a5e0c4c1b64a0786261d5438086c10a5e0db2500c3590b8b043c141406780ce1712443c067110d12c603384b093f7019c50849c580ce398a06fc06701bd26ee03389fa935f019c5a7432b80ce0caa2f5c0670bd51f2603387c88973019c25c49a580ce2d524c7c0671a75262e0338b0a92eb019c500496980ce325207ec06701f90c9603383248653019c194431b80ce0c6a4a6c067259114ce0338532928f019c8ba493180ce45ea489c06725750c76033831c919f019c489414580ce0512465c067140d0c9e033832689eb019c27a41af80ce06ba461c067243922be0338a208877019c21d447380ce11ca453c067114d22160338a1e90f3019c8c3486980ce44b20d4c06703511c76033871c90cb019c782486180ce396242fc0671ee92136033898e907b019c504466b80ce19aa419c067137520460338a228ffb019c4ba47fb80ce26ba3f6c06713491fa603389688fbf019c46747d380ce232a3dbc06712991e9603388648beb019c2fa407780ce01da3ccc06711090fd603383f48f2b019c43c478380ce21823b4c06710791d8603388328e6f019c3e9473380ce1e52398c0670f051cb603387688e4b019c3b0471380ce1cc2386c06724d11bb6033870c8d9b019c366406180ce0182315c0670c5507de03381f68daf150426c84bf16591b2603389c48d67059c389462da3de32fc19d8cd882c7440c50a88ed02c6261a172c49f05c916fe0338a13003a49122bfc57f18191636a5986c88aff02745cd44ab94d602745b2449d84064ef220bcdd126410f06007926c8713019ca6980d114210e1e1478d9a870b019c131825f17a2003c00e80c70d650e0e04e862c86c716043ef430d822e059212bc6ff06ed08f624b849902c9000e18682c70b0e1b642dd83630ff61ff43e287b704ae000c11e4283a0a204e484582832126107420684191f9e42340cf908e86f31a7c0b2413986f23d0a02ac5a300aa00f41138585073e3b746c681db2daa373440785db04d61d9c92a8851109a0f14aa1824727be0aac09c87e92b110de682882832126161484883eb0c7a1f1c1358f1d101e205c92a877f20ce36347d9952f0d3602e49668203274e03621bac26b2a1d0b9624e8164855b02745c9428388364244141908a850b524ca7e84cf2a4d0a0e82890671e863c7440b87bb2b36496c408885b0efe203c40c925507d6175c7e1952f1386578434d874505020a0c87782851f9e105ca18908d297641da142c26926310a0e1e0880e84cb115407f401b80ce006a11dced517ae31841a98b6c846b010c3c441f588920ab20f8c1f103ea440413b91e883eb09cc13c912683e33fbc8248275205107ae0338ec683c72be41ab8ab88327327406d41378c625c6a08dc2c12546006461a92e880cf04dca86811b1c0a019c0c9841b1c49064e0fa8d8b00ce0a0c80a8d5529723714a718e210b263564113872d03d615ec20c840d24ca384c2828011074601d42dc94cb27f2190470b415f80ea16e49fc411b823604dca868067050640542c992651d9e35dca768d4f1aba003c6a58581059a08ec3dc878702be352c0338283202a353c1c2838904ba0a142bf8d5a82bf003c1c2838906ea09740af411b80ce04dc2c98283070a0e249328ecf001e046c1ba825d02be36ec6c9949504ce36b20afc2691d425254735411b8506019c09b85931d9e543480a838503c607ac1c18285037e046c0a08d851bd6064c1b68dd68237019c2c982831d9e046cacd87b90f0e160401783850712057c7408d95031e363c36e8e55298a39f20afc06702be1034033859305063b3c6d7926500221cb40f58505299612246d4415f81d60b342c080670506164c93280111ab2013439681eb0f4a0b9476f85052996122476c411b805e35640338283202a089c1c283891be23a146da82cd01d608d43d887b90f321e1c1428f07031e363c08d95351cce53147724137826e07c4132815f1e3e07d46df837900ce067c20c8f0e86f3019c2068ef084cb07c4255813704ca35dc017815f1e2a376c1c3837924690e1e1c2838904ee09ac6da8e451ccd0de625587b510ce019c2f686d508323c1a132c1f1026e019c1c2838903ea09946a583871a9e24943dc87b50f0e219c1bc803500ce38bc6ad842504d215fe6c7818f1ae10e1e01a95091aba52c43da88670506019c1c283892e920de620c8d7d1ae2067c4448d6b298a356a132c1f1005e3564026859d09560e1c1c18f9907da1a7c2da885f06121df494c41f5883a019a0f8c1f100ce22bc6e28e29084e128470d41f19b1638a4710857d1ab2167409b8067044e07c439681f50e4a0e0c0af8e25050a1c0470d86d504ca187c2068e13074616e42438e171c7e381431f928d131623d4a48426580ce09942068e1284cb16e41d18e210afa35642ce8227090e1b5470b85e71c7e218c9ea8e0482bf0a0cba48066826f057c132813704ca057c0338043008200a41bc44ab8b02529a1bcc0671ab2089c31a8dbb1afa37dc78f804d124a1ec42068eeb074601d43b280eb01da3a1c71f8efe84cb09940af437580ce)) (q (ReplayFast.packedGroup 6 0xf2e1e484b30026118c28185390a6e14f468e840f08220f34246871703a607343888c810796348c3378e370aae2484b408ba309f61fa21e5c7530d7e1e6438387fb2d02003400c928502ee27121e4c5030a6e12cc29e85391a3a101c4f883cd09ca0f2c22a8aa1079222fc5d1809d18290f2629e84b30a6e103c28183cd079214e468e840513e200cc2468b2506e6005464081251a46160c66a83970489160e24686570e2e1244b98450380660ebc1f88537096614f41e68cf30a7a14dc26c8b2508be135c69043738a7a0dca259c48d0966100ca4144b38866103c1e685390a6e12ccbda84b5122a1c9c0f385031a6a136c59a43cd8a7214ec29b8d19080634921a5c34b0f4507667f382fb024906363238de480671394019818d081a106c24683d9202a07646f18df91a86371a0ecc419092a3b8470e8d431e15063675f8d4700670f3422185c709ca160c01983cd031a377429e8539039a076438885371a3a05dc3488aa10a4e0714b1881bf066e2c941098cd52e9e20243c9815501b51a462c180330a6e171c29e8ddd00262c940aa8d668b8f11441e6418d9bba114429e853708862e8c246818d031e14f429b8eb91d1e1bfc691841f08a611547628d6f18290f3629e853b0a6e0f3467d844519dd102610a81be879b160c0198ddd09ca0f342048eb9031e2082204c53d0a721024222851f19e110261e685370066160c6ee8b99022e31da1e6d7950066123429e85390a6e10243488d0319e6275cbd2817708660f342e3842a8d23160c29e85390d2110262c1853d0a721024348c215037e05dc655440980663aa42c1958309ca123429e85390a6e340c67989d72f4a05dc0b4858f1d8a3afc7078e432a0905a634884088067160c246853d0a7214ec29b859302d200cc284840d197a20dc6818cf319f6275cbd28177081223440df83cd1ddd20de2849583091a0fbc41b84431a3120de2c98836997b05a4ac1853d0a7214ec10a81bf02ee32f41f7844b28ca51d468b4cbd8a7a14e4655c44519e120de25a806d2c6d00ce2c1841902d206142728ded1c3a00cc20d840d1e163b8413b8825af1a49c4728416989ca106c206841902d220840c78f0b1dc25e3441587bb1c3a045c94548218a7a14dc410845108862e8a0b4c8370832103420d853d1bda37e46f1978d104a206c0b48de107de208428e8dc70b0e358241bcd51083212546b948218a7a14dc5c984451731160e410848d09ca160c317853d0a6e20dc7628e0f04ee32aa41bc48d0b0618bc29e85371c1e20dc655cc0b088a301241bc48d04e609a46554821891a13942c1862f1aba359c41088371c1e356c13982691d8a32ae7478db91cb520de246862f1ace3574acd8e0e904312343178e0f091a18bc3d888192f1a3ab4219853d0a6e11442088ec504ee3052317c3ef2029160e246853d0a7214dc2c18ea9202a103420c84510886347468c9367281a55cc65e8cab1cf60a9c64045838b063afc1df88210f7618bc7628d671ab6383a317c5831d7e35541df4583883610342798821103a1eec413978d1dce35b47768d5b1c2913ce1df81691af1139624685831b0e13946cf841b202a36f420683d907de369c6d18db70c5e5e3a272c4e50b06361c246849108fe36c46d594830a4e0492272c4e5092236c2272c4e507ce36da272c4e5106e2064279847f1b5513ce2c18d87091a191c2798da72f1e107c6de44e5891a160c6c3814f0a7614dc272847f0d3236aca4185250cdd11b632080f108d9160e2c184951b61160e24c84191b3d12366ac8d4b0b06123420c84931b61356620e8d4a82d314f429d81689a9712346b58d591a9501f6042808300f935ae2c184211ab2367a317c62f1049353e46c8e788b07353c246853d1ad635d424b8eb9081a38742c18ee09aeb353c2468497083235d42078eac9aeb14f47078583aa5a20ac3dd858304ee5e4a6b8c5390a7614dc69885251a4935be2f1809d155935ae249848c9ac309dc92f4d4f9a9e35647628d4f091a124c20c8f0a9a7b1d9c42c8d3c9abb0fbc75f4d5b84ee566a6acc4970919355640e882708225e34756407d9cb601f47564d4f8836123420f84971a97124c75c4d4787da359a246cd83091a3c84211841b082237047658ef32f1a20644078f1d1e3512362468e2a9a7700dc2c283b0891b12346e08d471d9618f46c18d4707d23b2a246c48d0f622064bc78d3a891b3c6c6a38ecb1b062104acd826b04ea39bc75380e5010649340b282cd091a066c46c8f029a8f351c20e8dc09a8f10642068f11033e3bca6a1c53d2a5a5e5c4154d3b88263bca25dc1c524724c1c25d47dfa5ba502c10c875b0fbe5efa65fc2ab0d56501a658c6b1196132768f295ad23213256006801712b92f8e75e9667296d2f46104963e87b72f441f383da97a32f441f183e11f4d2f468bb91ec975b0c1c3374b9180ee0f425adc52f0cdd252e0fe894a96ab436450c45438cae150a5a7c41d07e12cb62f1934494132d747ed492f863225a22d4d3ed0b52019a010c4570a561d54984892f14121164000852f0a560c4c3aa854d08a2106c0ee81df03c200843758b2d0cce24243f64b2d80420db459692db143d2cb6184836d175a0a8a010c7070d7a1b0435d8021143f000415188bd1c9d284650f870882db05b48578164925f282422c80010a560c4c3aa845708a2) (q (ReplayFast.packedGroup 6 0x520c0dd8ee9034200fc0d588fb19be26ec2d494cf01e61e942cb87b701660cfc151828114f20f644ad89cf165e1814b6b880510121f843c980d909920d343bc82df009a08c4780450786060c1c3518751017a199c334853119be1c1c0e292370b5222e447d82930c5e07d42e7450383d24b1c37f81be89ff056c3d34033806632fa12ac03304a90dfe019837e89ef00cc724437d80660df2279c03315ed139601987aa896700cc3b9448d80661ea2236c0330e35113e019889287f700cc42b43f98066214a1e6c6f50dd618aa1e4cc992bee4a3a1dfce990dfe560a1d7c20f0bd620ea1cec6e90c550d2e026859d16a10d2636096268653115480a423989c228ba0e6cd0f15322e646668c0b0e8606364a281d11d1505a67718d0f0a3a2e62095c3772e860a7c0958c5124a61074210922d05620a0c24f977e82572704b9140818c6a1d6414f80010cce19a445b86a30fda3cc437586bf060e020401f88b92906534c71a8453088e0f442d44081853e19a40008667116e1d6435186cd060e1cac6a287ed0dd60202061c5a707a1020622b829f000222dc31a859705fa374434380810d32114c70582b1139e21741f48d631a66327462c40b182b6057445a40a785fa245a042c32905a101f60d389ae806701f424c812b006602c40428d67010a3afc0428e0f010a01f41f684831d6600cc06180a708463b12061c08500fa05543dc877d0d3638e2053c0a71082396c16982cd1a9e3a3a053c26b2b3502160198085091901f60958033091a029c03e8ddd1bc202162c9808187de3b3a03ec0a700fa00cc0d580c3091a05740c6407d814e030c01981690026000403e8081034201dc45f4081814e05a40098001006600fc03e88a11e5101f6019848d00fe0214040813f0e1a3f9c62e81cd084e01f475983cd1cf1073629e85390a7614dc2808d17088a34920b4c0c3091a05a40c6c62f006600fca4787891d6639e41e6818c82d3030c019803f036e523c0b48eb308fa3ae20b4c62f0919030e09580330163107475440a7839a05a401980f9014e02c40d5922c814f00cc24686472602029c00080f9007e04ac03f802700ae12442108ed0816300cc24686472602029c06181e7010202c2061c033091a191c980812b03ee1c3425796f709223b42053c0f9007e004cb508fad034206ac05380c3029207da0b4c033084205a20e6c03308fe12442108ef6825704ac1dc83db09e608e401984210826073211cc12b1d7e0f841df881d104e06320e6c1cd103a209c29e853907f615441fc41cd89223b820c6c0330846104c762978f1d5904ae20e80338066103c09581cc82d312640c64033825600cc27281691bc65e3440c880f293a37ca0ebc58f0de217cc3cc857683a72a840098455164a136467941cd806605a40c6c4911bd905a624c8032825711b41e4812b020e00cc1d7848d0cae1c5c0e981cd0e2214dc1a4864726020d2c2278449000205a40c6842b0a12075c19b932b25aa117c21b84f50eba08e436f888f11221e84405819907262e2a11cc1d30e2214dc5dc8ab1132a33a20ebc12b00660ebc0c6842b0a1212341e4846d0692191c980844f089200040b48447069614dc1ce87bf09665e8c11c8bb916fe2ed45b381d7028112cea068fe6873b11b41a4812b00660ebc24686472602113c224800102d20d2c1ce97a31fce141c092439d88da0d240958033075e063421584f7089e10e42468647260212bc0fb843709ea14241e48449000205a4223834b0a6e08e45dc8bb509660e74aff44b389ca00cc01b87190e2e3a4c7ae8824831b12341a4834b29e905a6323852702ee10ac2c7818d247205a2227c34b091a0d241e4812b00660ebc29e85371a46113ca7a842a889f14dc1e4853d08da1c5c0e981cd0e22149c5d1855719010d2e24683490c8e4c04236812b00660ebc35f844f0a4a079c215858f031a1bc42f980bd1ad215dc46797808693041c09583c908da0d2c1a484ff0a021c9c0f384b6869311b409586c70792139401980370e321c5c29e85370a121494293823917462ee45bf8447176a12cc41283491eb912ce019812b08fe3b6a11cc46d0a4a14241e4810709ca123432b87170a7a074c0e687110a6e08e40cc87a1111e1b7c691844915620274613423988da149c29283c90a6e12cc662835f047112ce1e4846d0a4e14dc292834704710d2e363848d0cae1c5c0e981cd0e2214ec29b8cc1096635c4293834a89671b1c29b853b1982123432b871703a60734388953924ea34c41a5c34b174d11b61e485390a6e12cc681846d09b22cd2259c5390a6e0f2429e84431a3911b61e485370a7214ec692848d290641fc69a853d1a3a24541e384d71a050f3641a846c8793123429e85390a760f2410c8445079a520c68b907f138e19ba1e6c451091a0f2410c83cd0c8e4c0425988d30cdd0f3609583c9088a041c28f86c7127e54e427f83cd0e4e4b72259c6890fbd0f2629e853908a211141e4851f09650f262468f93079112ce59184d919e10f3624686570e2e14f40e981cd0e2214ec5d08d1b069632ea095c12b081e12347c983cd261204921e6c48d081e04ac7c9946487973e4c1b9866f2f7e0f26a32812486e714bc98581248257103c246853d0a7214dc1e684b31a3a140c1e483cb164a0dcc34494d3024a0f4cabe81771c6e04ac3a880f90f05) (ReplayFast.packedGroup 6 0x13b4a5445bf8de218aa29acd3d0a69169e33281648a0f1a8c1e686670cd222f201bc037006200f479344838a0e120c55e40ada7da02b441f45838dd21bcc31545659412433c13c90c28a7b0a94bd14539a9860d6c965945a8907044408b8aec88f311e424184991f45141e088811316d911e67a2847f1e950c761e690030fd90c5e42188490fde1e4498d831683772f5c63e85e318f104aebda86472c1902060dd8081053a114c18e841d07b618d414c86310fda274c18386a308ae0a7c000812b015e02a4b1e854083770c7420e845708a60c1cbcd81ba87a71d245e8407f80fe02c445c431d88a61d64183850708f2020414c86310fda274c3398635083a111c22984570ab60c741e9914129a6382c03e81388a0f114c2238d2a899313241f483e71f81132690283ed1f5103ee07d8d388977370c61344b58e4e1a2407e44798e5a191c30796de889b268c81a83e31e6910f664f830887eb3cdc79382751e590f2662286b715310e1e2c389250daa3b4a18ec1e703be111c2fa42f9854e066a11cca630472297a15cc02f27d508be6bf944718ad08768c2917f091e41e209fc3251df9040e14d80e50205046e6af8d568207040c324869d0026040c14b811b06120bb495480e703d5046e081801518a2004c22c963a8207005432486a30ea20bf41608dd1003a232a00ac6fd0c92575400a813f020607cc08d821d01a20e5c177836d079a18c49b6831b05f61144110421d87e2039c070844d00ee42240fb411b845e1bfc37a86fd0206159409f80150c925754ad382b90c920b0400e817b057e0fc2081c6490dea005409f81030dd61bf43348dcb06320b0400c92a32b4e402c11783f10f3215dc08d923d0ba9040e3348102827f005437e8455027d040e32482fd0ce1005600a82fd002a19a437f86490582004493292a31fce215200ac6490ce2040c6e58649058200741b386ff02f64a8cad386f50dfa15742c982f9043a005217cc309261205f425a82bfa66e10aa081c6ff0dea040c0be93092d25087610e864c82071bfc37a86fd0dd61924117869524f250341e68103251e1e642b2847926ce10f415f829f052e187215fc695079a503493c928f0dfe1924081847926ce10f437586f50ff6005c37e83c9250a011c33885930af2585446c80151c960becb268a27126a27bc4798f1d06962354372815516150ae63db8014827f1bd4324813f057e1bac2c982b90e7219c215cc2b90c9204fc15f85930dea034411788bd11a216fc33882f905fe008411042b98c9204fc1618011063904fe09f801105720c762c9845324c90ae618c85930dd608bc15c83cd038e10342ea42b98c920d9c2c9822f121104fe1b385930c9208bc09f89090c920b0418c8593045e0f342068b16827f192416085930dfe1bd4375822f116e1ce42b28a1a802b04fc1b381430546192406892530582559418c86ff0dea104c9b396ad002a114418e82fb26da088418d4015a27e1bd437584630ff6516437a86eb0d261bfc117854d05f6078430a80152d25050e0a186310799050e06892530c920b04040869508ae114c0be413f8c92034492982c281a304fc1b486490dfe5c1c161801d01a248bc37a86eb12d1034609f864906d20b0c15f81430032007437f86f50dd60dac1778969131e034443086312bf6287a068c29101a24db20a2c28d04b904fe2978029027e4a3c32482bf23c6192409f82c302e255cc1078ba881a3183c068413f870e1574324897d0d8205d40a2813f05710516109829505ea051215cc2b9005214bc5fd42b987ea00a418482b90c9211e464c86c1180e14bc15286572bca14bc19f8575100a1f84b0d852f082634b4083963b233612de1a682dc87eb00a493c8308873b18c4315413f841e4cc409f8efc870f00a4a144329815a1bf437d8423038a48e419486fd017a163c37386f10df6191c98088cf2f02019a194c0ad0dfa1bec2118329005248e429784b702f90ca637d86fd084648dc0e283290dce1bc4056862b07ea163c22a839d013619241c3439d8546084c030943b01fd0e1e37386f1015a18ac37e858f07ea0e1c37d8423246e48e4194802912e60a5418443298dce1bc4056862b07ea08fc30d841b002614bc07f9556847f004c3fc40ad8c86163c33880298cd200a437386fd017a02b42f888e107e902b601486fd017a1b9c3a880ad04230e9c31540ad80521bf437386fb0cce19a43a8809b00f61cbc05e88cf0b8614bc0098211015a2f94a3892e102ee115402184bb037500a633386690a5e02cc1b486ff0a0e14e41ce809b060e0ca429d807b0b4a034c1088f0d0992185c5c3958112723174a4784a508aa00a411f8e0a8a770a7c00088b6865302cc1b48539073a1bac3338669065218345ef43298166141c37f842b0cd2199c29c809b016601ec108961b0a0e038439a8329077e402c1838369073a14bc4ad82c508aa150229cc0b30a6f1bac3f6450781661bac33386690a0e026c3f6450781661bac3f680b306d6199c33480e5000222dc151409b8502026c45e44c9801e557a1cec28f2cdd02ce3a880b30a6227220ddc3db0a8102ce1818507016606ec43294b28377020407281ba82730ac424c8fdd027106ee35180bd0cce19a43a882a3143e22f41ce89768167141c040809306060c1c3518751255a02f433386690cae14bc08394d31172)))) (q (q (ReplayFast.packedGroup 6 0x6dc0cd82cd17fa04640868013151e26e44de814f2a7a3fbc868804d012e10644d08572836f02b449f8c69019233a4332804705f6328c1838ce7039e32cc5fe850900264a8c18c8e01036e0a8c30f841922b640ac2458fb904d21a3410e41b7853244fc6728cd50357180429c40c98a6202b41b4893f18d2011c10781bf2c6205c40d594cb0dea1bf400a80292d3e15d449f80ad06d232cc5fe804705f6328c064864d054e122480990ed04d2459a0d5c20f008e06fc49f80ad06d232cc634830719ce198c17d81a399465a0c17c41a1a0fe1fcc66e40ad808e330a03fc0471ce901860238c1e807f09b413c8400800b03940db800512fe0c0c14a807f0356011c01f841d024e011c030967723b60e22002c1b7035600fc002946d0a9a1c7c0e1400581ca108c01f81b5017a06dc0d081ab008e0ebc1518281034644fc2318163015210741ec8077294a2544013948f2b6203cc05183090d3202b4a678c5712b6001441043af808e00fc0408309291e478a0e1c0470c09068e01f841301061d7414690df00ee11040b140ad815a00a49f84163969e118a002c11b0562167400281da823f072c184408ba582022a08ed1c7227a3e4407fc59d03f1033e00980011929032e15c866e81932434058c83b04d609dc8034047823a047c49f8013029e0c1c0ad8301008e02c4a4c81af054203240658e41084a03fc9418037184a238c3b9883905460fdc30f91ac8197011c08e80c90026047c0ad80b1035e0a84a4c8301060e24fc1518c5108a63092064c11d023e056c05881af0542083c2f58b7b02c502c60d1823f0192068c180815b023a047c107801300020a8427f80cb104a02c4370801702ee070c0678ec30b7a287a0e1c20f023a047c15086e1127e004c0e18293227e560493f842a8387047408f83af25e210ac2ae8f168193068c023830102b6047408f8013047e032415080cf0be60ca447883af1c9d068e2298047060e047408f893f041e004c00081a3038602a4209888702f9068e31a84530342011c183893f041e0a644c5918e82c7011c0ad82fb023a047c10783af0ec215b40ba813b06610326023815b060e047408f870919be08fc95483af1189011e29980130002068c107804700ee22fc044811f023a056c06481b5037224fc0b183ef01fe10aa0b1c001114e118c2ad8635185d011e0098001023a047c29980c905420c04183893f0972011c33789251ca6103423185950c6e18c41b7808f0d8a1c9c45040478026000429984b9011222fc023811d023e0a840da8307127e08fc150808f0d9e053c31a8e53081a058ca528c2511e6235449a44b9823a047c29982a1034606e40ad8307127e08fc2298631097205f2492c635047d1e9e20c83f087f721b41fd4433886610aa065c0130002032c3d34921811e40e2484c337288e2fca45ac12512860a0c45a88fb14ae0d4c52648fb869e0d340a048b594e629641ac8a4e8f2f03ac3cb48358ea220d239ac7352dc91fe63fc92a88a07078428143758b0e0dd20a4c14922dd1a360188fc283db089c0f642bb8ada0aea238c68d08e122460078890828b0da445a4087810e0512059c32901650ae619480d0807b00f415c48ef8b2658da307c29f0c1d237e42f857683f301340fc432b83ba0caa2bac993037911d613784748abf0e2c2ba42bb8abe0aea299c15d0a65234e46990b5213e121485848d3ac6a127c90d459f9df65c62011c023283207442cf884491a30a3c13186bd0c5508061af82010a36178c59687152a15233e33c83f8917b4ecc0e488de917739146b148b78eae31546478702916b50ac14f80d1183122be32f87888adf0d4c04e827e83ab180c102856f123a20241f081d4896b12d435348a191661c62449c0832d0d0fd61fa8f5104ee09cc7cd4891803a020c46248578172567c9c8878b0e1e4daa429d3872c363232045c08b1f5520fe1048203161d0e4e1c99361176520f60ff8209149920ee8208269231920de969860c906b19a498844fd86ba13f2413d685115d20960ad815d03ed00de01b95171eb600ac7f142118ea20842410cb0523bd207601481288ff304940148e8c8fd303d409447df94220dda3edc00f002e22e447747d7810259da308d7ad02f9183e308860f2c311ede1f580310b0a278a3d5d1692a511ea61d1815e8f4b3044605939d17e91e8e3a4874517fd1e263a197a12fa51de610a852d03811dceb948e7704ce09cc8044771a3ca40948ea91df033e43f23aec0bd261a020c0d081ab12a2009c4c0828d00c11ce684e87352166448a39ac27515f91c6e1418faf21711bc632480150ce513ce1f688ba82bf00ac2bd815e8093012402584f289cb13943eb82888d0f17dc2f980010dce1bc42218411088a1efc38d88d10aee20f4343823f25c51c6e2fb85f30002199c32389a502f916fe37385be8e330e5caca47179902279c6494711978624f45c546fb8cde587c0b246cd834606b40fb46b7807a4b7a01dc03b0072570a34ed5db0d23049414146719bbe0712326cb0b19fe417c134907c8c5f2d0468880631565030e21c80c282030404b1942c1857a4a6c160461d87361d8a30dc2d305aa05920ebc71d0de21cb40eb4617a6a22fea30acc4b2e3118363cc83f08c0b1f2c18445efa4a617bc46245f18ee21b922e3c58704ee1b722e1c3e72da9113e3ed844e89db) (q (ReplayFast.packedGroup 6 0x150626a8d0a8257347c2f18d2280cb116422a841b083a019430a800f00361b2c009829b0c9a1a943518043001a256420c840d0892382c2fc86eb0a0e0f340fa87fb2cfe04ac67c85408c9b004c705964510ca4e2230ac455276e006a18fc459126d04fe0e18c1503aa2f3209ac45501431164009956880d704d430a406580ca1a6436540658036115420d9015083210740328fd7092a4102032c41d08aa405420d92290832103406980651f823d945098f4f1f6e5b6c03a8f7b014203840738787027e1ee4a5e8f8c80cb107422a9015083648a414d8419081a034c0328ab92172417c2c08be7214e01ac3d98f7120e501ae20d8455202a034cb6d907d08321074224959b04e60a0c2fc80e7052e1bd418f406580ca01d424a921280cb004c069815500ca1dec3c280a1030a063c7ec848280cb0194035804d07da457a31dcb332045183e141815507e917e633883768be31d343d18c0088d747ec5e28277025905ae37285f10e75013e2dc859b074215ec428804f074220643b2846b02d65e2a108c211167117de1cb80f72aba0c640d68087064a0af22f9c0430c75175e43295108ba308142cf41f98b3a0fb40fc45c9847a414c24d910e8b4f044c2d345a58c6e1d8a282c62b0b4a1412193c28f064d0b5e16b816505aa3cea16bc2d305ae3d9a2dfcb0909c2335a2dec56d0c8a1924ad1458f8d7e50022c4cb13159a080455d44e989d21b5a27fd6790222044c5b944f38cda2e04322833089471d7c98444a18d422204a89442397f2300220fcf5b04ea3ea2208cfdd05050f5601d905286532e2466643159e8a0b347c040dd883e0372189c1250a710b961aa93b4817b18d405e42bbac460592132cb730a162dc2116c04d06c50846023925683eb4d9c9be836c83af240c0238ea4817b174405e414b8d3e13ca091c00502323c6205ec123017a0c0c1809676817b02f4091814b08c61724869414b824602f423184110c1e052c3df81f48297048c05e84630c1e434c09180bd08c610e421b814b0c1e106c211841f03ae08441168047104a265c132823b0c9d09965a69695248e03ec16a827307a108b605e812308c610dc0eb82110c1e0004184822d15562132116c1d70ca6075c09180bd08c6183c21b8211061217dc15d899f1b424b8a108c5f3000212fc10886c10709075e05e812308c616240a5c0bd0002075c3e440bd803608b43e486fd029611540918013084602f42f98411083609942de84ff2e3604941ed804526ba1502132c7c90206115414d8123002610f20a5c14b08925ce400d82970b1e1c7473885f9043b1fb4a88414b8652006a091c459088a108c0a580210a5617cc189852f0eaa048c2c7800106e6071c2df892704ca1bf4323864910be0a3c96b87d905060874810902d12be3a5a10ec283120e127c894414b8f92048e20d8a17062a14ac2978755024609942eb84450c9a0dcc44a92a3043a12840a589a914460a8c08b953d17a64154941828105ca0f5483744a19d6a1fdc4d584a3094247ac3fb8c6d13550876222852b0eaa099410e9309130a0c22326c3370aea1c120edc59d03b50c56132864d060e24fc1bb8d7f2d2a0c52326c123061212a41bb8d7f25dd0c56b1191cb23ce0c547ce9147006218ce1a58874824718cc93c81cb251e5ab428f81228c670bec17e82652d25183e1808303062659da2e8c41b04c917161cc82208b7b1c743f645758fb21b046bf454d852a30c229ec6cf0df514e61ae85c48a671a3c7398c8289ff1b9c41a44bf800205c225cc0290c6a14c476692948917011cbd641d78d0e10dc0eb43df87be4c9c7c543df87be0fac8d54441872e48ca200c4010f29008e28d802283ff07fc2878dfc884b1a1432a4401857a183c48943f782ba08821e8c15917b613745eb43bd808e5eaa1d7c04d2a3209021d3c5d10c650bfe10f82770cf50be62ce859b22ad0b762c3970484db0ed42389314843b0f3c1e885672f2107ee07b943b008e04a20e7c52726d1070e0e781c3183612f461141cf8386306c22884bf1819070e0e78ad903f6308c18081cf15b224fc5ff81c318525efc5ee81410c0e147c61041c397fe073c56c801314c224fc0a081fd043a30ac49d851d278a197c40287890fc230840e18bdd06ee045c29e82dc843b073cbe18ad883f7073c56c830709a630a20e7c1fb039e12a410e41cf839e09b449d814f06ee1a72136c141039e30ac5ee835d029e0e5c34e41cf839e2f7210ec4db1851073e0e781fb89aa308a0e7c755028207ec0a7821d04da1a741898bff06120db41c686070d121b040e7426d91f60c4c5ff421d843a23ec17a8bfe843b0c4c0a7869d0d2a1d540a081fb17fe0db41c686c10c0e073e404862b184220c42fd81812c0a0fcc22c8a61088a4d5c60b41c3828230ac5ff874303fe2fbc1de8bdc83831a24b2b41b79682444c56d41a3808e083c0e041a1842605dc1228005038105c601487510a621a9c1d3931680830104449897b066905b6041898e8233004c0ae815b1e5103261078047019204360098001015202bc4ae40c9927e02b419b8047041e31a40648ce90cca04340df963102e205d467089f5196232cc08c81a105fe339c312888f0ffe590c232816c8343068c634411999d219bc17f8119194504360648bad0219046667094cb0341043649f8c69019233a4332804702ca) (ReplayFast.packedGroup 6 0x24b45e4422980260a6428b8c49097214645b24103844a08a413e40138026342c26985411a220c1c58d4013820612a45cd801302060e5c66780bd13ba31e41bb836d0c0e34142908af103024d9c00a8507011e2f02081c0130536040cab7429b8a5e2e6c63c8013017a0a6c66786071a0a14845788373002a34442608cfd26a6047a14dc3970025040e49f960f1635004e0098b9b020624fc68584d3060e3442081c013173631e458d81030536333c27f8d130b4e001425f44ff8a5e150225fc2050cca0d4427f429b96360c0c26d8d1082072c6c0818ccf0536004c5cd84bf060619ba25fc52f097e574a081cc790226004c5cd8103050600142bf4103817a0ce41a88cb91a2650ac068c10301a115fe102865700262e6c27fc54125ee14bc6828d130a221e22009cc7900260d640e1401398f2045c0c28283024a004c54d857f18f2061408b8283024a053c60681191e5a3f8411982311fea46b427f4369a8560da415c87088c9b09d413990308bf3089c3d44455824a11522f6c41921f617b40eb847d21f117b6141849521f5163e1f6858882ff4d9c5ab8d5302fd162605e91e50b1e16248e3458f89fe103420c8093017a1dc227fd0250b1e108427f8123050516162c28817105621ac69d83d90255174603a80ed0eda540a2c7c41d238d1626b4a85888b1705541414589a1fa146cb6a4561a04a041c87e91e50e72158420691c72d2a18f22b0d5050f6a219c3dc87870f6220642c3803523aa067c03a85b92a663944a9692890bda5e2c0fe81670c0206643cf925c8a371cd40918735050610748e3842109ff127c8ef44e5a1e2405c13b91b8899b3f5413b90b88977532c42a445989ba056222ac48306ee0a0a224c005261910f61f6815523590e563db952e83f7010c0fd438980362a2a195c38109c90c7e05c870f0c12331c4a28b92839b4ed40e64313888a33d2179c56b088a331a16ec0b70ae50a5e45c8388842f011cb1841df83fa08245c141d58ac2482c1f591ea835f02e405d8c4283570fb4a3541318b160b72097c12f02621dba09fc42126cd04d615383392dfa0e42095c01b2a5a532494440e79bea0a0a070c23d1f56126c7a240dfa5f60092069c37117020a0a035c4ff11065502032c8fb1a01006e035829b08b2004c22a8065003600a4081843c80cb006c22a806b053611640098103087a004c22c80bd053601ac095845501be220c28480e100ca1a8c09280d3079a5a54072c4830505034e009845908aa01ac70586670cd21a6404d80df0256220c28480bd00ca034c072842b011e085a070c3370aea23ec3848cdf0fda24aa06fc45900260a7c06f8b3b08aa136468540df88921154035829b017a019422c801301c2037c1848103039604d2070c44908aa04ac035829b00ca116400987510036199c3518029020606ac07380e107b5039e3a680292cf60e5440287e10cae302c6798b1918ee2e646f7813f0c02044c71d938f02c209dc3e140e188aa1124179806b0536019407080e7052e07dc0d7836d079a0604b6941afad2a0cac20b87d8835700a4351875103ce077c09f83db0fa61bac2ba9694827f00a40928c0b163231dc4eb8b991bde044c30382831a062f0437f85070b1e2d5a09acce307b62c6467d84cf1a1904ae14d801308b206ac586845509b23332050c7070aea0a0a035c29b053e13340508455027e01ac09581350bf22e3209ac29b053e004c50782010c9a1622095c29b06ee11640098b8b161a0c4c674406b8536004c22c80a12cf635fc09a8509276a04fc224845506ee04ac14b806a82571164009829f0d3a2cea035d3b50ba21164009829f00d604ac2f18b3f03aa313a09fc1350a12112422a829b014235fc22c8013053e194c0d793b515ae0a5c09f41af8c9e2ff209ac455053602846bf837701ca02f40328459002610ac09a81af0282194c5fe8c030a36193a09ac065017a039421583f3053602841bb8135035f039405e8297011e314209ac29b00261164050967b1afe0e344048831089211540a08653026a30542178297179904d69ce84ba8143115418f844908aa039414d80bd00ca1164009829f014210ac09a81af1a1633cc3008ccd1a1e178caf841af81ca02f40328297011e289a09ac1af0a2e04d20d7c6710d0906ae14d8455002619ea050c67101ce0384266829b0a12149c05088f50dc206bc141868508b2004c0d58113167d06ae14d84590026199408989ad16190286284844908aa19c407384cd00ca1164009829f03ce19b434285d1014219943438b3b03562c92343c1130cca059471b85f513551a1622a829b00264ed433dc4d125f919b628484550ce206e433685d1276a19ea2e8c459053e3d342e8466d81ca02f4032866d1a6d19ee14d80bd00ca1164009829f2ad213545878b070bc634da338c4cd0536116400984552e860c7c1a6835b1626137c67446538f4a0502266c0e508aa0a7c26681bb0ca619b6032924704ee03ea32acd7f02ea315a266c6530536116400984cd053e1154224865509a21c5c6344655ae8231dc6308c79182631c2329c45900261154488464f89be32b210bc16b126a27bc10b88f28c2b09644c745d185361164009829f163233346878d0b2e821742035c459052e01aa2fcc0130b1211542fc86150402193626f8cd28c2b137c5fa45f989be2e0a19dc33b1fe1))) (q (ReplayFast.packedGroup 6 0x336a0bdd4b30b9a3512058c0b11f2205ec20d8f9a82f702c47c8840d1f2a0424796817b1f2e067c7ac417b816210647c840b19eb2042405880bd07e902c6084858901621ee440a949d1e59050e2f180128213108420e8f971f22048c24f8282802700b400940b18b02566c7348f2c8153087c17f83a8811b108422980810c6a0a6422b841d011a301c4e986c1053a00b431a812301520ac44e7876b07d6127c38d40a98da623fcb4a97ad0fb1023631a841d0ea60a7c00080b10b2a158c04686350ea60a64058829f088e0a7450880a90362069c987870d172102c631a8631083a00b43a9844705321b3c14f81430dd602c40a280a9036a06c40d3825d02121c9498784b0821318d430f9103130e03544d59243059a08da058c6eb053e1d4cab287fb016103561ef91a523420f947c040b187b600b2046c45308ae1f5a016c29908ae02c40168c4709a63112016c29f01620424016833704be20240468801257220c404f92e3094a111c173838b267e4e9418482e1103d027e0238610811b0a7c0588109071600b419b84570e8e02349da8a9917320634605408d805a115c14f80b102120e2c19b825f1012212c31a85090c6e0ddc1b687df002a14fc0468c0b028207fc604408d853e0424058838b005a0cdc12f88091096115c1b6850906ee18d431b87df002a14fc04f86310e5619dc3a3844710020dec04680d50956027418f8b9709d60fe204fca51013e2a6206ac38b01a90236016863502120e2c0bd86370a121f7c046842b202a195c058829f066e097c402887d06da18c41bb872b0cee115c00a853f0ae21a842238809106208a40ef86351282187c91481cd12a63cca114c4ab085e0ab454a41cd9ff2431c13b9158811b00b431a8109071618dc28487df01620db41bb80150a7e111c0478fdf2d3e02320bdc093053e02c4084838b005a0cdc12f8809109610841b68413088e115c9b381cd01ab1d1c1e481df14a2027e0ff8a96805b04241c58635005a5d0c11d8229028a0d34482402d813e02c4084838b0c6a187c2c4817b01aa048c4e78283023600b413481af8b0215ec87f40d5853e02c4084825f10061f3440092b902f6162404f8093049209fc13d857b01aa29ac9ef844715290356124829f016204241c5825f10024ae440487930b12024c30f8209035e02e406a829b050d06be04981af021202c41e98c46835f111c0d7425f871e0e341048a9c82f7027c04980b102120a7c52d8c0f02f62f22114cbd7071618d4ba1827d0475027e31a822918a22f5c084838b04be027cba1827d867205145f4409f84be0614084829f0c6a08a46288a5b041202c4607951310024ae45e480b90c3e162404f858106a239a43d9885b0b663b042cc828a813f18d430f90d521fe17b47f0809f21ed097e31a822918a204241c5861f0476097c86a90ff0bda16ec01b85e921ed097e084838b0476162430f858106a239a401a87b304fa216c91d825e845304241c5861f045208ec2c483290b020d4401a827d2a0a155412f43518b121604084838b0162187c7968ff5053700bc134425f8c3e3522114c0b10536097c6a982290c6a4aa464342298536097c0c2808f049204241c580b10c6a5d0ca88858917d60ca4114803504fa171c13b978323b10ca62c4861f06510a6e0c28109071618d430f814502ea5d0c2c4829b065317b401b90f72306430a14dc10907165d0c2c4808f049202c42c08229006a09f431e85c704ee4704bc186310c6e476436897a684fb18d42c48109071602c430f8f9b228a09a68d68d97029e4be2114c5890b02042430f8f2d1fea00bc6c888572bbd077e10481af17a203643a48791173a201cb6841cd94b6303c0d783d282f71d249c941138416080c0ef8ccd127e2c1a084c29d08ae02c471e8ccc8163115c13e8109053a18d414c829f2e860734183833f1c16044c0408107117208a49da8d0f18ee19946ea8789100a340c3f0852716ae02c416f4113853a115c084829904fa5d0c0e68307053e0cfc089836f04524ed46878c770cca1e2468182fd0a4e05ec29f4113850602040e28509276a31dc0898b18839b115c08481cd04f9039609280e4839b0a7414f82691c4e0732134c10902d108a6084816904d20a7c14e8307067e0bf413e8109088e08a4ba1838d101240f44188cf31a06329458c842f026613b2134c29f053a0c1c19f827d02121d642238229053209a428b956884d306146878a992d7633cc63b8b190e862f4433283510722130c08988051012200467d87e110624ae4344846f05be10bc9ef86a70ce609a42bc86dc84fb042414e8ccd19a6145c14f829d1516082c2238cc719a61e6c1148843105a10bc1f992b927be02e43a0924b04fa2e0c5fa974304e251549918ccb0d52587213ec29f053a2a2c669802317e9042614e84b904fa0a6c66583291706059c114829f053a2a2c05c84b917062fd41b9810885370a7425c827d05362e645cb850b06e64ed214dc29f0452130405c829a89832a6452d84bf8a3224b214dc29d097209f414d8373097e27b460544bf82ce02742898bb086e712e411d429b9a0614644968c0884fb18d414c875904461afc2928669180e1bc429f836c8453187c14e8299187208a462484b916ca115c622851904f908a630f829d053230e45e483550452115c622422984524ed213ec0130532) (q (ReplayFast.packedGroup 6 0xc7605e89ea85b702f41b442a5829e14ca0a2c635028909be05e836b0eae4ab20afc22702bd097e351831c80671a0401940c3880210ea02bc0570185000e1378002827b0c1c229807f0a6224fc3b1807f0a4e011c9c197ad0a620ef474c813d08320fc49738799106e0c843e1409f860e0f6449f809e80c3111c0308047005a10641de97ad2b0a0f6a10fc061084202b20cbc637073901860238061011a39d2030c19700c1074e723905c832f02f4023820f053a0dbc0ba81bf05f6187c0098b5f10c21ccc0c2814f088e1074a5286370c620a643c287b7122e26ac88180d5059a1e5a0c1cb99013a12aa0bfc705178616a438841359c3e2efa068c19703a2492a059c0b304be19c433283410166034412f8671067218d422381d3053a0a6413e85552896200495c93df049202a409185a681a302cc1a0829d053209f419f85550cde02cc12f867101a20bf42e383a9049604d2068c29d01660d0419c817f0cae0d0413e833f0166097c33883410672512c40092b9100a1f8434c835b0c6a1a7434a829905fa0abc1d4821f05b61abc2028e4c816719c414e827d016610bc14540b3853a09f4338834d06820cfc1c688010fde20243ff8635028a171c05980d10a1214a410f9411254a21fc1d482a50305034631a81450b8e0a7413e8671069a0d0419f838d10021fbc94a86bf01a2087a1a0c6350ce20d04046829d04fa0d341be81450b8e14c410b821f097213b41c788010fde0346a2080d086fb0d0421e837d043d10f614e827d0ce2181c145442f86fa181c10f437d8a4a1afc14e87530c6a2844383836d002a0a6429f434186820a741bb8307008e5eb4237434186820c1c2764341975a19c412f835b0c6a187c33091e90bca44040f8823102460a0c28d9147087a02c219ac5ed21ed05fe1cb814f04be19c413e944b100a1f9c33780bd05fa0ea40bf82a50c9242fc34184a481a30a642aa40b3817a19c40688757053a0e5c21784b7066a02cca1592ad09da171c10f874506821ae414a82f50aaa0ea4301837c866b0ce419a867084bb234412e44b7867219c415c8335851606f60928a0081a302f406880bd002a06f40bfc65707520c2434c86a30d4a05fc33386690a0e0f3429d82a282ff0cfc13e8671069a0ce41c6880310da200495c88050fc21a7434a825f06ee0dbc0ba817f080a0b6a0bfce4d0dc61aa43578509066a087c30a808f02fd10162f1826b085e0a64223855527be074a16dc2db05be0aac083815511fa3d947a985e30bba17942d841bd85fa0ce427684cf0307072c25240d1830600a43e484ed01a2136c19c40d181a250ac2e3820f008e06f4338827d069a24cc15382fb0751060e338827d069a195c14587a9022e1c14141815b02ba0464303838d18a2087c40285eb0d7e1f8486f84b70fda0a9495497a30709034e3228e2280d70c1c22882210886114c3b080bd01a61d440c18f311eaa01ac05041838ea2114422184530ec218344068017003201dc0c185252a7210143b740d381a601ae035850910a91f5e00c880c891b0e0405c848c820b041401346b79c4e03922d4c20905150f5666f85a8807b1adc01e83d48fa72df407247cb858e420219ecae7166a0cf457f47c980524aa211cd6d521b6227200dc01b0471010600d804086d3006c1b444f1803613c23e1c01b1501112600d8448852f006c14b40cb8036032a000c00114191ede00d930e87ef006c1fb4533803614ca2e2c01b0b89058e00d81628f53006c45a426d800209b23d2c00111bd1e8e00d8e9682e300040b8479f803620f23cac01b104d1e2600d88928e23006c3884785803658623b9c01b223517be00d85ee8c5f006c31745078002141a15cc01b05711dc600d8a148b5300042d4425180360942033c00100cd1dbe0008ef88edb006c7254761803649fa00fc01b003d1d7e000929285c70004171407b803601ea188c01b06211d7600d8e4e8eb3006c869433f80360cfa347c01b0d1d1d2600d87f08e8f006c8cc473b800249ba39ac00111451cae00088c28e3b006c929471b8002498a38bc01b12d51c3e00088788e1b006cab24705803624f237ec00111d11bee00d95608de3000447346e580022392370c00111c11b5e00088dc8da3006cab546cb803651e20e3c001038d1b1600088ac8547006c15144638036118a110c01b04411a8600d8a448d3b006c466469580362322345c01b14e11a2600d8a828d0f006c5394685803629d233dc01b14dd19c600d8a7c8cdb006c51940278002009a329c01b14c9193e00d8a568c23006c51745e9803629622e6c01b14c5171e00d8a888b67006c543457f803628da2bbc0010aed15c600d8a668ac7006c5344555803629b22a0c01b1545148600d8a3c8a27006c54644ff80362922276c01b155d13ae00d8a9e8987006c51d44c18036296a258c01b152d12ae00d8a98894b006c552446f80362a9a217c01b15590f7e00d8a768793006c53f43a980362a121c8c01b15390dce00d8a3086a3006c52643398036290a194c01b147d0c7e00d8a3485ff006c52342e780362ad2156c01b149d0a7e00d8a2c8537006c52a428b8036294a143c01b147109f600d8a8e84d3006c548425f80362ac211bc01b152508a600d8a7a843f006c55441ff80362902000c01b0001077e34587ca839b35fc2ba8706836b055479341a790f6) (ReplayFast.packedGroup 6 0x1d41d18035044a03ac0989227296218fc3d887bb0f5e07b41158597241a487c25683ce81d70e8c80a825f217223bc2e8921e81d301dc31a861f00560074071891f2446114c03a8035010603a42a88131202a42e40c78e5112521e0416682d3103246e42c49503002a252490f40e980ee18d430f802b003a038c48f922308a6020c36e818f217240540eb9227090e487a071c02b003a038c01a8077010618d430f80e92422485422991a32a0a352490b87b90b6e16ec80a878723160a648558261031e4c12074c40d0105038e31a844b04ee47dc90a401d803a40e414c83d1011e112a00ec077207e020c229801d202a075c82384872075007630f802b0c6a41142dc807708a640fc7ea8387003a411a015cfeb1ec600ac03b80830c6a187c891911d081a445c1d180750b7203ac0718bed224a1b542f388631032410ca8184e7223218dc31890cd0e62089c074876481d7013486640e388a6007203bc4190105009e03b80268107187c22980130c6a038c04180eb08ba0234091821d2daa0f6421081a91d69087622e8123043a03aa041c0eb08ba020c091849920b9087682e849f08424472041c45d04ea09ac2c48123043a41ec14c8082843b1264075408388ba0ad40418123011a37ecb3f821d1d6a0a7488a40eb88ba023431a92052216117c13a826b0b12460414c90e308920ad47228fa71bf6427c1858319234a03ac15b821d240d117e22e910b0c6a529422f886b0f7657b4091909e88bf18d490294a50c3e543c944918123ee47ca22ec6350c3e117422f9205205e47cc2dc8d492215117e30f863508ba114c009845708be11bc07d95230f76038c2c283e91f6911be22f861f0c6a114c009821f843e03ea22fc61f08a6491c009445d88a60a64047844b08ba11bc31a94a50c3e004c07d861f002618d426495230f6a219c943845e88df18d430f9205230245c4885445f87d23de222ec29907a10ade65a82cf056d0f4631a861f208a3cd47f589f90b7616e44909008869f050419b834f07a21b4c22cc0211afd0f4618383d0889718d44f744398e7228a44f743e3835a0a5a1eac69f1d210cb6b408292811302243db43238c261752177c09d01b1042e0858572825f13dc2599529025e1f02160c04d056716ec039802b00d215cc3bb877b0f8a214423a82b31a5d097605e84688327097463484510325097634382ef16d607f41608c6b04ba180405d874b09a6146441784d5097a05641dc8aeb08be31920c9c32d18de318434382ef16d607f41608c6b04ba18040c9925d10ee1e4c418929d07c652da0c9c2c118d60cb4637873f18c21a1c1778b6b03fa097405d83ed03250bbe1778aeb06461354634432389520bbc57584db02b10976631832308860b04635807b07aa0bbc222825c87ab318426c8aea8647318c19181590896134c634432382b2318422284dd18d10bbe49f832285830f5422b8c6905820bba197c4e302b10b0622b82c118de1a1c634832316d6008c5ea42c1865e0b041eac45318c10b061608c68865f1174196cc6100f61f52191c323021b011c107810c864731a43a380ad00fe14242988c6f0e821e6c422886d0646142419b86df0d5e149c633432380fe14c463783072c3d0bbe26f8aea858301ec22c425d96d631a43438c6f273e2f520d9c0110ea257a200ec1a9036600440f992a90ea618c439688f7003906ce00892d50ea607cc954808d0c3e004c31a86310e5a23dc07d92470366087e13b84c8836759342518c24803b023430f8013248e03ec14e969504e606cc2ba87d9003a18aa0d9c52f043e1b4a00ec2992b460bbc48b8417003a5c2a0d4c6370c621cb414c829d0c3e004c31a866f1d1a38dc3398081060e0bf43f688f70af200dc07d83db248e09740d4969504e635fc32a9235030a1ee43c381b3260a2dea0d9c32d065e0b0461a87d6835319bc71b872d1d1a23dc12e83db0fda0ddc12f8323144e0f5499581b3081e01142fa88110e7610e40d443d5a8ca382a12ecc5706de5a5203dc171060e049405e80110ea2088c03d80110ea22614aaa8473112901ee05e801127e2106498b406b80221d44508402988c610343df402192f20046181846f00f6199c33480290ea201acbdf80110dd61b9c01086e5252221541f783d480431bac01085752d2a0392008c0bd0021026e00a8bc0802301ec3a880110e0d01ae03580118022141c151406b8136004423180bd08de01ec333866900521d4438386c10dca4a4403583d481371b5c3f680110ea21c9c360809b092a09743ac4495801e110c9db409b860e19a4362846f1b42026c274446f80520c1c092401180f618d43a8846f0e0e111c04680110b9e003c00e881d1bfe2152008c07b0c6a11bc9f687510cd2199c03385970e0e1b0429d8453053a00a434c93b72f3e004439b87d90142162405885ed092a425c1f685a088df199c334853b0a6d026e03d86e52522215203dc6670cd21ba403d853b0fd901ee333866908de026c03d44a58a56118a237c6e90fd90f7643081a9085507860f0879480ab0f7402a443d91f64dc221dc9ff04f910be02387fc880b258419a44018c3e17c21d4c0151f110e7605e8c5080af07bc02b437d800a48b21b4c0bd1cfd037606e8c5486931f2474641138412044a0d0c523034104660238118868302f41a441a5817a0692190c0471319))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc03385932d3e4f9c66f84450b9e1634063843c80071d54160852f2df20a540e687090e0e1aec9f6802103e6019c2c9857919be4f9c0bd871d245a114422282c301420cb438e922d012602c40018d4d0fa6111c0a788d5120d0b0605e82c10022281a18ec3970fbd0b0622882c085bb1cbc147965885834c2c1cb83090eaa14bc5088015174909eeaa3815882e7386484f40a3882609ec0c580a303d205cc0bb922f0879028e13d82a3017a028c39787210e52103c21a85cb0c321c043b782b9037e0b0445c840b023e0da2160d5832ab506fe02389b68147028c023820f0a6206fa051c2c104f6062c4be82dd29a622e499582a3227e0a4c0f7840d01820c241f8801d014650549a642dd84f60a8c0c58293081e3722160c18b017a0b741608321004214bc05e8d3e85bb103c66f42c184f607a40c5843c84f7084c1b5826f081e0c7435e84130886565a0c5c53105b64bc20c3c72d0d2d05ee9f693e702f505a627f85e30559050e0a180be80d34de4338404990ea205c3bf810f0316061c910804900d102fe1608c49017e34542398cd309d6004c75e88030f9a20143f3874d02d2343c22a8b1f127e2e7c4f489e508ea32a433e8c7d1c4e00ac608845b013a5cf467b913f049209ec1189391012e0b7205fc47319a613ac0098ebd10121e840b48d0f08aa2c7c49f8b9f2f7e31f428f80be88eb115417d8b1e858311cc16040bf817e3422239c45506022c7a22acc1108ea053c239896308a911ce2468ca905fa11ca246c47502d2343c0a782e1090f12a41844475860611ce26d8d1485830a041514097812e02d45e84169aace0b040b4810d1dc505a616085090a8e01fc0b442c185820c145ca42c189a63452159c2c11de904be3a58f13109221cc3c888430fde4ae442781670a1e082c1c086030172123477a92cd2fa201e4a408ae50096167403980990af604bc159446f89be3502234c4a90cdd005e00b84a48053005c0144463802e14120b1c01702c5117e00b87a4836f005c0db41c3802e070a1c9c0170725117600b883e88b3005ca704457802e1872229c0170ee5113600b8bdc8897005c31741bb802e06ea11fc017047d111e00b8770803f005c00f443d802e1d7221dc0170eb110e600b894c87a3005c64443cf802e10f21e4c0170abd0e1e00b8bbc86ff005c39e434f802e2dda1a1c01713a10c5e00b945085df005cae942a3802e0a8a15bc01708c50ab600b86a0853b005c5ba4299802e2c0213ec017164d097600b8b40846f005c59d422b802e0f2210fc0171719087600b8af4842f005c64941ed802e2b0a0eac017193506ae00b8b368353005c5874197802e2eea0c8c0171685063e00b8cea828b2eb409240eb809a3f2a074c0b904060dfa06dc8fb028230041a1835d17e2315461640d587da16740268eb10b69000e881891913560754476898701aa064400140d7858e066a059c01108d1023614680819332209203ec33708b101ee79180b0805b02dc06d401d969249e200bc453002e03a400e8635005a2c541ed841d0165018639697a6802f018403d820901d2007431a8453005a005c03e8337071a20243c983ed01ae0b1203ec3ed139d005e2238453011a0a6431b80170102274c6fd8449083a065c39287fb0f32157447c84ad0e1a108403e8a25260622aa00bc4470532114c01680e90c6e007431a80e314521fec006801704c2157493280c881c70fb41fa408d811a03a431a80e307de00b416283ef088e0a6431b8c8b0d821fec00680171aca0982071c08d08de03a2064c21f248d02ce22683ed07c209dc7d8407b88ae01ec05980e88183004412e407b88a613440164061853a114c22b802d00f609f4071863501d2114c016814505320a7403d85630356210c060845704fa00741f080eb049201841569419058a023411b407b828a03a4229802d08ae0a6414e8635017601ec61e81a9029e03240d5818f02fe1e2c17741a9867e10ec920878b257220b49ef93a504920ee4921841d11e501ee0a28453005a0a6414e801d00f606a426f8ae080f703a4229802d05320a740f6806116c6008c62084dd00f630fa0f6c14508a600b40d4801c83574ae441693df274a09241dc9243083a33e20a2c457088e0a7466a81ab19b2145c0a241ab888e0a740748453005a115c66a81ab170a018403d85be828b03a414e8447053230ec229802d08ae335428980b903562e140a28caf04961b2c66c862d0f361ac418b806303d905163658513028a33643cd88490f2212740f6c061161106ae289802319b2137403d8cd6831f2c340648b8a81d718249d2972b051103a630f80e908a6004a074c0e901d60c1c26b85cc81d703a426c861081d3063c2238299003a03a45e580bb01d6115c5e640e9803a0fb42238749031e082414c909b0f22201c99988c1071a115c0c783d9053a0d3c0748c26831f111c14c829d003a2fdc5e385e908ae2ff410583ed031e426a0d4c20b031e0fb494e418f8f1620b41f093a4827f19347f140eb8e9e06aa074c17100c21b4a071c4df050d020e0bf8217067d01de209813e80eb3fcc1668fc8806b3ce47e282771ecd00ae1bb8d7f01610076041841d00ee020c31a861f00560074071844708a6004c48f922301d2112c39c829d053218dc318915f1f8210e4315804d125e139401a85b704c2005c3fd89ca806b) (ReplayFast.packedGroup 6 0xfe43b3867f0789026601f800318fa013c0ac8065022208241c5814f127e5efc5b68e270a124f142cf88090bbe1e4c41892af088a0264638860101764a7421888991641013e032811104120e2c01f800302ee063426b896d18e2180405d81a5029e24fc5b68e27278a2c844aa84471012026404a87930ffe20c494e937b0862535c3bb8819009e145482141a580ca05dc26b8c71022218044b68971031a1d34104837b15da3af44fb891d17c64d3c40085ad0b561764267949310361ab44678558831b05dc0328111007e000c05f88eb1909044608887d5002505de222803e822300fc00181d50e860194088893f2f7e0a74284818d0899044600984d904390196088803f00ca0c0c0c98003034a1a22088c22b007e019422283df0c0204441818193040a000c34497190bc6193a088c065060e19b2032c03f00061a2403281770cda24fc08841a586aa193a0bbc03f02b2138c2288684822314741a8406582b201940bb8111045600fc0018689052a15c4301864f0582178ca61836510e203441a8417780ca056419b8111852a04441c08570822300fc11580030d121cfc14a82f50c9e15c433d860311160b0433e8873055e11b4357822881a321b44634065845600fc00186890326193c2f183550b3e08140e6403f80ca00fc26a84d302b20c1c56540b580420dac0a04069878e245201fc06509aa01a40c9803f00ca02d425f829c816b00fc10e8065060e122c1e840698606085a01fc065034a02d40888065007e13440dd403f807e0194344820b0e9601a499a93ef186e213c40588490f220444122868913624ee41b44069807e1a240688065034a142474a8177034601a2088c1a502221424132820304e2068c0bb8e9484e3099401f8af909aa0192132c1a50042085e0ac84d300c9080e01f80d10d11044601f8065034a085c0888021017e0c1c1014111842e0194088820b0e964cd49f7815909ba30c414a89b4842f019408897c70c0200fc0d2821702b20084122c4431909085e0328111266a213c40597c70c021384999819308860c045774111807e06940328689016b008413240af8146586a01fc03f00ca1b3c05784d10d0900fe0328443007e0f7c05a8601040e145c596403f8d9e0694068803f041e011c91f81e7077902d603282010d9e06941ef83510cda18041078047298648fc438817502ee21b434584f10bc100fe032803f03260d54a04403f815e03442218065007e4d7c05a84db0606056205ac50900ca082c0d28aef291a15ac0498244807f0194105830302b20a542708aef15be00fc2b540af8bc6019410580af0a124d7c06f8355032602d4182961e816b019499a820b0e964fbc032854d09be0a5456f40af815e178c0688065034a02f405a81c5008e085c088935f04e6447a088c11100c9085e03280bd208204461d68c74816b02bc15b842d01a2019405e8093083a104c05a8c7509be027ca4640b58bc61d2c1058b2d1c1a484c9258ea3240217f405a88231e3902be15b80d100ca069405e8177039e149c20181a327020444057948f247e084c62b94088223149c0bb82550389034603280d116f2145c5bc874b04164cd49af93ef042e35fa068c065013a4e7c0688c910d66143c0c994d1058503461388065273e02743a581a508060cbc62f86c726ce5e8c28492a3256e03446bf811105ee2be2197c065068e0cb628c92b684e301949cf809d0e96321405d851924950996269815882f704940bd41a5872e0692111c0110445095628081d70855085e14a8b60834b0cdc03281930e9e4ee4404884b0f2606941b693b5042e09541328f1304520e0c63f425580ca064c9da850927722024418936707e614641a8829d27322dba10bc33700ca064c0d293b50a120db49b480650a3209920d2c33700ca064c05e93b50a12085c0ac83070166069210bc5090d32466c086807e8407137c57c41a58a2e01a626a8af880cb2f6c10b8671034a064c1048069269e1804640844300c9069603482170ce20e5c1808303052a2bcc0ac8c3304061d14a4093cd10de024c95c93c9073901a603282170bc6325c0d283b504e20e5c1cc83010606056412a809300d214c49704271842e178c64b80650ce2064c75e88010fde0cb4034827904e214c416d80a310a6316a196c21703261d34032832d0ce1069610b85e3192e01943388435034a00440ac874504aa0cb40c94255842e19c41cb830105ea0a545798c531866080c09993a904aa4d1c62d81610f1e581c97f41a580ca10d410b85e3192e19c41978397052a03740d28c3318b636cc5b94435842e178c64b80bd012601a429880a308550cbe338821703260cbc3118065065b2f4405d832c865f085c2f18c9700ca19c421a832f072e0a5406e88ba886b019410b8671017a1ce41cb832f8886064c6938c8080cb31dc032830106060cbc579406597b6019463b82170ce2064c5a38069013e1364579406598ee085c338806315e60bec183830118a605640c9809f0cfa1d142d782091d7a2dcc25088090f422f6c032894500d2074424d819486d30a540c9432d88863202190c33700410b0e14a8c3685831a2c9a5864e839b1e7c104893f0cd905ee22c853d03a9031e7f3955513350286a97804d1405000e295800280cf1044158849f0ed5000e05e80032df20a5416087090eaa1c1c35d93ed0042)) (q (ReplayFast.packedGroup 6 0x46e4913956301565a744f787ed03620a440bc40c7817a3d3c85c815920e501ae03580df06060c1c17e82a3007e01f4140813f06ee1bfc06381252106557489f8016818f037c03e82a3050204fc1bb86ff017a2fac0638125090605a40ac904b04ee10847e44169807e0a8ca9e955d02cf44fc15b40c7817a0ddc37f8beb0ea200fc06381591eca26447e2955d05b223cc0918f4e818f00fc05e90cf22c60b641679073018e44e20acc2a30502167476b406b81be02f418182a300fa0a0409f806b06ed04fe05e80210b1202c40a190ff228a270c385952e81bf037c09f8d0d0722082c009874b266a4fbc62382951106334206fcd0d0722082c4f089df0026050c05f85171c1a2cb406f85ff0bfa15f432c94c0827f343428585191a0e2e7435f9373056d04d609f901c82231114b3b40e7939e0ac41f58d630b12464413390ea81bb000c1bb408587360e64042803e811310fc04440d9a056186c07340bb804202ea068d6b72ced02be1cb80af000a05d4109923e815f0a54b5b82f5055e0c0438e964b007e0c0c05d80af01a200940118abf01b22b0470f8ac681b300941ac92b7167e253c59a40d19402034414584e10535034650084db06662edc09a8196815f02ec0a080af0a7246ba05dc0dd052a0d9c2de82f5082e4aa46fd40af8716024c0e18025159202bc56b80d100061d1456e80bb0282036419b803f0cc2252c03b8ad481b32b240578ad700062b740e1838b01a21d1401282f5007e0abc1ae866112962b5205dc17506ca00143bc40af804a02e40e1860304165f44a6880bd0f161e44284889f2572212456e828928ce50641248ad513e60502011c023015e06440e1811103da0d7c012809d03fa0564222827d017603643c6879d08b20672011c0af0322070c08881ed004a008c11b411182b202bc0c881c302ce08dc08882e5035104461818167022208da0b3c52d12fe14b40ac80af0322070c012845d035237541aa8809100620c4436816703561abc312946d04b9059e1aa852d004a111413e80bb095209740b7862505321c549d6936682b302bc0c8851d0a2e07b411b84a9015e064428b823708a2004c26b825c815f000c05e823702b2146428581ed03561afc05781b328a5056600182370222000c11b8021066e4ed41cb81a88223134c12e40d1959a0c0c56d40c5a9021f44a014065800619ba02ec35b007d0096012829f00ba07fc0b382ad00ca0a1c128874d018a000c27f86af0aae00fa062c33901a2019414380c5004a0a7c9ce93b5064213fa068c2ff00ca034427f800302f50346012829f050e0d5c02e81ff05fe094406288ae80cb019430840c580ba07fc012829f0a1e145419c800309fd01960328339055a009414f874b00ba07fc78988450f3a143c0b3868f25a200fa032c00309fe05a4156873f004a0a7c1af805d03fe1454a0b888d10e6063202ec025053e0ab4308805d000613fc0b4835f088a1484300806506060bfca6180d110e10196156805d088a14843008025053e184400184ff06be05a414382512e31017602e86bf067202f40d9817680bb009414f83390c220ab410084fe804b064c1818065004a02bc30884ff007e0d6c02e8111050d00960c982ad00ba0ce43a5803f03fe009427f801100421d441a0833706d615fc14382fd062231cc18f4025804a1b3c0ac402583fe00fc332805d06721434357819300ca0ab43a586db004a223c44681c90ffe21cc99d846503420ca40e080c48343017425e8338832701740bb8338831b222c14a837280cb0174368833880bb11440328303000600fc27f82ff0cc2017415684c30b5e282c30840658006019427f405d800613fc358857f0d5e07fc02e8365034105ee269833882ef134c17f40658d9e01940acc1690c2101960328287055a1114b9f8520818b4b94290405d855a017428881ff039e1484300828700ca18442f1938d0559017614380650c22044415685e302b201742a181a680bb0a1c03282a3022205643ad8215065201740ff852326ce37a406285d326620a3c364405d8c220ab42f1846700b9056615686110bc6019414382ff0cbe069a088c96f0671019614383550c210176156873f117a0a1a027c185007e000c18183010cde049402786630619013e0c28301024a0c0c001866f007e09ec0b28d9d00c61144b11403f807e1144088803f009e064c181815900ba1d14032800302ee2db40fe829518621e8c0dd93cc82ef013c0c983030fa9044601f8451007e24fc02781930606056408884db15d9044601f8003017a044449f805d009e064c181866f02b216bc0bb8af90686197c913417780ba00fc02781930606000c337815900ca018c2658295186e587c2f18fc4822300fc02781930606056449f84db1595017601f804f03260c0c0ac805d127e136c10e405d807e000c027819306060c040bd404f807e11440278159007e12a402e81110e9a01940bb81a500c60634ba68b6f1d762f620c6c177031a0174032811106ae23ac5b741a5809e0564183817700ba0444032803f00062bbc0f1974c81330e2c151405d80ba05dc638405d807e000c63e811100ca01745aa8bd680bb0264576896d12e200fc0018c7d009e0444032805d14322f5a02ec0bb0c021d34104837b101220044038793106221cc94e843125ca01742cd85df0bb253042da86ab10b2) (q (ReplayFast.packedGroup 6 0x407c0cf91ce835706a400180470602135c67641a987b20c040d3c2a3000e30920d2c61b245506867e28f4f05b23d920cec03f08f654f2089c589022602c20cbc0df007d06564f788f3014205aa06fc0df069a4dd41ac8a5c83270d9c0104191804a36cc011418d8c060e0439f86b1089e500a0c5c0bd072e43fa0bccae702f2008c59e8745004a0274347856b1b664d1c9e68b3f15fe1e2c057836725724b34124964483070e5c0de803e82f3110c5924113817a1942085c0a1228d040e86e8b2a81c30054ab14007800e135c013402d817a00b426440bf881a415a05bc0bd210e413c13b8fcc812f02f47f29124805b09d407d4007852a001c0708007012e5d02003c007005a025e00180b7199900b60038179002602fc0169409199900b605f800702f2044c009802d0e2e0bca016c93f160e136c01340078026009c0bc8ebd000e042c05f800310061f3415b913f049215bc016818b012d00b608580bf0006004c013869902f23af440187cd000e0adc89f824904fe060c049818d0e8a201c43986290bf602f4215802d23ae486437a8884805b02f408580bf0006004c013869902f23af440488030f9a001c15b913f049209fc0c180930856063440388730c4e16b43a286290b3217f4081879312aa044c14083a329e220ac41487750f5a18e401693f322c500b6a97802d21510636009802702f23af44038873000e1a7c313410b800e004c085802682f3001c0138013071202dc2558003017e042e1aa838f100e21cc401886d07aa189a003c0130286000c15b913f0492001c29887cf05b605e42558389096216cc106810a82f3050c16d80030026044c05b8ccd1a0632dc085c33b2dad02de2698026800f050c0018027000e025e2698b98800f009c34c8143031a000c0bc8007012e0d4c71e4097865a004a003c17f004e004c3a28699199a27644ea890f07262d1c1e980971012074405b80070f42136c0858194831b000c26984aa82f3050c001802702f2024c298807f0006009c34c96768307000c013853102f3134c0c140e3817a0fd491480a116ba1592031c0292a5e49543d8884122d60cd2014c0bd16ba430a013c06301c6009c0018377004e12a401441758c2a096c3704027804e0c1c0144167817a3f44850827720a5032605e91a7202209dc8744027804e038c15180630052059c019c28f04bd009e0718063005200cc05e803f02ce05d44ce89671e120324151828d017a010c995872301660ddc1b781ad0dda0964013417581c6018c014956302e255720b3c0e3005504467a483eb2155038e1cb806281a310cc15b40c7817a038a031c033017a018c06380d107ea0fa4071c64d026a09e488640d1818e018c01980bd024603ec01f827505a62732063c41d018e00ca031c033017a018c20e80e30b11018eb4a80328057059c151402981a20a8c019802b0006059c1478063007e044404f82fb02de0db418c828d133220944ce83cd04ae096c360802907b6131446983ed08f100a637a872d000600a443486f50b261c3a0b7c58f016104fe8ce8277201d00ae088806301a200cc04f802b06ee163a088c06301a200cc04f813e81c30d3401f406381a200cc088816901c205bc031826906aa0b9a0b7cb1106aa2d12070c0e10b1200cc1f68110827f037c01f411182d2044422280e10162034467680bd07ea0014019841d0842107c09f89cd093e3ef209fc275036e3d8436c846e8223038405880d1017a04fc67682b7139e0fd422486550ef1038606880e108960cdc019816f00c62c444758111165105be134802509be13b4001816f271a1804222854081c30384598803281c303440ba817b02f259dc001866f01c105ee2fb811e82f359dc01980bd000619bc20e8035000602f420c84d9092606dc7de4175806605d40bc80bd134e03ec26483e71ba505e601980bd01a20a8c89f82b702ea000c225816f099105d605e841d058905be2f181b700c60b9a0b4c0032ced04fe00182b6826702f419a901d04ee472206fc8fb06b22e3a068c30101a200cc1cb80c7817a038c39c406b92ea0e7202ec0af114900ce0358003017e050c05e80331f823db47b2859d1386216492a805d05460a0412182e1005624fc243405d872e01740584033818e037c1cb806b13c2277c0098003017e1cfc0a180bd00ba0a5417a83010b12451474f90ff007e311c6538b1d035e16744e186030266216c01985590b6e09348bc866f04c222e4b4640df872201ac00180bf0286004c668835512aa0c4a063c06b0006050c18182a3050200fcba1813f06de037c1198169018e048c0ba82cf02f105a6181803f0466000c1bb82fd017a0b3416c816902b211a48b140df80d60c0c00182a305025d0c09f8377028602f4867912302b211a45f6406b817a037c035817102860c0c151828102de3d948679123009a0564a978bed294a1f0480a877d12c905be06f806b02e20c0c15182812e8604fc1b7803f028602f4119816f018e048c0ba8657059e05e44799563132105e605e81772ac613940ac913882eb0a8c05e817502ee0a3c12f922702b2458a0bbc0bd13de05640b54175817a3f1447986a50d4618520b7c0df007e08cc035830302e20a8c1409743027e0bf41838143017a0b3416c816902ea05647e2816f1f1905d605e9163227205be32490bf09d105a61b782a3017a) (ReplayFast.packedGroup 6 0xc6400f913f0422003400780fd037249ec205842a81fb0e5cab7812527e24b741eb83f107b606ccb2740e185222092060c013017a52940919517072e0bec17e80c107b2038414085f7024a4cac0658595022a48d43d887c50a8a4a3c23b830b05b63a245f085b704a6464c89780ff1ef9038600980c107e20bec1768211024a1bec36640c185fa0bec1cb80ab83665932009c0c1002a004c33740398992491c9758d28802703041cb80e10c92204c19b869905fa1a94b4e8dcb254602ac85f801906161fb497481b301fa0f6cb6a8039012610ec0094039807a529491a87b10f8a0f6c084803925d645f48bf8f730a6a4602084d02f1e5e03fc7fb410588120dda060c1050181039e1bb946f0879004e00981b309823014b9e8bf4818308f41cb80e707b200fc060803d02e6042407f81670546055414080a081cf0e5c0d980e68213455416c906881cf00fc0b9803d0182042416c80e722a9042601f8173018241a401e80e7809a0d8c140801e81833d1416c8faa813b0b3c8ce408791de00444a4408585b2288203cc19b0d3e469201cd0a1240a454c01c87dc80ef46948088b592265019e0de81b30da5016602c828280c30184169890680c31f2c1414059859a44c2020c5bb1e3a260c4078345075500ee0578dd8804f0614013871d007602f4020841d0842016409180670bae52cc03b84ba80b3009c0918027084210745d74041830a00ecab74027813a00ec013818500820a5403c814f030a060a020c3d9017a0a8c140894100820ddc5048c5107ea1ce4a97828f02b21f0434c88150b4a3c740308134808302f41ec8377010900ee07380410076009c1ec809d030a021c02c80c1017a250408a803f2aba5ec4084811923e205647ed4119807e0a8c140823102323ffc050814f0237047c5fd41198d3e0b3c0ac8ff28213025c7f582cf09c9016604380e700820a8c140803b004e0f6404e80bd030a1bbc37c894108861e9c08a828d051e24bc419803f1332016408481f6822b23cc05489ef0d3e05da084d7b1044205740a795bd24521fd40508074810f00ec05e8087084251ba043c03b004e061402082a3010e17bc1da810588422eba073c0410076009c1ec809d017a1c242108084810f2244a7d408583e20fd450489410e72012634f815880830e5c01d80bd0eae061448584810082314438e842902461da444a40418eae1c0c2408c55116e021c1d38085104a397201dc011004e0f6405e818500761bd400a86eb00820e5c00f828106da01240a782fb018a0fc43068037032a01161cb89990c2a096414686430f7a131434b88250292011408240c5802a1bd42c980632ee6185412d81c680c707740f4893125b101261cb836d003e1bac00a86f500221714184811f0d260b741e6872d05e201249f983f08093007c1cb89db08a626640fb404180761bac00a86f50022009c0c280490e1a0e5c00f8309023e0db4349804125cd01260c2803b0dd6005437f86f50022009c1cb811905f60db496c80412ee60fc40b684c510a900ee013809d017a00ec031803f06b216240d7814f030a0f64084823f02320a041418115014238cc08d8789227a1084024914280c700ec0318123140200fa05dc9cf02aa1042031c0230076009c2218011013a07f40b183b921ce1b0a01dc027013a02f401d806306b200fa031c14f14121ce41ec8fe1018a0a041fa802f014100ee05e8027013a282439c83d9030a00ec151828101763f84031823107ea1a4408780a080c70a8c140873900c60fd205dc01106a6579201dc027030a0a540c180b4804f027405e81fd000e06cc01380990d3204bc9a3878b257205e4180803b18a2092496682ef004500ee0d9800701320e0405d8e4502461044210841d0076273c073876b294a0ac4024803e82f3001c00f412f804e0dfc04e81fd09ae001c04c801302864f32062c2a3016b0c0403c8451017a026401180b5018a04bc560819102f2064c57f412f804a02f41378531007e227c19e40c58046009404c81c10e964fbc99a8509113e03042698023004a0264581824b1b664ea40628ac5012609e413b821306d6262c86a40b5804600943ab80bd07b22b5c46b88db2c722b6c05a8223025e2b5203cc45107b20264180802500460c0c0c68ad715ba235c46d8adb0a2e180cbe3807929a1063604c818d039a134c5a241cd804a008c04c874b03824fbc28b9334831b008c301802501720e0459f8b3d0e7e178c17a8afb0cfa063457f80af039a37642938b350cbe1abc1fd9770839b4afc56041c9808e017203cc0b90c064cd45728079108615ec2d592b90fde0acc96640998392114404c41c98392136c0e484d7047e2b8a0e4c2a30606009c5e7409985460c0c04c84d30391026604c8c3d0606072418092c48393313426982a30602135457440d9807e0b4495180d88383082c1038024837b1a640138e0a831f0c1c0c741bb826248d20dbc0bd063906c6465936e83530bec33a418f860206a40b781b1000624fc337803f19da06942d78387043e0d740c741b182de06a418081b10832103405e8709013e00fc6768b811cc2186c0d285af26ce198c1a791208367001c15141b187b2164c47792a90e5605f20d5d30309e506a61ec8047008606a410c841b2f3e156c0d580b10b1217b41f284450832103420e81b10fd217d20d8d1d3239a)))) (q (q (ReplayFast.packedGroup 6 0xcc369402b801a0f6403c802a80c700fc00683d9202a018c0408593060e0bec04f80dd00ee01ea040c007076d01ee01f83d9202a0f8403d804880ef06cc03b407b8b2602f415b840d086e01ec22b866a80f71bac37a83cd06461c3c3cc818680c700341ec81b300c6382c03cc00308d20dda031c00d07b240540d980870b260c1c20c809f01ba018c03bc37705460db437586f504b61c3c47f4063a4520f6405e803f000e0fb475596a9056e10342168e9d297620ac3dd92350b0e42e4244921e80af001c05882d3058e3d02024c0071e8e0b347c14035a0e20b3489b4017a45202f401f8007009a03fc34d8a4b1d561ddc2a981511281003605e803f000e018c006839700f60b442c881230882005c031800703e209dc04e401782de162409883ff16b100360068017024602f4098803f000e021401e953d210605945e989a1059e18cc8324017801a00fc03180bd000e012400b856100f61644b4a80c101fd005e006801703660f64a8b80bd026200fc02b8097006a01dc1d8881706961eec8b195051ffd01de90482772065015ea8b8007059e032427283b10d3e205c0ed87bb227254147f94039808e020200bc00d002e00fc05e80492656015cb6a803880af2d3400384930cb5005e151803f017a00340248047011a005a01cc03f000e043c167807900ed005e183803f017a0124023814f2a2e06ec3d887c500ae029c5a6801706e20c2c24b8038802f011c01f86f90dde4a1400b40a7817a04c401f8007082a5b545258a2b021d005e0018595000e0f644b3801702fa572c20784f506461caa02bc03f000e015c32d84931699015ea8b80bd03761ed4433803f0262001c20a96d5149644ac7fb810f200222248a94049800e02141dd816517a62684167863d1f99003620e803f00c602f40988007001a015c2b0807b0b220fb407f804903e1018e00382d501ad015e003800d003a018c021932b00ae06b415180a71d9a565414689fa814f0dbc00681ad2656010c003811f06121ad438f872116a61d7a031c043265602f405993170c09015e05e812106ee03cc05993172ab500761518043000e0574023837706da13bc0319772801b00fc00380852a7a420c0b282cf20ca02dc4ce80fe800f001c20e800c800f0074003803f001a02f40fd861b01621624b46828312ae541416c87b9228e1df40754007872e001c00ec649003a0032016c59300590076764801127e5001e003800d03f602f401f861b0506255c05885892d1a0b640b7827701fe451a003c0bd001a0a8c003804301ee17cc2fb82a1118a1c84aaa946f0fbe0dbc02381ad06360c22003c2a3050202f4098803f000e0f6402b82e1003a26cc05382d9012e395c8b040a79faa41c426683af1cd100761518281000e015c17d82fd05c202f400680a701fa007405440fd87b248a405e813103761ec43dc87b30ece49543be885b07de045c17c82431edd029e1518281000e015c17d82fd05c20f6405e8131007e029c08a801d8632558c00e80d980062fea053c2d907b248a405e800d03761ec43d987c524aa216c06c81112b221a7c05387dd11b2418a02bc3d92452003405e8131007e4a8c095811503761ec43dc87c50efa015c07e82d91faa42e4ac8907a80af48a405e83d9026204540dd87b310b61ee43be87b124aa1d9c3e2803f021604141f7811726aa564402b4105834254bc8b140078546001c08282fd05f65932082c00d2d0604ac21d82b700061064082410b8f66216c3d892550f8a02f401f82d90222042cac8953126a904ae18c8d7a822f03fc142915681fb05944d9856922c1029e1ec922903761ec43b382d907de03f48589071094e429200cd555014e006425a411185b206840a590728217418c0fc805681b303649aa40fd8fba3dfc2cd906a81b354a47e4408b87de1e9a02bcf7d1e7e123c7bb400f8b1602c2006c00f0502003414a80bd00ae022c00383d901b219247f3969d2b4e03f418486a50d460c9c09c40fd829e0ef438e80e30e71036601f8231017a0364091861b01620a0c2c482d902aa042a06cc01f0e720fd48b58b5c8117015c951803f001e0a54006808b1fce0364183866f00060ae40a08117050623ec9ba84d31801036602b800d001e0a54951808b2d3a00647f38649007e0c2401086a50d4638dc85f832708760f5c56983f12e8603f2045c03f017a03640918461011647ec5e282d5169618f40874057817a003c00682e105fa0bec08880570cde000c15c85c5024a04e408cc28d0649044617d82fd0c15031e228963a80af00fc05e80570246030202bc61b143a02c414185890f560b648a3402da8520084aac400f807e02f4006802d00ae03dc108837d1166003c06392a31fce2f14230846b23f60b5431e810f07360c040d8812480af00fc00680570c92031cad382a307320c0c954866f03d60ea207ed4a10505015e30d93e4805b00fc006969505aa2d3432480fd007e0034b4a82d5169a00b416983db017a13241ec94a5007a48d43d887b51032219c08c92a310aa015c2078efd0842152c923812b0222426208cc00d2d2a00fc16a8b4d07b20bf417d81690cdd043e9038fab03f2455207ecfe703520bf40658124802705040878012818f0bd415140c183e2125c00fc0c70265004e05a8ace801b004c07b88b3024602f40608fe70cea503c95185670ada) (q (ReplayFast.packedGroup 6 0x38b401b81da803f001c1ec82a30502055482f904b0af61674a97925510b2136c2da401d800e23f40aa800b209645940b2400d800e003200bc3f504f222a2006c1b51f8d002e00388fd02aa0de2004c0070b1202c405090c2800f00fc00380bd001a002414a839707320e6c1818301001602c402b82c7024600d47c08f8b0066170a005c0bd007e001c00b800b1a6616240918078801702f4a52802f0132001c11283ed003a048c015801f16ba31441cf804d049200cc34688d52b663b74301815702a602e440b832b02c203bc9bf806f001500ce003803304e609d480c4033800e04fa015d4a5007e00acb6a800722660b1c89e402b805e48d43dc87870f6249543e28099000e381c52587dd112e54a401582c705520a9c155901d239217e497591c1011e45b2015d197202203a403881890149007605e803f000e018400e804d1c0e00ac0578e45006500ae01f800700c202f4015860f11a900ae00382d30055005e1808303017a00fc0038035002e3aba01ac8850cde04942988cde802f0c0418180bd007e001c00e8017084e02bc4bf8e452c7600ce20882d3059a24ca00bc3ed06020c0c05e803f000e005c0358027006602d2013d19506c2009c5008024802f16740268581005e31ec26d8f7e801300fc00b8039001200d40918056806b00fc0038035024634ca01ac0bd294a0fb4091802f007e01dc00e4009807202f400b94a5007e001c1128123007a0a8c14080350102019403980750b3a01541cf841307ce5b5476e81db1b1a203c40a85db0c42495440c87ad2152090c15586790012014c0288f8505d20ff4af987ea806b00e40918017001a00fc0038059265e0124b6a8edd101e205c92a877f006a048c1518281017a013434d82411202053c17090b90612074c871825e8093012401f405980720a8c1408017024600f405e94a5001a00fc02c807f2daa3c740d9834b07e2104c2108083059a41cc837826b090a418c83682b521c60a340fa8cc9095a12bc1e6886106ed020e003849920c901fe01f80170072048c151828100b200f405e94a5000e399407f8159014206cc34c814f08a2046a02cc03d000e0f641f581b3045a399201cc017017a00fc003803900b202c41fa82c71f02170c7c54059817a00fc00380590b1201e61639017234a3ff48dc4059aa2e02f4a5283ed00b201dc5ae405987da03fc3e3803f000e047416391328073005c00680bd00b201ec03f803901065b5403c8fa6810702f415181b3012e23ca03cc0bd00b201fca8b94a5007e001c11292352daa1ec40848f811f523dac7d28b59033e1a647d0809d1f3e11f47d1948318ba13ec27c866f039612b437a8309079a03842314039817a003400b805900f6001c0418079054606cc4f7828f051a097c01c811f011901e605e805900fe545ca52803f000e089491a87c70f6204248d2915123fe48140268a4b033e053c8f9809d23da01e4042948318ba523c27c8125039612bc18486cd0fda0a4437d4085a3f20e940788151010a460204ed2550ece0e84aa183c3048e168cb9682ab297d020e00b800d00b201ec05e807f2a2e529404182a3036601dc0b58097851e0a3412f803902f6023662e842b010b2adc48d407785460a0403b4083802e003402c807b017a01fc07f808309223fec31e915c810702f400b94a5001a016403d807f01fe1f9401f81090796452405e915300f6453c0cf914b000e44cca529517246a1ed443387b90f0e1ec43e2847d229a520c62e8083080e12b4042912b131e1a9437a85a4810b4bac1ba85c11b1e1ac418786230aad01fe1ec807907b501ee0dc86ff028901e61e580d080b302f401f800700b201cc03a807b0c7a01e203dc03f00ea0f9c0404075800e0c5202cc0bd294a00fc003804900b201d403d84e5059a133203ac00700ea09dc81b407b85460a04a8b80778142136c0ac4059807e001c02c81f90f8e4cba02cc0070f8e3992024c00707d20fb49974017883a003405e8017009201dc1fa805880ef003400b8049202a0f640218087017a00fc017805905461ce41198c5116ba0564140828f0d32028444293f3029e3e4c458931e80b3405402c943b0ff222e4079845104da256a02cc043202a0c1c023866f27e60f0400184711839012605e803f000e3abc02b83ed003a03fc151828101c600ce307815500570b1c05b401d800e0074169821a803b001c02c4017801a164c0038017202a010c069801d287604943fc80f3035a1bb40e3802b0fda556a015c44305220a5a00ec01d002f00ac0068087017a00fc003801700ca00cc03980770092541403ccf25059a3caa024c7b10ece129c1f7804880ef001c7a582cd1f0d01ce00395ee80cb001c7b48f3c802f00ac0068593007e001c0198077002e0a8c11980650d320044352817702ea0dba032c11f00ca2fea00bc08700f20fbc00b82a3051e097c032807a802f02f401f80071d5601cc1668155236644dc076801680e748a400390851faa42c485c9071214a01cc32080f10b0e262203dc007023501e6914803f0b0207e4a9b87b10f721ecc3b3877d10b60a141f7800720d60b3489a4077801a4b6420c81bf00c70ddc15180c506d900ce015800d0b2606cc01982a300f20a3cb90825f0a121b4c03f80768067003403c8067000e4b6420c81bf178100ae00683d90366018c01582a300f2) (ReplayFast.packedGroup 6 0x2d6a005c001072e0024056803f07321f6c1cd800b001a03dc45982f5036100360048001072e0e6405687db052a0c0c5d5802e80172294a2782d105ea0af2000c0090002024c002800b08a20cfc20e83f10886104c21083b9001a1a640b880570cae003c012802321ce2b4459281031611003e00383d9007a013400f8f5303b63d6a006c309029a4d648f1400b80120434000c03f00120004009800b002e226c0038001007e002409e800b29a6004c0b880171c6e4b9c352865707e2110c9b188b9020e0f6401b869908a20ee4006900b002a103c0078044802b001c0f7833f08562e1c91c8337131e0b7c14987e30fc202644188805274a0e348028cd4801b001c352803f1d1a0024257864701f2520c37e81012afe09543c184f9062e00541478291001a43ec2488334802f001c09e8595002e3e3c38d801b2d5a04b200dc0070b2a114409e801302e2005c7c7871b07e2110ca6993630d4e22e400d81b908564cdc2b693070259006e01592310199005e00394d325ce159c980812c80170f64000800b0012004c34c94a50932001c7ad910b01aa431200ac7ed062e0a3c38c4013827a0c2400994d3002a07cc06581cb25cd0056a6988b9061211442ca91e305c63e3c0e5871b2d59004e02b866f0a062f9405183bf07b9003e23f911903b64322000c3ef000e002401f8451027a01440b883b3076a394c22180011672049c0078e371d1a1a94339845f0c8a1cb414782910dda08bc2f6400f800e534c37881d72f6a077c9a495551d9a10942bb85d5001e17b419880cc801f534c217828d07c5000622187a71ca60024228813d00a205c41d983b5038a560c6e4805b0de2003c71b8e8d010e1a94351955901a6117c3158001051e0242007c0070f4e0024ac1803f027a1144028806d2452394c0b88699204e001c5f68147033a420c82a83bb113218ec0aa8032801b028c21e87291211002e00394a524523cec825905f20ba3f1c829834b1a75002600383d9007e00241cb829506060c0405a800b024602bc0078e452d6e02ec0a080130036104c20e835d1e76417c829805f0471002e0048295016a0c0417a830307360e641cb803f001a002c1f880c3002e00540148c54802f266c0298674802b003c22880170039002e0038301060617b411a802d05ae002c00b80da801b002414a80b506020c0c1cd839707b200fc00a80310006049400382a50132003c02682c9001a005c0e181410026006c3018fed03123cec05c80950082054c1954031807e00241cb829506060c0405a83d9024a001c00780170282004c00e835d1e76013c3294017800e005c006401d89fa050200ac12505a2110c0244009803a048c00e80390012049400382fb1fce4a8c0964009803a0494003801d0086000c1fb817f002a008402c850900720fc41dc8037294a0f6401f814f02b60bec018840f0bd6015437986e925520a8c1c290df0502248c2c189470012011433b806911f64dd41e7874b0a92211c42187e7105a018491088d5137e52dc02582eb1941018623f8f5e80ab001c2a78f57059618cc02a4059802a007402c804303b21c22021c01d0086049202cc01d024a00e400a801d07b2053c18380430e124aa401883852f463eea018d3210061010e0a7801507b2018201cc01d0086084400a801d007e049400385ed02ba00e449881e925fe1f6201cc00716d217b200ac01d06ee00e407b88b303f60fc400a88330a4a4a1409296ad25ba4ba200ac0152aba000c1fb946f024a03dc45982fb02764a8c2b392dd08a500e600e803902490156003805480730164a52801d06ee000c0bf8337020e0f6418380390a1201ec0318161133204540e1814108020664127879d17fa200c1e44063904a476c03181e080730c1c02c83f1003a0f0401c806525520afc0c0836c80cb00e44cc81e901cd00e602c801d104a00e4031c28d178101661bb801d0086000c1fb81290e26016414682a280b3007407a8bc0808b001c7ad910b221a43147f1910721d244141d2864101e2057a00ec045003a018c001802100ca1714184814d05461c7421081190e12337cab893c7087900c615187d900b100a677e80312d390076022801d007e018c001802100ca171418482a3050200a408c8d3e8053001c69982c90396571c1fa819700520e540894065800e018c022801d07b2053c17d92d905460a0400487d925fe4a8c2634063808a0f646bf800f00c30a8c6bf805985020022022c007003a0114210841306da1c749b380572996131a02bc0070b91011600e83f100ae0ddc0088015008a0c240e5801101b1011637586f50c1a005400882fb00b20a8c022836c80b34b6404d4057800e00742e44055892e4342029c56d026d00e61f8808908550076003803f003a021c01c80530bda01f447d8d7f0612000c93c937501be108a00ec00700720f6401f80530bda069416b82a311f635fc1408429003a038c5664053883200e41bb80030166014630b8308809b001c47e4039800e0c1c96c80390b26018c2f681ab0fb250a497f40498b2610e201cc23f07b2022c003803f007240342f64039800e0a049c1814f036e0db4390843d16a655743b690832a7a0284825849b21a100c68ed87848013001c19a80b10062002201ac0030da500ce00381650daa416a017cc51018d00ae0038405000e17b42c483352186))) (q (ReplayFast.packedGroup 4 0xec17a864a801b0bdc18281c90c95002e003814306b643fa004c009000a0e5c000800b001a0084b3b400d800a0c0c0038005000211cc0058009007e38440a1835b0315002e180800480130014000830306020494001848300150016000800900ce00142548009000202aa004c307000a000449f820f008e06cca3988fe800b001c002800d001201f42024009800a0034010800900021ada006c009000206cc01a803f00020024002800d0022004e003840501f6405411a82cb07da3c8a008c00d000e101407d800f0b2606ac0f38734801f001c20282d707da0692006c23b01c900160048125000200fc006800506ee1d4400880070dee00644ce400d800e002400081b3007e003434c84831e76417c82e857b06ee1b3c00881650cba412c113859d10ba079405f9052801b000400481b3090600d4005c66f0575002600380090016063c07d400b860e000400481a700060c1c0038e270cde588c8804009860e001606e81a70003002400083970732002c002800f001a004c00a82950606017472280b5017658ea00ac48b05ee0c1496c80cf034627f49748a050b05004e1f78b4e801f0024005800500020e6c1cc8397007e0b4414a82f500ba030a005c001072e002405683990fb6002c18180cb001a0d24056866f2856098c69f400d8606) (q (ReplayFast.packedGroup 2 0x41809677000e519420c80fa800700240028397000200fc005800300420c04003801301f6009c369400b800a0c0c337803f000200240028301072e004c0074009800200141cb8009060200840b44009800a0c0c01f8001000a00241cb847300160034008852d1c21004601f8001000a00241cb84730016) (ReplayFast.packedGroup 0 0x5e80050606000c00480050736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36390 : (runProg 6 (evenMask 217) (s36390,get4 s36390 0) p36390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h92 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z6935,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4680,Z7764,(R u15 Z762 15)⟩,⟨Z1897,(R Z5371 u86 86),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R (R Z6170 u82 82) u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,Z7097,(R u65 Z225 65)⟩,⟨Z1129,(R Z4824 u90 90),Z1129,Z1129⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5562 u90 90),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u63 Z3031 63),Z6434,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4114,(R Z7247 u82 82),(R u65 Z450 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z4999,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2343,Z5778,Z2343,Z2343⟩,⟨Z3224,Z6668,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),(R Z4418 u90 90),(R Z7450 u116 116),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5137,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6026 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z6808 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z6986,(R u65 Z30 65)⟩,⟨Z810,Z4720,Z7842,Z810⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5409 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2860,(R (R Z6222 u82 82) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R Z269 u38 38),Z3903,Z7135,(R Z269 u38 38)⟩,⟨(R u88 Z1228 88),Z4879,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2155 42),Z5600,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3093 u28 28),Z6526,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z506 u90 90),Z4174,(R Z7289 u82 82),(R Z506 u90 90)⟩,⟨Z1482,Z5030,Z1482,Z1482⟩,⟨Z2377,Z5833,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z6711,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,Z4494,Z7588,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5166,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6064,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,(R Z6840 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7032,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4746,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,Z5463,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6270 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4012,(R (R Z7175 u82 82) u83 83),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),Z4917,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5694,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3154 127),(R Z6560 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4276 u86 86),(R Z7347 u83 83),(R u79 Z545 79)⟩,⟨Z1505,Z5054,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5871,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6735 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z720,Z4542,Z7689,Z720⟩,⟨Z1787,(R (R Z5313 u86 86) u90 90),Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R (R Z6881 u68 68) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z154,Z3800,(R Z7052 u82 82),Z154⟩,⟨(R Z1072 u86 86),(R Z4796 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2076 104),(R Z5532 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2978,Z6328,Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4066 u90 90),(R (R Z7199 u82 82) u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨(R u44 Z2261 44),Z5743,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3201,Z6615,Z3201,Z3201⟩⟩,⟨⟨Z618,Z4358,(R (R Z7396 u83 83) u116 116),Z618⟩,⟨Z1522,(R Z5088 u90 90),Z1522,Z1522⟩,⟨(R u113 Z2528 113),(R Z5986 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4583,Z7728,(R u79 Z744 79)⟩,⟨(R u44 Z1826 44),(R (R Z5339 u86 86) u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2766,Z6135,Z2766,Z2766⟩,⟨Z3566,(R Z6906 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z6943 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4688,Z7768,(R u15 Z766 15)⟩,⟨Z1911,(R Z5377 u86 86),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6190 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,Z7106,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4845,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2143 42),(R Z5574 u90 90),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3050 127),Z6444,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z465,(R Z4126 u86 86),(R Z7253 u82 82),Z465⟩,⟨(R u92 (R Z1443 u90 90) 92),Z5004,(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨Z2348,Z5782,Z2348,Z2348⟩,⟨Z3228,(R Z6692 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z679,Z4432,Z7459,Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5143,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6032,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z6814 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z6991,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4730,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1969 102),(R Z5415 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6230 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3959,Z7144,(R u102 Z282 102)⟩,⟨Z1238,Z4894,Z1238,Z1238⟩,⟨(R u44 Z2197 44),Z5616,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3124,Z6535,Z3124,Z3124⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4184,(R Z7296 u83 83),(R (R Z510 u90 90) u106 106)⟩,⟨Z1492,Z5034,Z1492,Z1492⟩,⟨Z2384,Z5855,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z6716 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,Z4510,Z7596,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6078,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3463,(R Z6846 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,Z7036,(R u1 Z89 1)⟩,⟨Z1023,Z4750,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5472,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4033,(R (R Z7182 u82 82) u83 83),(R u79 Z341 79)⟩,⟨Z1294,(R Z4937 u86 86),Z1294,Z1294⟩,⟨(R u44 Z2249 44),Z5711,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),Z6566,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4294 u86 86),(R Z7353 u83 83),(R u79 Z556 79)⟩,⟨Z1509,(R (R Z5074 u86 86) u90 90),Z1509,Z1509⟩,⟨(R Z2478 u40 40),Z5938,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3271 63),(R Z6740 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4550,Z7695,(R u15 Z726 15)⟩,⟨Z1799,(R Z5317 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2733 113),(R Z6104 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,(R Z6885 u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3816,(R Z7058 u83 83),(R Z165 u20 20)⟩,⟨Z1082,Z4802,Z1082,Z1082⟩,⟨(R u42 Z2089 42),(R Z5538 u90 90),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3002,(R Z6340 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z406,Z4080,(R Z7217 u82 82),Z406⟩,⟨(R Z1364 u28 28),Z4964,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2300,Z5749,Z2300,Z2300⟩,⟨Z3209,(R Z6620 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),(R Z4374 u90 90),Z7419,(R u15 Z630 15)⟩,⟨Z1536,(R Z5103 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z5992 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R (R Z6766 u68 68) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),Z4587,Z7732,(R u79 Z748 79)⟩,⟨(R u44 Z1833 44),(R Z5353 u86 86),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2776 u38 38),Z6148,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3577,(R Z6913 u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z6961,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4698,(R Z7812 u116 116),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5381 u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6196 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3879,(R Z7125 u116 116),Z244⟩,⟨(R u88 Z1165 88),Z4857,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5580 u90 90),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u127 Z3061 127),Z6496,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4142,(R (R Z7262 u82 82) u116 116),(R u42 Z472 42)⟩,⟨Z1465,Z5010,Z1465,Z1465⟩,⟨(R u42 Z2354 42),Z5786,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3235 63),Z6699,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4454,(R Z7486 u116 116),Z690⟩,⟨(R Z1629 u28 28),Z5147,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2573 113),(R Z6040 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z6829 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z6999,(R u1 Z39 1)⟩,⟨Z881,Z4736,Z881,Z881⟩,⟨(R Z2002 u40 40),(R Z5421 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6242 u83 83),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3986 u86 86),(R Z7160 u116 116),(R Z294 u86 86)⟩,⟨Z1247,Z4900,Z1247,Z1247⟩,⟨Z2235,Z5658,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z6546,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4259 u86 86) u90 90),(R Z7321 u83 83),(R u15 Z517 15)⟩,⟨Z1496,Z5045,Z1496,Z1496⟩,⟨(R u102 Z2394 102),Z5859,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),(R Z6722 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,Z4524,Z7611,Z711⟩,⟨(R Z1735 u38 38),Z5185,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2669 u20 20),Z6087,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3488,(R Z6854 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7042 u82 82),(R u1 Z100 1)⟩,⟨Z1044,Z4758,Z1044,Z1044⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5509 u90 90),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6290 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4042,(R (R Z7187 u82 82) u83 83),Z349⟩,⟨Z1298,(R Z4944 u86 86),Z1298,Z1298⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5715,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3185,Z6587,Z3185,Z3185⟩⟩,⟨⟨Z567,(R Z4308 u86 86),(R (R Z7359 u83 83) u116 116),Z567⟩,⟨Z1513,(R Z5078 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2510 49),(R Z5959 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z6747 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4568,(R Z7702 u116 116),(R u15 Z732 15)⟩,⟨Z1813,(R (R Z5327 u86 86) u90 90),Z1813,Z1813⟩,⟨(R u113 Z2744 113),Z6112,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z6891,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3827,(R (R Z7065 u83 83) u116 116),(R u1 Z199 1)⟩,⟨Z1086,(R Z4814 u90 90),Z1086,Z1086⟩,⟨Z2125,(R Z5543 u90 90),Z2125,Z2125⟩,⟨(R (R Z3015 u90 90) u106 106),Z6406,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4092,(R (R Z7224 u82 82) u116 116),(R u1 Z426 1)⟩,⟨(R u92 Z1377 92),(R Z4974 u90 90),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2319,Z5763,Z2319,Z2319⟩,⟨Z3214,Z6626,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R Z4383 u90 90),Z7436,(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),(R Z5110 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2536 113),(R Z6014 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z6782 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),Z4634,Z7740,(R u79 Z752 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5361 u86 86),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨Z2781,(R Z6158 u116 116),Z2781,Z2781⟩,⟨Z3591,(R Z6917 u83 83),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z6969,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4712,Z7817,(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5404 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6212 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z258,Z3884,Z7129,Z258⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4864,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5584 u90 90),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3071,Z6520,Z3071,Z3071⟩⟩,⟨⟨(R u42 Z479 42),Z4152,(R (R Z7280 u82 82) u116 116),(R u42 Z479 42)⟩,⟨Z1478,Z5017,Z1478,Z1478⟩,⟨(R u42 Z2361 42),Z5824,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3244 63),(R Z6706 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,Z4470,Z7584,Z694⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5153,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2595 49),Z6058,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R (R Z6836 u68 68) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7013 u116 116),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z4740,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z2010 104),Z5454,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,(R Z6255 u83 83),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R Z7170 u116 116),(R u15 Z308 15)⟩,⟨Z1273,(R Z4907 u90 90),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z5669,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z6555,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4267 u86 86),(R Z7330 u83 83),(R u15 Z531 15)⟩,⟨Z1501,Z5050,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5867,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6730 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z716,Z4537,(R Z7630 u116 116),Z716⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6092 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z6873 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7047 u82 82),(R u65 Z129 65)⟩,⟨Z1063,(R Z4788 u86 86),Z1063,Z1063⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5522 u90 90),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u42 Z2971 42),Z6310,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4058 u86 86),(R Z7193 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,(R Z4949 u86 86),Z1308,Z1308⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5731,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3197,Z6606,Z3197,Z3197⟩⟩,⟨⟨(R Z586 u28 28),Z4330,(R Z7375 u83 83),(R Z586 u28 28)⟩,⟨Z1517,(R Z5084 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R (R Z5966 u68 68) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4575,Z7711,(R u15 Z739 15)⟩,⟨Z1818,(R (R Z5332 u86 86) u90 90),Z1818,Z1818⟩,⟨Z2755,Z6128,Z2755,Z2755⟩,⟨Z3542,Z6900,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3832,Z7072,(R u1 Z211 1)⟩,⟨Z1096,(R Z4820 u90 90),Z1096,Z1096⟩,⟨(R Z2134 u106 106),(R Z5548 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3019 63),Z6411,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4106,(R Z7242 u82 82),(R u65 Z441 65)⟩,⟨(R u92 Z1427 92),(R Z4978 u90 90),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2338,Z5774,Z2338,Z2338⟩,⟨Z3219,Z6660,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),(R Z4406 u90 90),Z7442,(R u79 Z656 79)⟩,⟨Z1553,(R Z5114 u90 90),Z1553,Z1553⟩,⟨Z2541,(R (R Z6019 u68 68) u116 116),Z2541,Z2541⟩,⟨Z3352,(R (R Z6790 u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z758,Z4644,(R Z7756 u116 116),Z758⟩,⟨(R Z1892 u38 38),(R Z5367 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u86 86),Z6163,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3596,(R Z6924 u83 83),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z6936,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4682,Z7765,(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5372 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R Z6174 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7098,(R u65 Z226 65)⟩,⟨Z1141,(R Z4825 u90 90),Z1141,Z1141⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5564 u90 90),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u63 Z3037 63),Z6436,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4116,(R Z7248 u82 82),(R u65 Z452 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5000,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2344,Z5779,Z2344,Z2344⟩,⟨Z3225,Z6671,Z3225,Z3225⟩⟩,⟨⟨Z669,(R Z4420 u90 90),Z7451,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5138,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6027 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,(R Z6809 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z6988,(R u65 Z31 65)⟩,⟨Z811,Z4722,(R Z7849 u116 116),Z811⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5412 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2870,(R (R Z6224 u82 82) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R Z270 u38 38),(R Z3911 u86 86),Z7136,(R Z270 u38 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4881,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2156 42),Z5604,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u92 Z3101 92),Z6528,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z507 u106 106),Z4176,(R (R Z7290 u82 82) u116 116),(R Z507 u106 106)⟩,⟨Z1483,Z5031,Z1483,Z1483⟩,⟨Z2378,Z5834,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z6712,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z703,Z4498,Z7593,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z6842 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7033,(R u65 Z70 65)⟩,⟨(R Z939 u20 20),Z4747,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5465,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6272 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R (R Z7177 u82 82) u83 83),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),Z4918,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5698,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3162 127),Z6562,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4282 u86 86),(R Z7349 u83 83),(R u79 Z550 79)⟩,⟨Z1506,Z5055,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5875 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6737 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z721,Z4544,Z7691,Z721⟩,⟨Z1788,(R Z5314 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R (R Z6882 u68 68) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3810,(R Z7053 u83 83),Z159⟩,⟨(R Z1074 u86 86),(R Z4797 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2081 104),(R Z5534 u90 90),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u42 Z2981 42),Z6334,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4072,(R Z7200 u82 82),(R u88 Z393 88)⟩,⟨Z1355,Z4956,Z1355,Z1355⟩,⟨(R u44 Z2262 44),Z5746,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3202,Z6616,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z619 15),Z4362,(R Z7397 u83 83),(R u15 Z619 15)⟩,⟨Z1525,Z5091,Z1525,Z1525⟩,⟨(R u113 Z2529 113),(R Z5988 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),Z4584,Z7729,(R u79 Z745 79)⟩,⟨(R u44 Z1827 44),(R Z5340 u86 86),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2768,Z6139,Z2768,Z2768⟩,⟨Z3569,(R Z6907 u82 82),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z6944,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4692,(R Z7791 u116 116),(R u15 Z767 15)⟩,⟨Z1923,(R Z5378 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6192 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7118,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4849,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2144 42),(R Z5575 u90 90),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3051 127),Z6448,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4130,(R (R Z7254 u82 82) u116 116),(R u42 Z466 42)⟩,⟨Z1447,Z5006,Z1447,Z1447⟩,⟨(R u42 Z2349 42),Z5783,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3229,Z6695,Z3229,Z3229⟩⟩,⟨⟨Z684,Z4438,(R Z7465 u116 116),Z684⟩,⟨Z1606,Z5144,Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R Z6034 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R (R Z6815 u68 68) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z6992,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1975 102),(R Z5416 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6231 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3963,(R Z7149 u116 116),Z284⟩,⟨Z1239,Z4897,Z1239,Z1239⟩,⟨(R u44 Z2198 44),Z5628,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3125 63),Z6538,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4186,(R Z7297 u83 83),(R (R Z511 u90 90) u106 106)⟩,⟨Z1493,Z5035,Z1493,Z1493⟩,⟨(R u102 Z2388 102),Z5856,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),(R Z6718 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4514,(R Z7602 u116 116),Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5181,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6079,Z2652,Z2652⟩,⟨Z3464,(R Z6847 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R (R Z7037 u82 82) u83 83),(R u1 Z90 1)⟩,⟨Z1025,(R Z4752 u86 86),Z1025,Z1025⟩,⟨(R u104 Z2061 104),Z5484,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),(R (R Z6284 u83 83) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4034,(R (R Z7184 u82 82) u83 83),(R u79 Z343 79)⟩,⟨Z1295,(R (R Z4938 u86 86) u90 90),Z1295,Z1295⟩,⟨(R u44 Z2250 44),Z5712,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3166 127),Z6567,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4298 u86 86),(R Z7354 u83 83),(R u79 Z557 79)⟩,⟨Z1510,(R Z5075 u86 86),Z1510,Z1510⟩,⟨(R u104 Z2495 104),(R Z5954 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3272 63),(R Z6742 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4552,Z7696,(R u15 Z728 15)⟩,⟨Z1800,(R Z5319 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2738 113),(R Z6106 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3527,Z6886,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3817,(R Z7059 u83 83),(R Z166 u20 20)⟩,⟨Z1083,Z4803,Z1083,Z1083⟩,⟨Z2099,(R Z5539 u90 90),Z2099,Z2099⟩,⟨(R Z3012 u106 106),Z6342,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4082,(R Z7218 u82 82),(R u1 Z414 1)⟩,⟨(R Z1366 u28 28),(R Z4968 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2303,Z5751,Z2303,Z2303⟩,⟨Z3210,Z6622,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z631 15),(R Z4378 u90 90),(R Z7420 u116 116),(R u15 Z631 15)⟩,⟨Z1542,(R Z5104 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2533 113),(R Z5998 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R (R Z6769 u68 68) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4588,Z7737,(R u79 Z749 79)⟩,⟨Z1834,(R Z5358 u86 86),Z1834,Z1834⟩,⟨(R Z2777 u38 38),Z6154,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3578,(R (R Z6914 u82 82) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z6965,(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4704,Z7813,(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5391 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6202 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3880,Z7126,Z247⟩,⟨(R Z1181 u83 83),Z4858,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5581 u90 90),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u127 Z3062 127),Z6503,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4146,(R Z7263 u82 82),(R u42 Z475 42)⟩,⟨Z1469,Z5011,Z1469,Z1469⟩,⟨(R u42 Z2355 42),Z5787,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3237 63),Z6700,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4458,(R Z7487 u116 116),Z691⟩,⟨(R Z1630 u24 24),Z5149,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),Z6042,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,(R Z6830 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z7000,(R u1 Z40 1)⟩,⟨Z882,(R Z4737 u90 90),Z882,Z882⟩,⟨(R u104 Z2004 104),(R Z5427 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2900 88),(R Z6249 u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z300,Z3990,Z7162,Z300⟩,⟨Z1254,Z4901,Z1254,Z1254⟩,⟨(R Z2236 u108 108),Z5659,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3136 63),Z6547,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4262 u86 86),(R Z7322 u83 83),(R u15 Z518 15)⟩,⟨Z1497,Z5046,Z1497,Z1497⟩,⟨(R Z2397 u106 106),Z5862,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3259 127),(R Z6723 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z713,Z4530,(R Z7620 u116 116),Z713⟩,⟨(R u102 Z1750 102),Z5186,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2670 u20 20),Z6088,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3489,(R Z6855 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R Z7043 u82 82),(R u1 Z102 1)⟩,⟨Z1045,Z4764,Z1045,Z1045⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5517 u90 90),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6292 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4046,(R Z7189 u82 82),Z353⟩,⟨Z1305,(R Z4946 u86 86),Z1305,Z1305⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5716,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3191,Z6588,Z3191,Z3191⟩⟩,⟨⟨(R u44 Z574 44),(R Z4310 u86 86),(R Z7360 u83 83),(R u44 Z574 44)⟩,⟨Z1514,(R Z5080 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2512 49),(R Z5960 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4572,Z7703,(R u15 Z734 15)⟩,⟨Z1814,(R (R Z5328 u86 86) u90 90),Z1814,Z1814⟩,⟨(R u113 Z2745 113),Z6118,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3538,Z6895,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R Z7066 u83 83),(R u1 Z200 1)⟩,⟨Z1093,(R Z4815 u90 90),Z1093,Z1093⟩,⟨(R Z2130 u106 106),(R Z5545 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6407,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4098,(R Z7225 u82 82),(R u65 Z434 65)⟩,⟨(R Z1393 u83 83),(R Z4975 u90 90),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2326,Z5764,Z2326,Z2326⟩,⟨Z3215,Z6627,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),(R Z4384 u90 90),Z7438,(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),(R Z5111 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2537 113),(R Z6015 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z6783 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),Z4636,(R Z7745 u116 116),(R u79 Z753 79)⟩,⟨Z1871,(R Z5362 u86 86),Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R Z6159 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3593,(R Z6919 u83 83),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z6970,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4714,(R Z7837 u116 116),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5405 u86 86),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6218 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z259,Z3885,Z7131,Z259⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4865,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5585 u90 90),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u44 Z3079 44),(R Z6522 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z480,Z4158,(R Z7282 u82 82),Z480⟩,⟨Z1479,Z5018,Z1479,Z1479⟩,⟨Z2364,Z5827,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z6707 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4474,(R Z7585 u116 116),Z695⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5154,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2597 49),Z6060,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z6837 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7024 u116 116),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z4741,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2013 104),Z5456,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2914 49),(R Z6256 u83 83),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,(R Z7171 u116 116),(R u15 Z309 15)⟩,⟨Z1274,Z4910,Z1274,Z1274⟩,⟨Z2241,Z5681,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z6556,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4270 u86 86),(R Z7331 u83 83),(R u79 Z539 79)⟩,⟨Z1502,Z5051,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5868,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R (R Z6731 u68 68) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z717,Z4538,(R Z7631 u116 116),Z717⟩,⟨Z1770,Z5190,Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6094,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R (R Z6878 u68 68) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3794,(R Z7049 u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨Z1064,(R Z4789 u86 86),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5528 u90 90),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2972,Z6311,Z2972,Z2972⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4059 u86 86),(R Z7194 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1310 u28 28),(R Z4950 u86 86),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5738,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3198,Z6607,Z3198,Z3198⟩⟩,⟨⟨(R u92 Z594 92),Z4338,(R Z7387 u83 83),(R u92 Z594 92)⟩,⟨Z1518,(R Z5085 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2525 113),(R Z5970 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4576,(R Z7720 u116 116),(R u15 Z741 15)⟩,⟨(R u44 Z1820 44),(R (R Z5336 u86 86) u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2757,Z6130,Z2757,Z2757⟩,⟨Z3543,(R (R Z6901 u82 82) u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3854,(R Z7079 u116 116),(R u1 Z212 1)⟩,⟨(R Z1097 u24 24),(R Z4821 u90 90),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2135,(R Z5549 u90 90),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6415,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4108,(R Z7244 u82 82),(R u65 Z446 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z4987,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2339,Z5775,Z2339,Z2339⟩,⟨Z3220,(R Z6662 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),(R Z4410 u90 90),Z7443,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5127,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6020 u68 68) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R Z6791 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z759 15),Z4646,Z7757,(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R Z5368 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6164,Z2806,Z2806⟩,⟨Z3598,(R Z6928 u83 83),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z6937,(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4684,(R Z7766 u116 116),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),(R Z5374 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),(R Z6182 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7104 u116 116),(R u65 Z227 65)⟩,⟨Z1142,Z4834,Z1142,Z1142⟩,⟨(R u42 Z2141 42),(R Z5565 u90 90),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3045 127),(R Z6438 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4118,(R Z7249 u82 82),Z455⟩,⟨(R u92 Z1439 92),Z5001,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2345,Z5780,Z2345,Z2345⟩,⟨Z3226,Z6672,Z3226,Z3226⟩⟩,⟨⟨Z671,Z4422,Z7452,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6030,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z6810 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z6989 u116 116),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4724,(R Z7850 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1967 102),(R Z5413 u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2880 u40 40),(R Z6226 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3935,(R Z7142 u116 116),(R Z272 u38 38)⟩,⟨Z1235,Z4890,Z1235,Z1235⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u92 Z3110 92),Z6530,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4178,(R (R Z7291 u82 82) u116 116),(R (R Z508 u90 90) u106 106)⟩,⟨Z1490,Z5032,Z1490,Z1490⟩,⟨(R u102 Z2382 102),Z5853,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R Z6713 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,Z4502,(R Z7594 u116 116),Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5170,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6070,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z6844 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3759,(R Z7034 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z940 u20 20),Z4748,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5469,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6278 u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R (R Z7178 u82 82) u83 83),(R u79 Z331 79)⟩,⟨Z1287,Z4919,Z1287,Z1287⟩,⟨(R u44 Z2247 44),Z5704,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3163 127),Z6563,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4290 u86 86),(R Z7351 u83 83),(R u79 Z551 79)⟩,⟨Z1507,Z5056,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5882,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6738 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z722,Z4546,Z7693,Z722⟩,⟨Z1789,(R Z5315 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2731 113),(R Z6102 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R Z6883 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3811,(R Z7055 u83 83),(R Z162 u20 20)⟩,⟨Z1075,(R Z4798 u86 86),Z1075,Z1075⟩,⟨Z2083,(R Z5536 u90 90),Z2083,Z2083⟩,⟨(R u42 Z2984 42),Z6336,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4074,(R Z7201 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1356,Z4960,Z1356,Z1356⟩,⟨(R u44 Z2267 44),Z5747,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3203,(R Z6618 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),Z4364,Z7412,(R u15 Z621 15)⟩,⟨Z1529,Z5092,Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R Z5990 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z6762 u68 68) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4585,(R Z7730 u116 116),(R u79 Z746 79)⟩,⟨Z1828,(R Z5342 u86 86),Z1828,Z1828⟩,⟨Z2771,Z6140,Z2771,Z2771⟩,⟨Z3572,(R Z6908 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z6945,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4694,(R Z7794 u116 116),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5379 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6194 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,Z7120,(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),Z4851,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2145 42),(R Z5577 u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3056 127),Z6494,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4134 u90 90),(R Z7255 u82 82),(R u42 Z469 42)⟩,⟨Z1452,Z5008,Z1452,Z1452⟩,⟨Z2351,Z5784,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,Z4446,Z7484,Z688⟩,⟨(R (R Z1627 u24 24) u28 28),Z5145,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2551 49),(R Z6036 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,(R Z6816 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,Z6995,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4733,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5417 u86 86),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6232 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z288 102),Z3974,Z7151,(R u102 Z288 102)⟩,⟨Z1241,Z4898,Z1241,Z1241⟩,⟨Z2229,Z5653,Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z6539,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R Z4254 u86 86),(R Z7305 u83 83),Z512⟩,⟨Z1494,Z5043,Z1494,Z1494⟩,⟨(R u102 Z2389 102),Z5857,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),(R Z6720 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z709,Z4516,Z7604,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z6080,Z2658,Z2658⟩,⟨Z3465,(R Z6852 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7038 u82 82),(R u1 Z91 1)⟩,⟨Z1027,(R Z4754 u90 90),Z1027,Z1027⟩,⟨(R u104 Z2063 104),Z5504,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2953 113),(R Z6286 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4035,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u79 Z344 79)⟩,⟨Z1296,(R Z4941 u86 86),Z1296,Z1296⟩,⟨(R u44 Z2251 44),Z5713,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3175,Z6568,Z3175,Z3175⟩⟩,⟨⟨Z562,(R Z4302 u86 86),(R Z7356 u83 83),Z562⟩,⟨Z1511,(R Z5076 u86 86),Z1511,Z1511⟩,⟨(R Z2503 u108 108),(R Z5956 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4558,Z7697,(R u15 Z730 15)⟩,⟨Z1808,(R Z5323 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6108 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3528,Z6888,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3823,(R Z7062 u83 83),(R Z167 u20 20)⟩,⟨Z1084,Z4809,Z1084,Z1084⟩,⟨Z2109,(R Z5540 u90 90),Z2109,Z2109⟩,⟨(R Z3013 u90 90),Z6344,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4084,(R Z7221 u82 82),(R u1 Z415 1)⟩,⟨(R u92 Z1370 92),(R Z4969 u90 90),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2304,Z5752,Z2304,Z2304⟩,⟨Z3212,Z6623,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z632 15),(R Z4381 u90 90),Z7434,(R u15 Z632 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5105 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),(R Z5999 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R (R Z6777 u68 68) u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),Z4628,(R Z7738 u116 116),(R u79 Z750 79)⟩,⟨(R u44 Z1838 44),(R Z5359 u86 86),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2778 u38 38),Z6155,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,(R Z6915 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z6967,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4706,(R Z7815 u116 116),(R u79 Z788 79)⟩,⟨(R u102 Z1958 102),(R Z5393 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2847 127),(R Z6203 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z3881,Z7127,Z249⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4860,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5582 u90 90),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u127 Z3063 127),Z6512,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z476,Z4148,(R Z7264 u82 82),Z476⟩,⟨Z1470,Z5013,Z1470,Z1470⟩,⟨Z2358,Z5788,Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6702 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,Z4464,Z7488,Z692⟩,⟨(R (R Z1631 u24 24) u28 28),Z5151,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6050,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3399,(R Z6831 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R Z7006 u116 116),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z4738,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2006 104),(R Z5429 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6250 u83 83),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3994 u90 90),(R Z7167 u116 116),(R u15 Z302 15)⟩,⟨Z1259,Z4903,Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z5662,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),Z6548,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4263 u86 86),(R Z7323 u83 83),(R u15 Z519 15)⟩,⟨Z1499,Z5047,Z1499,Z1499⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,Z4532,(R Z7627 u116 116),Z714⟩,⟨(R u102 Z1751 102),Z5187,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2671 u20 20),(R Z6090 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3491,(R (R Z6860 u68 68) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7044 u82 82),(R u1 Z104 1)⟩,⟨Z1046,Z4766,Z1046,Z1046⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5519 u90 90),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2961,Z6298,Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z4052,(R Z7191 u82 82),(R Z374 u24 24)⟩,⟨Z1306,(R Z4947 u86 86),Z1306,Z1306⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5728,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3194,(R Z6592 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z580 44),(R Z4314 u90 90),(R Z7361 u83 83),(R u44 Z580 44)⟩,⟨Z1515,(R Z5082 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2514 49),(R (R Z5962 u68 68) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4573,(R Z7709 u116 116),(R u15 Z735 15)⟩,⟨Z1815,(R (R Z5329 u86 86) u90 90),Z1815,Z1815⟩,⟨Z2750,Z6120,Z2750,Z2750⟩,⟨Z3539,(R Z6898 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R Z7067 u83 83),(R u1 Z201 1)⟩,⟨Z1094,(R Z4816 u90 90),Z1094,Z1094⟩,⟨(R Z2131 u106 106),(R Z5546 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6408,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4100,(R Z7226 u82 82),(R u65 Z437 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4976 u90 90),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2327,Z5766,Z2327,Z2327⟩,⟨Z3216,Z6658,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z647 79),(R Z4390 u90 90),Z7440,(R u79 Z647 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5112 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),(R Z6016 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z6784 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),Z4638,Z7747,(R u79 Z754 79)⟩,⟨Z1885,(R Z5363 u86 86),Z1885,Z1885⟩,⟨(R u102 Z2793 102),(R Z6160 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3594,(R Z6921 u83 83),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z6982,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4716,Z7839,(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5406 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2855,(R Z6219 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z261,Z3886,Z7133,Z261⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4866,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u42 Z2153 42),(R Z5586 u90 90),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3082,(R Z6524 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z486,Z4168,(R (R Z7287 u82 82) u116 116),Z486⟩,⟨Z1480,Z5019,Z1480,Z1480⟩,⟨(R u42 Z2367 42),Z5828,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3248 127),(R Z6708 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,Z4482,Z7586,Z696⟩,⟨(R u88 Z1652 88),Z5155,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2598 49),Z6062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z6838 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7026,(R u1 Z45 1)⟩,⟨Z889,Z4743,Z889,Z889⟩,⟨Z2015,Z5460,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z6258 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4008,Z7172,(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),Z4911,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5683,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3152 127),(R Z6558 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4272 u86 86),(R Z7343 u83 83),(R u79 Z543 79)⟩,⟨Z1503,Z5052,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5869,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6732 u68 68) u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z718,Z4539,Z7632,Z718⟩,⟨Z1782,Z5191,Z1782,Z1782⟩,⟨(R u49 Z2717 49),Z6095,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,(R Z6879 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3795,(R (R Z7050 u82 82) u116 116),Z146⟩,⟨(R Z1070 u86 86),(R Z4791 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2073 104),(R Z5530 u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u42 Z2975 42),Z6312,(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4060 u86 86),(R Z7196 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1311 u28 28),(R Z4951 u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u44 Z2259 44),Z5739,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3199,Z6608,Z3199,Z3199⟩⟩,⟨⟨(R u92 Z603 92),Z4354,(R Z7393 u83 83),(R u92 Z603 92)⟩,⟨Z1519,(R Z5086 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2526 113),(R Z5978 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4578,Z7722,(R u79 Z742 79)⟩,⟨Z1821,(R (R Z5337 u86 86) u90 90),Z1821,Z1821⟩,⟨Z2762,Z6131,Z2762,Z2762⟩,⟨Z3553,(R Z6902 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,Z7080,(R u1 Z213 1)⟩,⟨(R Z1098 u24 24),(R Z4822 u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5550 u90 90),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u63 Z3025 63),Z6418,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4110,(R (R Z7245 u82 82) u116 116),(R u65 Z447 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z4991,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2340,Z5776,Z2340,Z2340⟩,⟨Z3221,(R Z6664 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),(R Z4414 u90 90),Z7444,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5128,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6022 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R Z6792 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),Z4676,Z7758,(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5369 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),Z6166,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3602,(R Z6930 u83 83),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z6942,(R u1 Z7 1)⟩,⟨(R u15 Z765 15),Z4686,(R Z7767 u116 116),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),(R Z5376 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),(R Z6184 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7105,(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),Z4839,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2142 42),(R Z5573 u90 90),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3049 127),Z6442,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4120,(R Z7251 u82 82),Z459⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5002,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2347,Z5781,Z2347,Z2347⟩,⟨Z3227,(R Z6690 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z678,Z4426,(R Z7458 u116 116),Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5142,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6031,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z6812 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z6990,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4726,(R Z7852 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1968 102),(R Z5414 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6228 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3943,Z7143,Z275⟩,⟨Z1236,Z4892,Z1236,Z1236⟩,⟨(R u44 Z2191 44),Z5615,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6531,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4182,(R Z7292 u82 82),(R (R Z509 u90 90) u106 106)⟩,⟨Z1491,Z5033,Z1491,Z1491⟩,⟨(R u102 Z2383 102),Z5854,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,Z4506,Z7595,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5179,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6071,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R Z6845 u68 68) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7035 u116 116),Z88⟩,⟨(R Z941 u20 20),Z4749,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5471,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6280 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4030,(R (R Z7180 u82 82) u83 83),(R u79 Z340 79)⟩,⟨Z1293,Z4920,Z1293,Z1293⟩,⟨(R u44 Z2248 44),Z5709,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z6564,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4292 u86 86),(R Z7352 u83 83),(R u79 Z555 79)⟩,⟨Z1508,(R Z5073 u86 86),Z1508,Z1508⟩,⟨Z2454,(R Z5887 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R Z6739 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z723,Z4548,(R Z7694 u116 116),Z723⟩,⟨Z1796,(R Z5316 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2732 113),(R Z6103 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,(R Z6884 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3813,(R Z7057 u83 83),(R Z164 u20 20)⟩,⟨Z1081,(R Z4799 u90 90),Z1081,Z1081⟩,⟨(R u42 Z2084 42),(R Z5537 u90 90),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2992,(R Z6338 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4078,(R Z7216 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1361,Z4962,Z1361,Z1361⟩,⟨Z2295,Z5748,Z2295,Z2295⟩,⟨Z3208,(R Z6619 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4370 u90 90),Z7417,(R u15 Z622 15)⟩,⟨Z1530,Z5098,Z1530,Z1530⟩,⟨(R u113 Z2531 113),(R Z5991 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R Z6763 u68 68) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4586,(R Z7731 u116 116),(R u79 Z747 79)⟩,⟨(R u44 Z1832 44),(R Z5352 u86 86),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2774 u38 38),Z6146,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3575,(R Z6909 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z6960,(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z4696,(R Z7795 u116 116),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5380 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6195 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,Z7124,(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),Z4855,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2146 42),(R Z5579 u90 90),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3057 127),Z6495,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,Z4138,(R Z7256 u82 82),Z471⟩,⟨Z1464,Z5009,Z1464,Z1464⟩,⟨Z2352,Z5785,Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6698,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4450,Z7485,Z689⟩,⟨(R (R Z1628 u24 24) u28 28),Z5146,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2572 113),(R Z6038 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,(R Z6817 u68 68),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z6998 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4735 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5420 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6234 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u102 Z291 102),Z3978,Z7159,(R u102 Z291 102)⟩,⟨Z1242,Z4899,Z1242,Z1242⟩,⟨Z2230,Z5655,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6540,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4258 u86 86) u90 90),(R Z7306 u83 83),(R u15 Z513 15)⟩,⟨Z1495,Z5044,Z1495,Z1495⟩,⟨Z2390,Z5858,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6721 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,Z4522,(R Z7609 u116 116),Z710⟩,⟨Z1712,Z5184,Z1712,Z1712⟩,⟨Z2664,Z6086,Z2664,Z2664⟩,⟨Z3467,(R (R Z6853 u68 68) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7040 u82 82),(R u1 Z92 1)⟩,⟨Z1038,Z4757,Z1038,Z1038⟩,⟨(R u104 Z2066 104),Z5505,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),(R Z6288 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,(R (R Z7186 u82 82) u83 83),(R u79 Z346 79)⟩,⟨Z1297,(R Z4942 u86 86),Z1297,Z1297⟩,⟨(R u44 Z2252 44),Z5714,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,Z6580,Z3177,Z3177⟩⟩,⟨⟨Z565,(R Z4306 u86 86),(R Z7358 u83 83),Z565⟩,⟨Z1512,(R Z5077 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2509 49),(R Z5958 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6746 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4560,Z7701,(R u15 Z731 15)⟩,⟨Z1812,(R Z5325 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2743 113),Z6110,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3531,Z6890,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3826,(R Z7064 u83 83),Z194⟩,⟨Z1085,(R Z4813 u90 90),Z1085,Z1085⟩,⟨Z2121,(R Z5541 u90 90),Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u106 106),Z6347,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4090,(R Z7223 u82 82),(R u1 Z423 1)⟩,⟨(R u92 Z1371 92),(R Z4971 u90 90),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2318,Z5762,Z2318,Z2318⟩,⟨Z3213,Z6624,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R Z4382 u90 90),Z7435,(R u15 Z634 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5107 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6008 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R Z6778 u68 68) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),Z4630,Z7739,(R u79 Z751 79)⟩,⟨(R u104 Z1845 104),(R Z5360 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2779 u38 38),Z6156,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3589,(R Z6916 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z6968 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),Z4710,(R Z7816 u116 116),(R u79 Z789 79)⟩,⟨(R u102 Z1960 102),(R Z5394 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),(R Z6210 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z250,Z3882,Z7128,Z250⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4863,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5583 u90 90),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3068,Z6518,Z3068,Z3068⟩⟩,⟨⟨(R u42 Z478 42),Z4150,(R (R Z7269 u82 82) u116 116),(R u42 Z478 42)⟩,⟨Z1471,Z5015,Z1471,Z1471⟩,⟨(R u42 Z2360 42),Z5823,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3239 63),(R Z6704 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,Z4466,Z7578,Z693⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5152,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨Z2594,Z6052,Z2594,Z2594⟩,⟨Z3417,(R Z6835 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,Z7007,(R u1 Z42 1)⟩,⟨(R Z886 u20 20),Z4739,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 Z2009 104),(R Z5430 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6254 u83 83),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3998,Z7169,(R u15 Z305 15)⟩,⟨Z1260,(R Z4905 u86 86),Z1260,Z1260⟩,⟨(R Z2238 u108 108),Z5668,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3139 63),Z6554,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4266 u86 86),(R (R Z7329 u83 83) u116 116),(R u15 Z524 15)⟩,⟨Z1500,Z5048,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5865,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6729 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,Z4534,Z7629,Z715⟩,⟨(R Z1762 u106 106),Z5188,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R Z6091 u116 116),Z2700,Z2700⟩,⟨Z3493,(R Z6861 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7045 u82 82),(R u65 Z127 65)⟩,⟨Z1048,(R (R Z4785 u86 86) u90 90),Z1048,Z1048⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5521 u90 90),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2965,Z6306,Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4057 u86 86),(R Z7192 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1307,(R Z4948 u86 86),Z1307,Z1307⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5730,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3195,Z6596,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z583 44),Z4326,(R Z7369 u83 83),(R u44 Z583 44)⟩,⟨Z1516,(R Z5083 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2522 49),(R (R Z5964 u68 68) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4574,Z7710,(R u15 Z738 15)⟩,⟨Z1817,(R (R Z5330 u86 86) u90 90),Z1817,Z1817⟩,⟨Z2753,Z6126,Z2753,Z2753⟩,⟨Z3540,Z6899,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3831,Z7071,(R u1 Z207 1)⟩,⟨Z1095,(R Z4818 u90 90),Z1095,Z1095⟩,⟨(R Z2133 u106 106),(R Z5547 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,Z6410,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R Z7238 u82 82),(R u65 Z440 65)⟩,⟨(R u92 Z1426 92),(R Z4977 u90 90),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2328,Z5767,Z2328,Z2328⟩,⟨Z3218,Z6659,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),(R Z4402 u90 90),(R Z7441 u116 116),(R u79 Z648 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5113 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z6787 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z757 79),Z4642,Z7755,(R u79 Z757 79)⟩,⟨Z1886,(R Z5365 u86 86),Z1886,Z1886⟩,⟨(R u102 Z2796 102),Z6162,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3595,(R Z6922 u83 83),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z6983,(R u65 Z29 65)⟩,⟨(R u79 Z794 79),Z4718,(R Z7840 u116 116),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2859,(R Z6220 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z268,Z3895,(R Z7134 u116 116),Z268⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4867,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2154 42),Z5598,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u44 Z3085 44),Z6525,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z496,Z4170,(R Z7288 u82 82),Z496⟩,⟨Z1481,Z5020,Z1481,Z1481⟩,⟨(R u102 Z2376 102),Z5832,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),Z6710,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4490,Z7587,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6063,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3455,(R Z6839 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7031 u116 116),(R u65 Z66 65)⟩,⟨Z934,Z4745,Z934,Z934⟩,⟨Z2016,Z5462,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6262 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4010,(R (R Z7173 u82 82) u83 83),(R u15 Z317 15)⟩,⟨(R Z1283 u90 90),Z4916,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5686,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3153 127),(R Z6559 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4274 u86 86),(R Z7344 u83 83),(R u79 Z544 79)⟩,⟨Z1504,Z5053,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5870,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6733 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,Z4540,Z7688,Z719⟩,⟨Z1786,Z5192,Z1786,Z1786⟩,⟨(R u49 Z2718 49),Z6098,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3500,(R Z6880 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3799,(R Z7051 u82 82),Z152⟩,⟨(R Z1071 u86 86),(R Z4795 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2075 104),(R Z5531 u90 90),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u42 Z2977 42),Z6318,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u88 Z382 88),Z4062,(R Z7198 u82 82),(R u88 Z382 88)⟩,⟨(R Z1314 u28 28),(R Z4952 u90 90),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u44 Z2260 44),Z5741,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3200,Z6614,Z3200,Z3200⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4356,(R (R Z7395 u83 83) u116 116),(R (R Z613 u68 68) u108 108)⟩,⟨Z1520,(R Z5087 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z5980 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4581,(R Z7727 u116 116),(R u79 Z743 79)⟩,⟨Z1822,(R (R Z5338 u86 86) u90 90),Z1822,Z1822⟩,⟨Z2764,Z6132,Z2764,Z2764⟩,⟨Z3563,(R Z6904 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,Z7096,(R u65 Z221 65)⟩,⟨(R Z1100 u24 24),(R Z4823 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5561 u90 90),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u63 Z3030 63),Z6428,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,(R Z7246 u82 82),(R u65 Z449 65)⟩,⟨(R u92 Z1430 92),Z4998,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2342,Z5777,Z2342,Z2342⟩,⟨Z3222,Z6666,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z659 79),(R Z4416 u90 90),Z7447,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6024 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R Z6807 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z761 15),Z4678,(R Z7763 u116 116),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5370 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),Z6168,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R Z6931 u83 83),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36390 ok36390)
