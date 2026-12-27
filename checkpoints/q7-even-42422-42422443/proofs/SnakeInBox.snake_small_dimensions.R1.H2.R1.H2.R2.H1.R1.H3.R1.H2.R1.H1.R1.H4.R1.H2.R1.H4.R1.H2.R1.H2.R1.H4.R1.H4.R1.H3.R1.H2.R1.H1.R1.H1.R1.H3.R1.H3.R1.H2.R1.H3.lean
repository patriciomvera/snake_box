import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 6567806592340562624548) (lf 57349)) (node (lf 56627600613383) (lf 138546787221520) (lf 56627600613383) (lf 56627600613383)) (node (lf 113812943986823) (lf 1135039055815114804) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852630117) (lf 666609712007053320) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 6936777503711955402790) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 7896161312436369653788) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 8855419050058031251528) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792478797) (lf 846777889042399240) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 9002920932959310135346) (lf 10182981046450943836164)) (node (lf 33538930286629) (lf 9298167911833444024360) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076883) (lf 9150593986731289870426) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863588) (lf 8707601870102859120652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506572230805) (lf 954855485616750608) (lf 936857580050448454) (lf 121506572230805)) (node (lf 33539064504365) (lf 1080980466318344236) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 1098969576328912934) (lf 68725718605901) (lf 68725718605901)) (node (lf 2040033) (lf 9002758786880050085908) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1335435) (lf 3326265) (lf 7748434241857140441124) (lf 1335435)) (node (lf 57727112241189) (lf 1135024762163740688) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 9298023806540972556346) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 828743699054886920) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3408225) (lf 9003074048749571244070) (lf 85771370446980)) (node (lf 96218677297294) (lf 819747494782402600) (lf 96218677297294) (lf 96218677297294)) (node (lf 53331750412305) (lf 1135023662652096588) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957302051044) (lf 936857579513495560) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5838659591) (lf 95668450738220) (lf 9003056040948131495986) (lf 5838659591)) (node (lf 93696104730989123407757334) (lf 117653515960364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482325) (lf 120952655151112) (lf 16443482325) (lf 16443482325)) (node (lf 66528305946681) (lf 9002812825677532119052) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8117414155484147122316) (lf 117653515894800) (lf 1044946171204403274) (lf 8117414155484147122316)) (node (lf 95509714830349899516968988) (lf 1135043453861691436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105181121531399715726917660) (lf 936849883938816056) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3350935) (lf 6936804515414115024916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 7674692301558441803812) (lf 2617319431)) (node (lf 101716168335525) (lf 85767007600668) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291233317385855918146) (lf 8043708263219759530048) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807456308923179341512744) (lf 909817289648668680) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927837190347636870) (lf 3309929) (lf 9002857878166480322602) (lf 927837190347636870)) (node (lf 7583670313) (lf 864783491727261736) (lf 7583670313) (lf 7583670313)) (node (lf 101553901350691461298454544) (lf 8855392031758801862734) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177937) (lf 1044950569250865160) (lf 16175177937) (lf 16175177937))) (node (node (lf 12349341846) (lf 1008911876090257472) (lf 8560226100085774745656) (lf 12349341846)) (node (lf 66524816023605) (lf 900825483422728236) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603593) (lf 1044912086343737356) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072701) (lf 8560181039900245147660) (lf 2072701) (lf 2072701))) (node (node (lf 87971266216078) (lf 100059182432272) (lf 8707908152260916215888) (lf 87971266216078)) (node (lf 11806208975238779568160) (lf 8855401021365870575662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778327) (lf 1044943972181000255) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 9002902902068126203924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152083120300038) (lf 3178833) (lf 9002920925262728740900) (lf 9740205152083120300038)) (node (lf 129205167055019) (lf 8855301932278463594524) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625469003) (lf 954873077803089992) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855486620552901755048) (lf 93464394285064) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5570256915) (lf 3342709) (lf 846774592386596914) (lf 5570256915)) (node (lf 102816619585683) (lf 900812289551695912) (lf 102816619585683) (lf 102816619585683)) (node (lf 102157552558725185994768402) (lf 8855401042256591503444) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 64329148440629) (lf 7453151215494289850380) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14698373275) (lf 85764859985936) (lf 936852082492309564) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 1117002666804314156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961242) (lf 1098959680724262932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 8560280119092047478796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351843) (lf 1080969471201902608) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1135012667535654964) (lf 1630279) (lf 1630279)) (node (lf 942115) (lf 1098992666073096272) (lf 942115) (lf 942115)) (node (lf 3260709) (lf 9003001981259928535060) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3375413) (lf 7453250307880231714852) (lf 90119)) (node (lf 100617059377319) (lf 1008919572671741968) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865450695) (lf 8855301946572114755638) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443580645) (lf 891789696731021320) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3342681) (lf 9002812839971183280166) (lf 42333143932939)) (node (lf 7315234853) (lf 8265105201110486532124) (lf 7315234853) (lf 7315234853)) (node (lf 114363102478478) (lf 9298276015816687157320) (lf 114363102478478) (lf 114363102478478)) (node (lf 62129722466349) (lf 1062950674377408520) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645553156100) (lf 3506559) (lf 8560226096787239862322) (lf 10182981059645553156100)) (node (lf 64325255864357) (lf 864786790262095916) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995624981) (lf 9298276037806919712880) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 8560036924712169029644) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914654638229) (lf 1080956277062172688) (lf 945864779305205830) (lf 103914654638229)) (node (lf 68723570860077) (lf 1008923970718318636) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 990885382885965866) (lf 68725987057749) (lf 68725987057749)) (node (lf 1843393) (lf 9002776801278559600660) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 8707664933691781955620) (lf 1409359877)) (node (lf 31338833174537) (lf 1117015860944044048) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 8043744288718243676218) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 936830091722391560) (lf 15638257863) (lf 15638257863))) (node (node (lf 10470137988) (lf 3514795) (lf 7674647268860702900266) (lf 10470137988)) (node (lf 3154485289) (lf 92364077367336) (lf 3154485289) (lf 3154485289)) (node (lf 44535388905489) (lf 1117010363385823308) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211023) (lf 1062958370958917640) (lf 7584211023) (lf 7584211023))) (node (node (lf 1499287) (lf 123151745310764) (lf 8560136028093227171896) (lf 1499287)) (node (lf 828762948696850582) (lf 138546787024940) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1098999269653364884) (lf 134148203995144) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872496543863466033208) (lf 828739303156154380) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 778273) (lf 136347495268368) (lf 9003056054142271029322) (lf 778273)) (node (lf 105565801365660) (lf 7379562416274619760686) (lf 105565801365660) (lf 105565801365660)) (node (lf 139103053766869) (lf 891816086688284732) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 7453331363877431509012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 8560136017098110894116) (lf 11208351879)) (node (lf 101166412513444) (lf 1008892084880769052) (lf 101166412513444) (lf 101166412513444)) (node (lf 99740291233317385788735498) (lf 8265096213702441074752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404841) (lf 1044925280483049480) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140957193) (lf 3244397) (lf 8707800044979138199594) (lf 1140957193)) (node (lf 4362412049) (lf 7084369471799921393704) (lf 4362412049) (lf 4362412049)) (node (lf 132506252353743) (lf 8855401038958056620110) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986913395) (lf 134148203937800) (lf 7986913395) (lf 7986913395))) (node (node (lf 6107144219) (lf 1008916278633300040) (lf 990893079266000952) (lf 6107144219)) (node (lf 11511308769138242388008) (lf 963875879145439276) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526426882121) (lf 738671709124853780) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329235005) (lf 7748569336651822268428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346513) (lf 131948911951888) (lf 1098993765584666706) (lf 4362346513)) (node (lf 581699) (lf 900819985864507444) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 936859779543466058) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293461) (lf 9002920916466635718676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 3293521) (lf 8560226089090658467876) (lf 5033271307)) (node (lf 1053944579064422562) (lf 8043681221830785957916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132727140365) (lf 1080973869248512072) (lf 51132727140365) (lf 51132727140365)) (node (lf 1925227) (lf 1098971775351734280) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3424633) (lf 7453376416366379712562) (lf 10403094675)) (node (lf 1089971177395601554) (lf 8265042157312772997160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410953392339) (lf 9150666041026793046100) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 8707529812508821061644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537050976269) (lf 963856087935844368) (lf 9002947960054632546364) (lf 33537050976269)) (node (lf 103916399648923) (lf 117653516156972) (lf 103916399648923) (lf 103916399648923)) (node (lf 120960977617098) (lf 846766896274964516) (lf 120960977617098) (lf 120960977617098)) (node (lf 1139544861982818492) (lf 6567779561946705330196) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1351717) (lf 954873077803057168) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1135017065582231604) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990885) (lf 1062964968028889170) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 6272640672762163413028) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8560054952304818077732) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 963886874261880848) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442438) (lf 9150539923744552026166) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1941733) (lf 990868890009567240) (lf 1941733) (lf 1941733))) (node (node (lf 42334217707533) (lf 3178845) (lf 7674737338654227218470) (lf 42334217707533)) (node (lf 33538124849165) (lf 8265123215508996046876) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523156041) (lf 1008919572671742028) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 936852081955274760) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537312389) (lf 95668450738192) (lf 8560235103986494619698) (lf 10537312389)) (node (lf 64325524299797) (lf 1080959575597105196) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610133) (lf 90166329114632) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 7674611223571009454092) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386137229) (lf 3490021392) (lf 8560280150977884684358) (lf 103914386137229)) (node (lf 68723839311925) (lf 1080983764853276716) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 891810589130145842) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 7453286327881157722132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 7453313358275015016484) (lf 2483200005)) (node (lf 7046766629) (lf 756690502258327580) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 7896107289032050409536) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1062930883167813640) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3154239495) (lf 3228003) (lf 6936804527508742930474) (lf 3154239495)) (node (lf 4362461225) (lf 981877083783659560) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192777) (lf 1117012562409111628) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1098989367538040840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 138549404860460) (lf 891813887195267128) (lf 14429642887)) (node (lf 1515577) (lf 1008906378532012076) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 801717705861644300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114361) (lf 7305757406889440149516) (lf 16712114361) (lf 16712114361))) (node (node (lf 778263) (lf 900815587817930768) (lf 9002956978249003581520) (lf 778263)) (node (lf 138551150198940) (lf 8265006131814288850990) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053717661) (lf 990895278490615868) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 8117414150532183326740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 7674737337554715590692) (lf 13356032135)) (node (lf 127555698237604) (lf 819740897712701468) (lf 127555698237604) (lf 127555698237604)) (node (lf 129207314768011) (lf 8265105220901695832128) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835899561) (lf 936839987327189000) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957257) (lf 3285391) (lf 6936804531906789441586) (lf 5435957257)) (node (lf 11215908652483279650832) (lf 7379535391378320605224) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 131956429430990) (lf 8855419053356566134862) (lf 131956429430990) (lf 131956429430990)) (node (lf 7718199347) (lf 1062977062656868360) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361555) (lf 131948912148547) (lf 8560280143281303289912) (lf 10537361555)) (node (lf 136901614297257) (lf 1116998268757737516) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526963769417) (lf 891794096455729172) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050138345532) (lf 8707800028486463782924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12953329821) (lf 1080963973643681808) (lf 1044956066809086040) (lf 12953329821)) (node (lf 14295834757) (lf 864793387331960884) (lf 14295834757) (lf 14295834757)) (node (lf 15101305041) (lf 1044946171204460618) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 8707800032884510294036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 990882084149723172) (lf 10403029131)) (node (lf 3020251173) (lf 963856087936237596) (lf 3020251173) (lf 3020251173)) (node (lf 12249052440094493458444) (lf 9150539933640156676168) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7315742763) (lf 909824986230177800) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 3187075) (lf 8117459203021131530290) (lf 12013756563)) (node (lf 31339638579237) (lf 963862685006004264) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582258228) (lf 6567779557548658819084) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85835946946058649289785356) (lf 1134992876326060048) (lf 1098981670956761148) (lf 85835946946058649289785356)) (node (lf 103366643826842) (lf 136347495530540) (lf 103366643826842) (lf 103366643826842)) (node (lf 120410617757850) (lf 945846088077295652) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007679) (lf 7453223277486374420500) (lf 1007679) (lf 1007679))) (node (node (lf 88255274378863047984037892) (lf 1080973869248479248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883271) (lf 963886874261880884) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 129749620613208) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7305658340891777351716) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 6936777502612443775012) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981902372551442448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876133) (lf 738671705165299720) (lf 1876133) (lf 1876133))) (node (node (lf 81000834017453136398098442) (lf 3293533) (lf 8560226090190170095654) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 963886874261880908) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 1044938474622779400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954848892909928580) (lf 864780749122306076) (lf 1062947375842787378) (lf 954848892909928580)) (node (lf 1499191) (lf 105557411659820) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 111057050353672) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 6789203536828359393292) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 109955994976272) (lf 8117504252211544850506) (lf 6936696433977169445004)) (node (lf 33538661785629) (lf 1117015860944044076) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718491165) (lf 1044932977064927282) (lf 68725718491165) (lf 68725718491165)) (node (lf 3285391) (lf 8117369114535909539860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 8707691955289546227748) (lf 11074183301)) (node (lf 3825541129) (lf 819740897712635932) (lf 3825541129) (lf 3825541129)) (node (lf 58829174317131) (lf 9298059838636526469184) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 801730896981164040) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3178857) (lf 7674692304856976687146) (lf 13892706443)) (node (lf 7583834159) (lf 1134999473395957800) (lf 7583834159) (lf 7583834159)) (node (lf 101553901350691461298487368) (lf 1135030259721961548) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584194641) (lf 1044949469739221000) (lf 7584194641) (lf 7584194641))) (node (node (lf 101165808402580) (lf 864786796906020910) (lf 8560199078488010473528) (lf 101165808402580)) (node (lf 35737953558569) (lf 102259682132012) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430126230) (lf 936825694683004940) (lf 14430126230) (lf 14430126230)) (node (lf 8389615731) (lf 8560136003903971360780) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319055) (lf 963865983540641808) (lf 1098992666073038928) (lf 1319055)) (node (lf 516151) (lf 7896107279136445759534) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 936857580520210502) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293453) (lf 7453376399873705295892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061023700435124228) (lf 3490125) (lf 9002902910864219226148) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128657491845258) (lf 8855446067257749012544) (lf 128657491845258) (lf 128657491845258)) (node (lf 132506789159081) (lf 801734195516096520) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1812111379) (lf 3178869) (lf 8560118010396182773810) (lf 1812111379)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 9150593980134220103758) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 6272559594774731063308) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627475) (lf 1008923975214694486) (lf 7674737350748855124028) (lf 12550627475)) (node (lf 16711688377) (lf 963880277192015916) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601495457864) (lf 81370236518420) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16980549821) (lf 990868890010189836) (lf 16980549821) (lf 16980549821))) (node (node (lf 303139) (lf 927847081589604368) (lf 1099005860212703320) (lf 303139)) (node (lf 14228717700) (lf 954868679756480564) (lf 14228717700) (lf 14228717700)) (node (lf 942181) (lf 114355585351760) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 1044916484390453268) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624270987) (lf 3359063) (lf 8560280132286187012132) (lf 13624270987)) (node (lf 33538124898341) (lf 1134992876326453276) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 8855401035659521736776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 990889780730806280) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3416479) (lf 7748542335944778924082) (lf 1220629)) (node (lf 64325524299827) (lf 8265105207707556298792) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089988771796639890) (lf 9298167937122211463254) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641320661) (lf 7674584201973245181964) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85837127663780156267462668) (lf 819747494782369808) (lf 9003056046445689634876) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 1008919572671741996) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 1062939679261450276) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072817) (lf 8707601874500905631764) (lf 2072817) (lf 2072817))) (node (node (lf 125355601207458) (lf 117653516156944) (lf 125355601207458) (lf 125355601207458)) (node (lf 98531217821732469624815622) (lf 1008923970718318644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1098999263142862940) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 8117315080136474017828) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 6789167521225479897124) (lf 90117)) (node (lf 56628003266567) (lf 954876376337989648) (lf 56628003266567) (lf 56628003266567)) (node (lf 127008023060679) (lf 7379562420672666271798) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 738667307118723080) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3227993) (lf 7305712385186817523750) (lf 1155085)) (node (lf 59926403964941) (lf 8265096193911231774748) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 9150566955237920948296) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792478765) (lf 936849882931986440) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981059645553156114) (lf 3408255) (lf 7748569357542543196210) (lf 10182981059645553156114)) (node (lf 33538930286613) (lf 9150666016837537234984) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610195) (lf 9298167939321234718810) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863572) (lf 9002749775282748817420) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914386186381) (lf 963862685005709328) (lf 8117504250012521594950) (lf 103914386186381)) (node (lf 33539064504349) (lf 1117009263874179116) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398229021) (lf 891806191083634730) (lf 51133398229021) (lf 51133398229021)) (node (lf 2040001) (lf 6567806583544469602324) (lf 2040001) (lf 2040001)))) (node (node (node (lf 729663413244969092) (lf 3359035) (lf 801730899531415588) (lf 729663413244969092)) (node (lf 3825541159) (lf 1008926169741606928) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852041) (lf 900822185156345914) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 846758097832804360) (lf 7449927751) (lf 7449927751))) (node (node (lf 9463480452) (lf 3440993) (lf 6789203553321033809962) (lf 9463480452)) (node (lf 11745444006) (lf 837761893560320040) (lf 11745444006) (lf 11745444006)) (node (lf 62127843434513) (lf 981902372551442508) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554573168874) (lf 945864778902454280) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5838921751) (lf 10939170860) (lf 9003074055346641010738) (lf 5838921751)) (node (lf 101717107957927) (lf 123151745187884) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803989) (lf 127550328659976) (lf 14832803989) (lf 14832803989)) (node (lf 66527500640313) (lf 6936804511016068513804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117414157133615890572) (lf 119852807585808) (lf 1062960569982320714) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 864786790262145070) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890978005) (lf 101161445818424) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408135) (lf 8707691946493453205524) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 7748479277853414228004) (lf 4764803079)) (node (lf 128104447402149) (lf 927827290380140572) (lf 128104447402149) (lf 128104447402149)) (node (lf 99739700883462732043010058) (lf 8265069192104676802624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 936838887815544840) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9346855575561) (lf 3342697) (lf 8707755008982864412714) (lf 9346855575561)) (node (lf 4362444817) (lf 900812289283096616) (lf 4362444817) (lf 4362444817)) (node (lf 101553901350691461164236816) (lf 9150539936938691559502) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145169) (lf 120952453791752) (lf 16175145169) (lf 16175145169))) (node (node (lf 12349341844) (lf 1080969471201927232) (lf 9002947957855609290808) (lf 12349341844)) (node (lf 66524279119913) (lf 105558217064492) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1044912086343999500) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727732084845) (lf 7674755338759085572108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214830097) (lf 105557411659792) (lf 9003056057440805912656) (lf 2214830097)) (node (lf 106115557171361) (lf 8855446057362144362542) (lf 106115557171361) (lf 106115557171361)) (node (lf 778319) (lf 1044943972181205062) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 909808494495481876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205152083120300036) (lf 3211601) (lf 7748569349845961801764) (lf 9740205152083120300036)) (node (lf 129204361715851) (lf 9298023790048298139676) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688525) (lf 963880277192048712) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150634525732254580904) (lf 990885382684229640) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5570453523) (lf 3252619) (lf 8117414167024857743410) (lf 5570453523)) (node (lf 133603213631667) (lf 7822320299542938452008) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 8265123246295321624660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 7674512144379207122956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8043618171440365453450) (lf 864776894657298448) (lf 8117504244514963456060) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 1135017065582231596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 747687704472633380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527037) (lf 8707908114877520871436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 1116998268757737488) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 954873077803057204) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 115455096979538) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8707908119275567382548) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 7674611236765148987428) (lf 155655)) (node (lf 96218610196615) (lf 1080977167783411728) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583378350214) (lf 9150449851752004452406) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1908965) (lf 909804095508938760) (lf 1908965) (lf 1908965))) (node (node (lf 42334217674763) (lf 3359067) (lf 7674674288259443916838) (lf 42334217674763)) (node (lf 4094009357) (lf 8855401011470265925660) (lf 4094009357) (lf 4094009357)) (node (lf 114363102445710) (lf 954876376337989708) (lf 114363102445710) (lf 114363102445710)) (node (lf 68726792233005) (lf 1098979471933243400) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312403) (lf 3539327) (lf 9002947954557074407474) (lf 10537312403)) (node (lf 64325255864341) (lf 900815587817930796) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 76972189384712) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 9002758782482003574796) (lf 8121147507) (lf 8121147507))) (node (node (lf 121506840682645) (lf 1116985074618007568) (lf 8560235114981610897478) (lf 121506840682645)) (node (lf 68723570860061) (lf 1080981565829988396) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 1044928579018416170) (lf 53332555767837) (lf 53332555767837)) (node (lf 1135043461647171776) (lf 6789203541226405904404) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 9002812838871671652388) (lf 2483101701)) (node (lf 57727112241161) (lf 1135030259721961488) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399367) (lf 8265105217603160948794) (lf 14027399367) (lf 14027399367)) (node (lf 15638257831) (lf 81369766199304) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3539297) (lf 801734198066298922) (lf 1171471)) (node (lf 4362461229) (lf 927833887449907240) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 1135024762163740748) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 1098987168514752520) (lf 7449927727) (lf 7449927727))) (node (node (lf 1761431) (lf 131948911886371) (lf 8707709980683172020280) (lf 1761431)) (node (lf 101167352135830) (lf 864791188308672556) (lf 101167352135830) (lf 101167352135830)) (node (lf 1761367) (lf 666609717040283660) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 8560117989505461846028) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 221207) (lf 138546786959376) (lf 945870276863344720) (lf 221207)) (node (lf 138551351550138) (lf 864786791067549742) (lf 138551351550138) (lf 138551351550138)) (node (lf 121510733455517) (lf 909830485197799484) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227913) (lf 7674692292762348781588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 8707709969688055742500) (lf 13355835527)) (node (lf 127554691580068) (lf 1080949679992438812) (lf 127554691580068) (lf 127554691580068)) (node (lf 129207314800843) (lf 8855392024062220468288) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 1062939679260966920) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361882121) (lf 3260781) (lf 1062942977796276266) (lf 44531361882121)) (node (lf 7583834153) (lf 7379517376979811090472) (lf 7583834153) (lf 7583834153)) (node (lf 132506252353737) (lf 9150548944137946316878) (lf 132506252353737) (lf 132506252353737)) (node (lf 8255348851) (lf 1044956066809085960) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959644179) (lf 116553870311459) (lf 1044936275599753272) (lf 3959644179)) (node (lf 106115288719529) (lf 981890277923356716) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 765693306889125908) (lf 53332287332425) (lf 53332287332425)) (node (lf 68726792364093) (lf 936825694213242892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830161) (lf 136347495333904) (lf 8560280157574954451026) (lf 6509830161)) (node (lf 614467) (lf 954863182198259764) (lf 614467) (lf 614467)) (node (lf 12986944728738600517664) (lf 945866978798223434) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326229) (lf 936830092259754004) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885902347) (lf 3342673) (lf 8707800041680603316260) (lf 2885902347)) (node (lf 1053937981793255562) (lf 8265042150715703230492) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928820162573) (lf 8265069196502723313736) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 828760191729549320) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3449251) (lf 7674737345251296985138) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8855337967672552390696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605092925651) (lf 9298239993616737894484) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 9002677717688710758412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237020685) (lf 1008892084880637968) (lf 8560235109484052758588) (lf 51129237020685)) (node (lf 103916399583387) (lf 119852807847980) (lf 103916399583387) (lf 103916399583387)) (node (lf 990912328639266970) (lf 891802892548751396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1007735) (lf 6789140490831622602772) (lf 1007735) (lf 1007735))) (node (node (lf 29140078370853) (lf 963880277192015888) (lf 29140078370853) (lf 29140078370853)) (node (lf 47833655336967) (lf 116553870311476) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876131) (lf 1098993765584724050) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 6567788577942053109796) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 8707628904894762926116) (lf 1106053)) (node (lf 127005875364007) (lf 1080980466318344208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 8043744286519220420662) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1044912086343319560) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3195229) (lf 8560181054193896308774) (lf 42334217805837)) (node (lf 59927477723173) (lf 9150566931048665137180) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412365) (lf 1080977167783411788) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630434348) (lf 945859281344233480) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14295474325) (lf 105564055535632) (lf 9002956961756329164850) (lf 14295474325)) (node (lf 64324987297813) (lf 1116988373152940076) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 97862910623752) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798679) (lf 8560054939110678544396) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 100059182366736) (lf 8707908146763358076998) (lf 121506572181645)) (node (lf 35738221912093) (lf 1117012562409111596) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556749) (lf 936846585403932722) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 7674647256766074994708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 7674674287159932289060) (lf 10000375941)) (node (lf 31338833158153) (lf 8855193845887406506012) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309112518) (lf 8043681241621995257920) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500755017) (lf 1098959680723648520) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301723143) (lf 3260771) (lf 828755795830571050) (lf 5301723143)) (node (lf 3154452497) (lf 1008898681950535720) (lf 3154452497) (lf 3154452497)) (node (lf 53331750363153) (lf 1135026961187029068) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211053) (lf 945870276460675080) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429905047) (lf 95668450787374) (lf 8560181064089500958776) (lf 14429905047)) (node (lf 35737953558581) (lf 1080963973643681836) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 846753702135431180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238713) (lf 7674692288364302270476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614215221262) (lf 95662612267024) (lf 990906273405534288) (lf 86441664369572614215221262)) (node (lf 138551351550108) (lf 8855301942174068244526) (lf 138551351550108) (lf 138551351550108)) (node (lf 1135030266232520916) (lf 1044938474623066172) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3195149) (lf 8560136008302017871892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 891803995751956615) (lf 3293515) (lf 891802892078989348) (lf 891803995751956615)) (node (lf 1400875) (lf 837755296490618908) (lf 1400875) (lf 1400875)) (node (lf 128657491869899) (lf 8855401031261475225664) (lf 128657491869899) (lf 128657491869899)) (node (lf 128108474212521) (lf 990883183660941320) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 7305739413381651562546) (lf 82209907356971112272592904)) (node (lf 11216124835161132335144) (lf 8264979106917989695528) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1080987069898670280) (lf 9150566958536455831630) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111830139851395719213236274) (lf 1099005860212703240) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537361547) (lf 138546787221571) (lf 8707908139066776682552) (lf 10537361547)) (node (lf 16711622839) (lf 1135012667535654956) (lf 16711622839) (lf 16711622839)) (node (lf 103972048137830297584173128) (lf 909808494965243924) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 14020088509751603462204) (lf 9002947933666353479692) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15100813469) (lf 1116992771199516688) (lf 1062970465587003480) (lf 15100813469)) (node (lf 15369576581) (lf 954865381221548084) (lf 15369576581) (lf 15369576581)) (node (lf 123709823778976) (lf 1062960569982378058) (lf 123709823778976) (lf 123709823778976)) (node (lf 3522845) (lf 9002947938064399990804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476770955) (lf 3277139) (lf 1044925280483475492) (lf 11476770955)) (node (lf 4094009387) (lf 981870486714155036) (lf 4094009387) (lf 4094009387)) (node (lf 12249124504285802504204) (lf 9298113886230101524552) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7181262891) (lf 936846584397053960) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 3219847) (lf 8560181060790966075442) (lf 14161240211)) (node (lf 64325255864371) (lf 7896161319033439420456) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 6789140486433576091660) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127537679366701088780) (lf 92361929850896) (lf 8560280145480326545468) (lf 85837127537679366701088780)) (node (lf 103366643761306) (lf 138546787221548) (lf 103366643761306) (lf 103366643761306)) (node (lf 1810525) (lf 90166329540644) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 7674584206371291693076) (lf 974943) (lf 974943))) (node (node (lf 88255274414891845003001860) (lf 1117002666804314128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848834) (lf 1008922871206674484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 134148203995224) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 7453232293481722200100) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 7305712384087305895972) (lf 1138823)) (node (lf 1384489) (lf 1008923970718318608) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9150666024534118629430) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 747678904554258440) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3342685) (lf 9002947947960004640806) (lf 81000834017453136196747268)) (node (lf 3154468903) (lf 9298167905236374257692) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 981901273039798348) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 1062952873400696840) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 92369915838504) (lf 1098976173398622258) (lf 1237015)) (node (lf 31339772796967) (lf 109955995041836) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 114355585286152) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393817) (lf 6936777489418304241676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117288054694580748428) (lf 5100634128) (lf 8560226109981379395658) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 1135030259721961516) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121531399715726983244) (lf 1098976173398417458) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293443) (lf 8560090972305744085012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3547567) (lf 9002839860469435924516) (lf 1220741)) (node (lf 7046897705) (lf 837755296490553372) (lf 7046897705) (lf 7046897705)) (node (lf 43435877294091) (lf 927847081589702720) (lf 43435877294091) (lf 43435877294091)) (node (lf 66527500509225) (lf 828752495148040200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222791) (lf 3211625) (lf 846770194340085802) (lf 11745222791)) (node (lf 7583686673) (lf 7084333443002902364200) (lf 7583686673) (lf 7583686673)) (node (lf 101553310987325458780586000) (lf 1117024657037197388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161873) (lf 1062963868517138440) (lf 7584161873) (lf 7584161873))) (node (node (lf 10738647188) (lf 1116988376039227438) (lf 7748569360841078079544) (lf 10738647188)) (node (lf 66524816023607) (lf 954865381221548076) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430027926) (lf 945832893937762316) (lf 14430027926) (lf 14430027926)) (node (lf 8389615707) (lf 8707709956493916209164) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269911) (lf 1008901980485435408) (lf 8560280156475442823248) (lf 1269911)) (node (lf 516143) (lf 8855337970971087274030) (lf 516143) (lf 516143)) (node (lf 1135030266232471708) (lf 945864779774967878) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326221) (lf 891794095985967124) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3457359) (lf 909817290588504100) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 9297996768450533867548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132727140427) (lf 9150593972437638709312) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835670185) (lf 846770192460890120) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3422724115) (lf 3195253) (lf 8707691962986127622194) (lf 3422724115)) (node (lf 32439284441139) (lf 8855301938875533361192) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 9150666037728258162766) (lf 50033618214931) (lf 50033618214931)) (node (lf 134156727763122) (lf 6567707499954620760076) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 14698111123) (lf 1080981569252753494) (lf 8560181066288524214332) (lf 14698111123)) (node (lf 16711622825) (lf 981894675969933356) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987498056) (lf 990873288258060308) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980484317) (lf 1044912086343942156) (lf 16980484317) (lf 16980484317))) (node (node (lf 319523) (lf 954868679756480528) (lf 1099008059235991640) (lf 319523)) (node (lf 15302459524) (lf 1008911876090232884) (lf 15302459524) (lf 15302459524)) (node (lf 876647) (lf 990906273606893648) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 1062930883168370708) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476885643) (lf 3408215) (lf 8707908128071660404772) (lf 11476885643)) (node (lf 24741897609229) (lf 8043708243428550230044) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 9150548940839411433544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1044932977064558600) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 3473789) (lf 909824987169898546) (lf 46731190509587)) (node (lf 29140480991253) (lf 9150548923247225389096) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970819895442) (lf 9150666042126304673878) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104664576213) (lf 7748371178268217606156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736230924) (lf 837761893560287248) (lf 9003074060844199149628) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 1080977167783411756) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555816989) (lf 1098968476817285156) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072801) (lf 9002749779680795328532) (lf 2072801) (lf 2072801))) (node (node (lf 1026913085091496068) (lf 119852807847952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821735768159698950) (lf 1008926169741606964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 1062977062656868447) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 8560036937906308562980) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 6936741473815424745508) (lf 155653)) (node (lf 88859811084653856798556166) (lf 963883575726948368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 7822284278442500816950) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 828739301008310280) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3277145) (lf 7674647266661679644710) (lf 15944059559947)) (node (lf 4094009381) (lf 9298113862040845713436) (lf 4094009381) (lf 4094009381)) (node (lf 114363102478534) (lf 8855446071655795523656) (lf 114363102478534) (lf 114363102478534)) (node (lf 68727060930637) (lf 101160975794184) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 936846584934170674) (lf 10182981059645083369476)) (node (lf 64325524332597) (lf 9298275998224501112872) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972369429) (lf 9150666044325327929434) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004498644) (lf 7305658327697637818380) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506572230797) (lf 981877083783626768) (lf 8707800060372300988486) (lf 121506572230797)) (node (lf 68723570860085) (lf 1135023662652096556) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 936842187357421610) (lf 68725718605853) (lf 68725718605853)) (node (lf 1974497) (lf 6936741465019331723284) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8117369123332002562084) (lf 1089541)) (node (lf 2751782921) (lf 1080983764853276688) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 7822320309438543102010) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 891794094777597960) (lf 7986798663) (lf 7986798663))) (node (node (lf 10470137994) (lf 3473761) (lf 6936777505910978658346) (lf 10470137994)) (node (lf 11745443982) (lf 864783491727196200) (lf 11745443982) (lf 11745443982)) (node (lf 53331750395977) (lf 1008923970718318668) (lf 53331750395977) (lf 53331750395977)) (node (lf 138554371817700) (lf 108857557303304) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1237139) (lf 102265520603180) (lf 7674692312553558081592) (lf 1237139)) (node (lf 101717107957911) (lf 131948911951916) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 127550328922120) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543863466164312) (lf 7305739392490930634764) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 270363) (lf 123151745122320) (lf 1098989367538155594) (lf 270363)) (node (lf 139101174472891) (lf 7084369475098456277038) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218715) (lf 1044936275599810616) (lf 139103322218715) (lf 139103322218715)) (node (lf 3457287) (lf 9002839851673342902292) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 846766895805202468) (lf 4765048839)) (node (lf 128105521160359) (lf 954848888547016732) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291179273090748661770) (lf 8855365002464456196160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487591464) (lf 90165859352584) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973577) (lf 3178861) (lf 8117504234619358806058) (lf 1140973577)) (node (lf 7583834157) (lf 1008898681950601256) (lf 7583834157) (lf 7583834157)) (node (lf 123709085573321) (lf 8043744299713359953998) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506990739664) (lf 127550328864776) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 945857082723811384) (lf 1269787)) (node (lf 66524816023593) (lf 927847081589604396) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348809) (lf 1062926485121916940) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329366109) (lf 909804096448970764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346525) (lf 116553870114832) (lf 9003074071839315427408) (lf 4362346525)) (node (lf 12953559225) (lf 9150666020136072118318) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 1062958370959122502) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 8560199058696801173524) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3244369) (lf 936838888352776228) (lf 1138699)) (node (lf 129205167022219) (lf 900805692481929244) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 981894675969966152) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579047833768) (lf 1044928579017981960) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 8560136024794692288562) (lf 82814444134824463330082835)) (node (lf 837769598262853778) (lf 7896107275837910876200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020455122562727954) (lf 8855446078252865290324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 666609716570521612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 85767007469584) (lf 8560226102284798001212) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 113254932774956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 765702102982148132) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 9003056020057410568204) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1400995) (lf 109956263641104) (lf 1400995) (lf 1400995)) (node (lf 56630151028807) (lf 963880277192015924) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 990907373118521426) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 765702102512386084) (lf 155659)) (node (lf 127005338443943) (lf 1117005965339246608) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177416278150) (lf 7822320307239519846454) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638241445) (lf 936825693675814920) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3391835) (lf 828753596807315494) (lf 24740957921293)) (node (lf 7315365933) (lf 9150548916650155622428) (lf 7315365933) (lf 7315365933)) (node (lf 113813011087502) (lf 963883575726948428) (lf 113813011087502) (lf 113813011087502)) (node (lf 110016824881924623630630988) (lf 891816085010481160) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295408787) (lf 92369915805712) (lf 945853784188928050) (lf 14295408787)) (node (lf 33538661720085) (lf 95662612267052) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672078421) (lf 81368088477704) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147495) (lf 6789167508031340363788) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914654638221) (lf 1134999473395925008) (lf 1044943972181147718) (lf 103914654638221)) (node (lf 35738221977645) (lf 1117010363385823276) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057741) (lf 1098971775352168490) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3277117) (lf 6936804524210208047140) (lf 1409392645)) (node (lf 3825541157) (lf 1117024657037197328) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 900825483691229248) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 990873288056143880) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 3162467) (lf 8117369126630537445418) (lf 5301739535)) (node (lf 3154485265) (lf 954855485616783400) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395921) (lf 1008926169741606988) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449731119) (lf 1044946171204288520) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642899) (lf 131952334995500) (lf 9002857885863061717048) (lf 14429642899)) (node (lf 101167352037526) (lf 900819985864507436) (lf 101167352037526) (lf 101167352037526)) (node (lf 48934106587207) (lf 738667311078342668) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496542763149099064) (lf 8707691942095406694412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 221199) (lf 819750793317302288) (lf 8117513262709334491216) (lf 221199)) (node (lf 1135012671898730652) (lf 7822284274044454305838) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053766813) (lf 936852082962071612) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 7748479269057321205780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 9002857874867945439268) (lf 11208417415)) (node (lf 1044936279962468516) (lf 1116978477548273692) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410416439435) (lf 9150539929242110165056) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388489) (lf 1098968476816801800) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957261) (lf 3309933) (lf 8707908131370195288106) (lf 5435957261)) (node (lf 7583637521) (lf 8264961092519480180776) (lf 7583637521) (lf 7583637521)) (node (lf 123159329751240) (lf 9298122896727891165262) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679251) (lf 1062970465587003400) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959644171) (lf 117653516156963) (lf 1062950674377670712) (lf 3959644171)) (node (lf 12953526455) (lf 1008911876090232876) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 801722101760671764) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 8117504218126684389388) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6510092321) (lf 138546787024912) (lf 8707908153360427843666) (lf 6510092321)) (node (lf 680003) (lf 1008906378532012084) (lf 680003) (lf 680003)) (node (lf 12986944728738600452128) (lf 111057050468426) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391773) (lf 8117504222524730900500) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033517067) (lf 3162451) (lf 9002947946860493013028) (lf 5033517067)) (node (lf 1053944578863022218) (lf 9150485866255372320796) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 7896161336625625464904) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255283307) (lf 846774590507466760) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161191059) (lf 3506553) (lf 7748524321546269409330) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9150485872852442087464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361361107) (lf 8265123247394833252438) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389332) (lf 6125057699778824273932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51131384569877) (lf 1080949679992307728) (lf 1044938474623008828) (lf 51131384569877)) (node (lf 846779546229620890) (lf 123151745384492) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960977617050) (lf 909817291058266148) (lf 120960977617050) (lf 120960977617050)) (node (lf 1007727) (lf 6936714443421567451156) (lf 1007727) (lf 1007727))) (node (node (lf 88253503491431971867082756) (lf 981894675969933328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1008919572671742004) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 120952655151192) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 9002776810074652622884) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1117009263874179088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852103) (lf 8265105215404137693238) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 1062926485121237000) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 3244381) (lf 7748569350945473429542) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 9298140883638609985564) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 1117005965339246668) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 103359999082504) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295408773) (lf 131952334995472) (lf 990889780731117618) (lf 14295408773)) (node (lf 93091568025198314593337380) (lf 100059182432300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 103360468844552) (lf 14832804051) (lf 14832804051)) (node (lf 7986798647) (lf 8707628891700623392780) (lf 7986798647) (lf 7986798647))) (node (node (lf 121508719730837) (lf 102258474057744) (lf 9003056051943247773766) (lf 121508719730837)) (node (lf 68723839311917) (lf 1135026961187029036) (lf 68723839311917) (lf 68723839311917)) (node (lf 51132995575837) (lf 97862910935090) (lf 51132995575837) (lf 51132995575837)) (node (lf 3252619) (lf 7748434233061047418900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 828752497295687716) (lf 11074117765)) (node (lf 57728185999397) (lf 783712100156801052) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 8855337980866691924032) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 747687700647411720) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301985295) (lf 3309923) (lf 7305757423382114566186) (lf 5301985295)) (node (lf 7583686697) (lf 1080956277062205480) (lf 7583686697) (lf 7583686697)) (node (lf 62127843385361) (lf 1080987063388209228) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 114355115524104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416376981) (lf 819750800632234030) (lf 8707755016679445807160) (lf 12416376981)) (node (lf 31339772813353) (lf 1116992771199516716) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430126278) (lf 891789698409218060) (lf 14430126278) (lf 14430126278)) (node (lf 16712016057) (lf 846753701665669132) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319067) (lf 927837185984806928) (lf 1044949469739286608) (lf 1319067)) (node (lf 532543) (lf 9150449847353957941294) (lf 532543) (lf 532543)) (node (lf 1008927827197329564) (lf 1098981670956818492) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244301) (lf 8707709960891962720276) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133315338247) (lf 3342667) (lf 8560181053094384680996) (lf 40133315338247)) (node (lf 32438747504683) (lf 864776894657495068) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593516682) (lf 9150548936441364922432) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803273) (lf 1044926379994693640) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3424627) (lf 7674674294856513683506) (lf 1204243)) (node (lf 11216124825265393434640) (lf 7379562412976084877352) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 131956429430984) (lf 9298140911126400680014) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443662547) (lf 1099008059235991560) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550643867) (lf 981897979403911246) (lf 9003074058645175894072) (lf 12550643867)) (node (lf 12953526441) (lf 109956263641132) (lf 12953526441) (lf 12953526441)) (node (lf 12691792317210438565960) (lf 936830092729516052) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980549869) (lf 8560235083095773691916) (lf 16980549869) (lf 16980549869))) (node (node (lf 1581217) (lf 900825483422728208) (lf 1098999263142838360) (lf 1581217)) (node (lf 15369674885) (lf 1135009369000722484) (lf 15369674885) (lf 15369674885)) (node (lf 843877) (lf 1098989367538212938) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 8560235087493820203028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624254603) (lf 3293523) (lf 1062939679261392932) (lf 13624254603)) (node (lf 3020251149) (lf 1008892084881031196) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 8043744296414825070664) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 945853783786012680) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3375485) (lf 9002902918560800620594) (lf 14161436819)) (node (lf 33538661834789) (lf 8265096200508301541416) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954121427) (lf 8855446079352376918102) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 112434676543674628493180980) (lf 6936714439023520940044) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85837127663781805736280084) (lf 783718697226534928) (lf 9003002003250161090620) (lf 85837127663781805736280084)) (node (lf 102816283967642) (lf 963883575726948396) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332555817045) (lf 990882084351082532) (lf 53332555817045) (lf 53332555817045)) (node (lf 14093861976347205419070) (lf 738671708655091732) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 88255274414894044026257412) (lf 113254932774928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 1080980466318344244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 1044956066809110620) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 7674593222366639472676) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 7453286336677250744356) (lf 1204359)) (node (lf 2751782949) (lf 1080981565829988368) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 7379562422871689527354) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 765693303332175880) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098436) (lf 3318163) (lf 1044926379995103270) (lf 81000834017453136398098436)) (node (lf 7449468967) (lf 783718697226567720) (lf 7449468967) (lf 7449468967)) (node (lf 44535523123217) (lf 1008922871206674508) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399416036) (lf 1098981670956531720) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3691175955) (lf 783718705078321192) (lf 8560280139982768406578) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 5100699692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916693) (lf 115455096930312) (lf 14295916693) (lf 14295916693)) (node (lf 66528306077785) (lf 7674647252368028483596) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414157133615939732) (lf 113254932512784) (lf 8560235117180634153034) (lf 8117414157133615939732)) (node (lf 68723570810909) (lf 1117024657037197356) (lf 68723570810909) (lf 68723570810909)) (node (lf 105180088500219139439820828) (lf 1098976173398679602) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3318163) (lf 8707664924895688933396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 3162439) (lf 7305757420083579682852) (lf 1351813)) (node (lf 7046766601) (lf 864776894657429532) (lf 7046766601) (lf 7046766601)) (node (lf 58829979623499) (lf 1008911876090331200) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751488355205487820872) (lf 846766893925957640) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892706439) (lf 3228009) (lf 8560136020396645777450) (lf 13892706439)) (node (lf 4362444841) (lf 8855220874082240544808) (lf 4362444841) (lf 4362444841)) (node (lf 101553901283135817486237712) (lf 8043735292514105196622) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177961) (lf 1098992666072973320) (lf 16175177961) (lf 16175177961))) (node (node (lf 101165808402580) (lf 1135002774548742190) (lf 936849883469054008) (lf 101165808402580)) (node (lf 66524279136297) (lf 1080966172666970156) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211594469526) (lf 76972190007308) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615675) (lf 9002857861673805905932) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269903) (lf 1080959575597105168) (lf 8707854109065387671632) (lf 1269903)) (node (lf 1581121) (lf 954858784151928878) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 108858027212870) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 8560181044298291658772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 8560199067492894195748) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 8043645193033766928412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162635) (lf 9150666030031676768320) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063176) (lf 891806189405683720) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5570207763) (lf 3277173) (lf 9002839868166017318962) (lf 5570207763)) (node (lf 92487031301390908245950482) (lf 9150449844055423057960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026183699) (lf 9298239990318203011150) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 6936642381429482881036) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 1117010366271782998) (lf 8707755018878469062716) (lf 12550627467)) (node (lf 1116998273120780456) (lf 1008916274136809516) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1794139) (lf 1044916484390510612) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 1062926485121859596) (lf 16980484285) (lf 16980484285))) (node (node (lf 352291) (lf 963875879145439248) (lf 9003056064037875679324) (lf 352291)) (node (lf 125358554284164) (lf 1080969471201902644) (lf 125358554284164) (lf 125358554284164)) (node (lf 942183) (lf 1044949469739343952) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 1098959680724205588) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 9003056033251550101540) (lf 13624369291)) (node (lf 59926403964965) (lf 8265069172313467502620) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300615) (lf 9298122893429356281928) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 1062947375842476040) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3506557) (lf 8117477217419641045042) (lf 46732801187861)) (node (lf 64324987412517) (lf 8855446054063609479208) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113170) (lf 9298239994716249522262) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104664461525) (lf 738667310608580620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86322065875085) (lf 864783491727163408) (lf 8560199086184591867974) (lf 86322065875085)) (node (lf 35738222026781) (lf 963886874261880876) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 891803992060379174) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072769) (lf 6936723450620822208532) (lf 2072769) (lf 2072769))) (node (node (lf 125355399856260) (lf 123151745384464) (lf 125355399856260) (lf 125355399856260)) (node (lf 118211393167559) (lf 1080987063388209204) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 8707610890496253411364) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 7305676355290286866468) (lf 286725)) (node (lf 88859811120682653817520134) (lf 981897974504865808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 8265006136212335362102) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 846753699786227720) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3293529) (lf 8560090982201348735014) (lf 42332338626571)) (node (lf 3020201997) (lf 8043744272225569259548) (lf 3020201997) (lf 3020201997)) (node (lf 936862535504150670) (lf 9150593976835685220424) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727060930605) (lf 1044936275599491080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 8117504239017405317170) (lf 83418980840616371454885892)) (node (lf 31339638464533) (lf 95661001654316) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045651) (lf 9150666047623862812768) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 7674593209172499939340) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88521223348365) (lf 1008898681950502928) (lf 9002947965552190685254) (lf 88521223348365)) (node (lf 33539064438813) (lf 981902372551442476) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767885) (lf 93464864423978) (lf 53332555767885) (lf 53332555767885)) (node (lf 1974465) (lf 8707628896098669903892) (lf 1974465) (lf 1974465)))) (node (node (node (lf 872488965) (lf 3440955) (lf 8560090981101837107236) (lf 872488965)) (node (lf 7046766631) (lf 1080987063388209168) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 954865381221695546) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 909808493555515400) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771370446980) (lf 3490145) (lf 7305712387385840779306) (lf 85771370446980)) (node (lf 11745411214) (lf 900812289283031080) (lf 11745411214) (lf 11745411214)) (node (lf 62127843418185) (lf 1080981565829988428) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554573168868) (lf 1044943972181000200) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1237127) (lf 105564055535660) (lf 846777890921480248) (lf 1237127)) (node (lf 101717107859607) (lf 136347495333932) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416725) (lf 129749620613128) (lf 16443416725) (lf 16443416725)) (node (lf 13872496543863466164280) (lf 7674674273965792755724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270359) (lf 131948911886352) (lf 8560280153176907939914) (lf 270359)) (node (lf 139100906021021) (lf 8855256906177794457646) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890977949) (lf 1098979471933562936) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 7305757411287486660628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79187223900077411688054791) (lf 3342663) (lf 8117414159328276348964) (lf 79187223900077411688054791)) (node (lf 128105521160357) (lf 963856087935975452) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233316286277107722) (lf 7896161332227578953792) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205353373736) (lf 990882084149297160) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 18143082815497) (lf 3195245) (lf 8560226092389193351210) (lf 18143082815497)) (node (lf 7583670289) (lf 1134999473396023336) (lf 7583670289) (lf 7583670289)) (node (lf 132505178595529) (lf 8265105228598277226574) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 129749620555784) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 954873077803057187) (lf 8707809059874974351416) (lf 3959660571)) (node (lf 11511308765289750364200) (lf 954868679756480556) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526963769431) (lf 1098955282677751820) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366077) (lf 8560199054298754662412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830173) (lf 123151745187856) (lf 1044950569250914386) (lf 6509830173)) (node (lf 106115490054304) (lf 864791188308672564) (lf 106115490054304) (lf 106115490054304)) (node (lf 53332555800657) (lf 1098987168514957382) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 8707773011286746021908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3260753) (lf 8117504231320823922724) (lf 2885787659)) (node (lf 837765199679471754) (lf 7896107269240841109532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625501773) (lf 1008916274136842312) (lf 59929625501773) (lf 59929625501773)) (node (lf 9150666052578913616040) (lf 1062942977795899400) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3408249) (lf 9002857882564526833714) (lf 10134659219)) (node (lf 1089973376620322978) (lf 8043681228427855724584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222074355730) (lf 9298167936022699835476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306044981) (lf 8559955859918876213260) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 18143888187405) (lf 927827290380009488) (lf 8707800054874742849596) (lf 18143888187405)) (node (lf 103916399648939) (lf 116553870311468) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 828752497765449764) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 9003074034455920082956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1466531) (lf 927851479636181008) (lf 1466531) (lf 1466531)) (node (lf 43435608825863) (lf 1008916274136809524) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925349) (lf 1044950569250971730) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 9003074038853966594068) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 8117333094534983532580) (lf 286739)) (node (lf 100616656707719) (lf 1135020364117164048) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789254) (lf 9150485880549023481910) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443613413) (lf 76971719622664) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3490139) (lf 9002857875967457067046) (lf 42333143965709)) (node (lf 7315234829) (lf 9298122869240100470812) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 981897974504865868) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 909830483788398600) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108525670547) (lf 10939105296) (lf 8117513246216660074546) (lf 117108525670547)) (node (lf 64325524299813) (lf 1008901980485435436) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133264076821) (lf 81370235961352) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 6936741460621285212172) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682637) (lf 95660598984720) (lf 1098987168514900038) (lf 121506840682637)) (node (lf 35738221977629) (lf 1008926169741606956) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555702301) (lf 846774592856358962) (lf 53332555702301) (lf 53332555702301)) (node (lf 3187075) (lf 7305712375291212873748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 7305739405685070168100) (lf 2483134469)) (node (lf 2751766537) (lf 1135043453861691408) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1044916484389896200) (lf 1908841) (lf 1908841))) (node (node (lf 5301723147) (lf 3195235) (lf 9002812842170206535722) (lf 5301723147)) (node (lf 7583686701) (lf 963862685005742120) (lf 7583686701) (lf 7583686701)) (node (lf 62127843418129) (lf 1080983764853276748) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1062960569982205960) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 131948912074796) (lf 7674737348549831868472) (lf 12282159239)) (node (lf 100617260679318) (lf 100060658843692) (lf 100617260679318) (lf 100617260679318)) (node (lf 48934106488855) (lf 765688908842614796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114409) (lf 9002839847275296391180) (lf 16712114409) (lf 16712114409))) (node (node (lf 778267) (lf 864786790262095888) (lf 8560235120479169036368) (lf 778267)) (node (lf 1135012671898730652) (lf 7896071250339426730030) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890928797) (lf 103360469073980) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326217) (lf 846758099712180244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 7453376408669798318116) (lf 13355901063)) (node (lf 127555698237606) (lf 1134992876326191132) (lf 127555698237606) (lf 127555698237606)) (node (lf 129206509461643) (lf 8043744292016778559552) (lf 129206509461643) (lf 129206509461643)) (node (lf 132506789388457) (lf 828753594659684360) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731785) (lf 3342701) (lf 9003074050948594499626) (lf 2214731785)) (node (lf 7583834129) (lf 9150404808059149271080) (lf 7583834129) (lf 7583834129)) (node (lf 131955422773448) (lf 8265123242996786741326) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852679219) (lf 1098999263142838280) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107389979) (lf 117658683621452) (lf 1098979471933505592) (lf 6107389979)) (node (lf 12416639145) (lf 1080969471201902636) (lf 12416639145) (lf 12416639145)) (node (lf 66526426865737) (lf 801722103908155412) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675216444) (lf 8560226075896518934540) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319069) (lf 864791188308672528) (lf 9003056058540317540434) (lf 1319069)) (node (lf 15369674953) (lf 1080963973643681844) (lf 15369674953) (lf 15369674953)) (node (lf 12986944728738332016672) (lf 990902975072010314) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440925) (lf 8560226080294565445652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 8560235096289913225252) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 954848888547278876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285802504266) (lf 8043735289215570313288) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742795) (lf 891810587452260360) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 3539321) (lf 891810588660383794) (lf 14161207443)) (node (lf 33538930286643) (lf 927833887450169384) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410819158163) (lf 8855419057754612645974) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389300) (lf 6272631652368769122316) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 51131384569869) (lf 1116978477548142608) (lf 1062952873400926268) (lf 51131384569869)) (node (lf 103366643826858) (lf 131948912148524) (lf 103366643826858) (lf 103366643826858)) (node (lf 120960977551514) (lf 936838888822538276) (lf 120960977551514) (lf 120960977551514)) (node (lf 1007711) (lf 7305649324896429572116) (lf 1007711) (lf 1007711))) (node (node (lf 88255274414894044227608610) (lf 1008916274136809488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630151012359) (lf 1080977167783411764) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990887) (lf 127550328922200) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 6936723459416915230756) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 6789203550022498926628) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1135023662652096528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 9150548930943806783542) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1098955282677071880) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3277149) (lf 936839987864404006) (lf 81000834017446539126980612)) (node (lf 59927477723149) (lf 8855446047466539712540) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523155985) (lf 1135020364117164108) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824881924623227781164) (lf 990895278289027080) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117108525670533) (lf 89620667007004) (lf 1044932977064869938) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 102258474123308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 108858027065352) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 9002776796880513089548) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730829) (lf 105557411594256) (lf 936859779073704010) (lf 121508719730829)) (node (lf 68723839311901) (lf 1080987063388209196) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 990889780932476978) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260675) (lf 801722103438393364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155205) (lf 3506497) (lf 8560118002699601379364) (lf 1155205)) (node (lf 57727112224777) (lf 85765396987932) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 9150485886046581620800) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 765702099425329160) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3342691) (lf 7453331375972059414570) (lf 11745222795)) (node (lf 4362461201) (lf 1116985074618040360) (lf 4362461201) (lf 4362461201)) (node (lf 62128917192721) (lf 1117015860944044108) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194665) (lf 990906273405468680) (lf 7584194665) (lf 7584194665))) (node (node (lf 12416458901) (lf 837765199141748782) (lf 909828285704781880) (lf 12416458901)) (node (lf 66524279136309) (lf 864793387331960876) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211594469526) (lf 909804096918732812) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905574121656) (lf 8117414146134136815628) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1319063) (lf 954858784151683088) (lf 1062963868517204048) (lf 1319063)) (node (lf 516155) (lf 900815588086579246) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 909835982755938374) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260685) (lf 9002857866071852417044) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 8707755005684329529380) (lf 40134926016521)) (node (lf 58827831894059) (lf 1134992876326256668) (lf 58827831894059) (lf 58827831894059)) (node (lf 128656686538890) (lf 8265123235300205346880) (lf 128656686538890) (lf 128656686538890)) (node (lf 136905372803241) (lf 1098969576328445960) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675923) (lf 3539315) (lf 828760193877082162) (lf 1543675923)) (node (lf 11216124835160998084624) (lf 7896071247040891846696) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1728595) (lf 8855446074954330406990) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698127515) (lf 1008919577168183374) (lf 7453376421863937851452) (lf 14698127515)) (node (lf 136902151184553) (lf 954873077803057196) (lf 136902151184553) (lf 136902151184553)) (node (lf 12691900407449987498068) (lf 945837291984273428) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980549853) (lf 9002956940865608237068) (lf 16980549853) (lf 16980549853))) (node (node (lf 1843361) (lf 105558217064464) (lf 1062977062656868440) (lf 1843361)) (node (lf 15302557896) (lf 900825483422728244) (lf 15302557896) (lf 15302557896)) (node (lf 876645) (lf 945870277333106768) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 9002956945263654748180) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476787339) (lf 3342675) (lf 1098968476817227812) (lf 11476787339)) (node (lf 7315234859) (lf 1116978477548535836) (lf 7315234859) (lf 7315234859)) (node (lf 44535523139655) (lf 8265105225299742343240) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 97862440861704) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7674755359649806499890) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 9150539916047970631720) (lf 33538661834773) (lf 33538661834773)) (node (lf 981902380739747986) (lf 9150593984532266614870) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 112434676557187076642734132) (lf 7305649320498383061004) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85837127663781805736280076) (lf 92362466721808) (lf 8707908141265799938108) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 981897974504865836) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 1044925280483532836) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072825) (lf 8560027921910960783380) (lf 2072825) (lf 2072825))) (node (node (lf 92370051022980) (lf 116553870311440) (lf 92370051022980) (lf 92370051022980)) (node (lf 98531217785703672605851654) (lf 1135023662652096564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1089999768121016482) (lf 1062970465587028060) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3309867) (lf 747687704002871332) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3309881) (lf 7674647265562168016932) (lf 1204363)) (node (lf 22542605918217) (lf 1117010363385823248) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 7822284280641524072506) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 801722100888010760) (lf 7047274567) (lf 7047274567))) (node (node (lf 85771370446980) (lf 3375457) (lf 8560280133385698639910) (lf 85771370446980)) (node (lf 96218744414351) (lf 92362466754600) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 1080980466318344268) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 909835981346619400) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5838659603) (lf 864783498371137576) (lf 9003001997752602951730) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 116553870114860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 6376062984) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 8560090967907697573900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414157133615939724) (lf 116553870049296) (lf 990902974870650954) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 1135039055815114796) (lf 68723570745373) (lf 68723570745373)) (node (lf 105181121531399715726983196) (lf 891813887665029176) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3326211) (lf 9002812830075578630164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3211591) (lf 7453331372673524531236) (lf 1105927)) (node (lf 57728185999369) (lf 900805692213264412) (lf 57728185999369) (lf 57728185999369)) (node (lf 50032947060747) (lf 1080969471202000960) (lf 50032947060747) (lf 50032947060747)) (node (lf 108807751488355205487820840) (lf 891802890870751240) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892968591) (lf 3260777) (lf 8707709972986590625834) (lf 13892968591)) (node (lf 3020234769) (lf 819747494782468136) (lf 3020234769) (lf 3020234769)) (node (lf 101553901350691461298487312) (lf 8265096221399022469198) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057856721) (lf 115454627168264) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12349259924) (lf 864793393975787578) (lf 8117504242315940200504) (lf 12349259924)) (node (lf 35737953542185) (lf 1135009369000722476) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348821) (lf 990868890211549196) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255135803) (lf 7674737324360576057356) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 1116988373152940048) (lf 9003002014245277368400) (lf 1237135)) (node (lf 4362575929) (lf 8855392014166615818286) (lf 4362575929) (lf 4362575929)) (node (lf 778331) (lf 990900776048754758) (lf 778331) (lf 778331)) (node (lf 3391763) (lf 8707754996888236507156) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9740205152082650513412) (lf 3539279) (lf 8707773020082839044132) (lf 9740205152082650513412)) (node (lf 102816082649227) (lf 8265006121918684200988) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388921869) (lf 927851479636213832) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063144) (lf 909820588183601160) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422740499) (lf 3309941) (lf 7674692309255023198258) (lf 3422740499)) (node (lf 92487031319405306755432466) (lf 9298023796645367906344) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 8265105231896812109908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 7305577262904345001996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14698111115) (lf 756690501989793808) (lf 8560199080687033729084) (lf 14698111115)) (node (lf 1531963) (lf 1080973869248479276) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 1062930883168428052) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980353213) (lf 1098955282677694476) (lf 16980353213) (lf 16980353213))) (node (node (lf 417827) (lf 1008911876090232848) (lf 9003074085033454960744) (lf 417827)) (node (lf 15302557828) (lf 1116998268757737524) (lf 15302557828) (lf 15302557828)) (node (lf 942187) (lf 1062963868517261392) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 8560280123490093989908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624500363) (lf 3178841) (lf 9003074047650059616292) (lf 13624500363)) (node (lf 33538124898317) (lf 8855364982673246896156) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 8265123239698251857992) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722712141) (lf 1098976173398310920) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 8560199075189475590194) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 9150593959243499175976) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 8855446081551400173658) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 8560027917512914272268) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914386186389) (lf 92364077334544) (lf 7748569368537659473990) (lf 103914386186389)) (node (lf 68723839311931) (lf 1008922871206674476) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 936839988334166054) (lf 51133398294557) (lf 51133398294557)) (node (lf 2040049) (lf 8707610881700160389140) (lf 2040049) (lf 2040049))) (node (node (lf 1368103) (lf 131948912148496) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1117024657037197364) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258149) (lf 1099008059235991647) (lf 7047258149) (lf 7047258149)) (node (lf 3309873) (lf 9002758795676143108132) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p34575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100c29d530583ae04f2981c0f509f14c0633c85f68ff320bc3fc52ff807a0f7a97ec1cf0376067297dc0ed09f50b760ef82dca5f30aec5da52f781da13e297ac61f0086190c979c05f25e323043d6c89d0f594bbe094832ca5db178c10387a1116d4bae0aa819ea5d319e403f826ca5cf1b943a752e583a20f1a0fec1e10c2e07f22acc52d0ab14b8e0ee806704b5484e141806708ca484a963c67103ba019c963825b0fe21ec2970c0cd01a2381296fc12b0a714b7636b8374a4270f2c339921325b14b6e0da81bb02754b660ee806d04b54b3e0f092cea5af06d40dd8140a5ab037401883130a161e6492252d3913a1f22968c03503ed4b3e01a81fca59b183c3b187008f9720bc3e552cb807a4892567c62d159d4b262a685ca9193180401588c8a58f019c93c52c58c021d1c34a52c38c0619c40ee806724da0964960c7f10fb54afe367851101b6041416e88010f814af62888104a57701b412c480191e220020fdc1e1007207ea0a1c2b5059626ba09fc13f036e050a95cc0f509f90c7e1dc831ea56f183491252b5809602fc20852b383ba077c85452b186462b3a957c15702a61152956c4b7093e27d20b9c5bd0b9a05cc955c8a1255323e43e652a783aa2dae0958140815315ec5b540a5814a0054054421583c60852952c07508ad2b3e0f18acea54705242b152a1817e122294fc07508b14a76276856ca537181c33a86a0a53320dc453c8a9114d4a5e01980e700454a5609481d5069a0502949c73f029e0d8a948c03b07b5068e36c80f505d106860d081b503454a3e2ff81f2a51b189c02283f8a517087c944c1f1250f0174939c7dd0f5323cc3d446338c66182c8a548c983b220f6187829303e91e5601980a08f27006c050478f82ca16e2319ce850c3240d411b883d0bf218448a6828903e21f7c3ca88c90fb61e3c4568793226e19bc0ec862f0c2a1cdc8a782510d6e2adc34786e30dbe2ab493983cf0c662a9a92fc16524af1574929c7410b7145260198191015145160198953832602a24a8c197014d20f6015925e8f27494c30a914f0bce1e4c1e483cd22624514308914d08b2115c2b2847d229244f43a284670d6a254c3bc89508f27494c74285f90bce18643089035229a115c3c98f29006e494c051479388ea08dc14a81f10fb61f743c78793107a218c92b913d24ff1094235927ea4af495c23e841f22614a160f88693250749843ef52818066064c050527f81961ad425e527d846e07c2929ce8500ea3ca4013807f2166494c0ee8065003e006c30a914f0bf2179430c8611206a453411b867103e21f6c3ef878f0f2a22b43da88c924f244f493d914924fa45141e686cd0bc6187c898842b249949f62f4851524a149ee3a2846d0d2949e6013846b0196025a93bc7670d4549d6118827103e149ce1e5866f0bc549c63a285130de949be27f8104a4db0764017829503e949ae3378690a4d30764187827903e9499e0ea813ca4cb073c09e5263813e05f40c381c0a4c3238c464525f8c3240d292ec30f24b71d1c37a5259846207c292bc47508fa44c430f804307ed4956099832aa4a70a0c13d914d0c2640d2928c56509f5493e35784cea49b11f4206524b81ba0412425c84b11e21f6a924c5e907bd491e28580dd020d4916302831303e9490e0998538a4830f3436680dd09c948fe083923d8fc21f1e46887c68f331f843cc87c7020948ee01b83daa473203448088e483f318340fc5237a46e0a241438e14a46f380c1478e4aa46b01cc04f46978c560914193804d042d1a4e34b85d70d2548ce09b9231826a0702917c66f08c21a52916c67900fe115a3cec5fd0f521eb43c9879d11b6230437985dd0c851fbe2ed8640800f001c00287ee81cf03a407381c0a443200447888d88fcf48843f3522b885611f41ed85e708ad1fbe36782dc8f431e843f747ed8fda211644e8844a45323c442552278f1e20f2912c1e103f5488e41e922191e222e242bc8d310ad1fc647887f0a43f20fc426521d82560702410c7a1104121ce3cc8872a437187c1fb48bb8f2622ea90cc6430bba1bb2908c60b242120fe3c9883ea41b186490652178c32481a90ac84f11c621c2909c44510a61fda3f4c8f30fd1484621883daa41f185429383dea41b10ac1ed48538f3a214a3f9c7e911e61fca905c6190c163bfa904c8f10fcd1fd647187f4a40f07840fe52058c42190a3dec8a511a61ef2353c12d0262008a351c6a70bce1a8a901c127024a008a605c1570ad92b3e02882168e1303ac17447038e1217a43814ac995920d04199833f159d2b265648c0b066a2b72564c33706862b22900c289050e09c478a51ffa0ea0a3c77e51fba0fe0a3c7814c1f8702307a8fbc1cf23e704a40a041f183b207c2171c1e30bde0b8c10c42ef85de47cc8fd904d05e2439a177d1f7060a0bbc180902aa3fb05541b851fb85e60c2480c51f3a3e647de8fb82f9061e405a8fbd03b05ea43728f9d02d21a20bf4896449ba3ee47cc24d91f998ce12dc4f2449b8962126c64851f7a3ee32d44ff84b318d147de24891f5990a12b44f84491894a12a42488a08a3e7129c255849518d547c6024804d038147be15c82cf137d47b60b0856ca3d70d3c094813ea3d300dc1ef51e7806604628f2d1e323ca009c0158ed6a3cb478c70c802f1c01478e014802d0062380a8f0c1cd0781) (ReplayFast.packedGroup 6 0x8a9d4c4e90a714e869d0815b05c94e9e3078700a74b010410353a3a71e133a9d0c1a30ad94e7e4f18c5d058e2d4242dc85b11494e7616d9292a73703ac1725399826614ea9cbc2cd058e2ada9cac5cb25461d3a9c9c81711a94e4698f82a6a71f02fc153538d8e2e0c7a9c5d2a125d24de242fc141027e045490147a38f46217a9c4c56f037a12229c3c34b26f94e1601992348f9b16443e65383825649c29c0c30920cd4dfe10482a2a6fb082415381bf06594d6e0b0935b23d94dee2749242a6f302fc1525377806e4c8a9bad2a30b954dce9018140a437179c2f8870497ff10042454b278fa220da4e5c9cb164e2ffc90d89caa6e30844170802282a305440a98022a6df04ac29d536d82aa0dca9b5c1130279233e3dd88ce8d5b1ab423c53698072481a9b3c64326cb22ec3ee5363906e229c2e7536183864d7438ac38b0e294d7e01c8138a6bb16442e6535b83460dc29acc2871e212f7e46b8832909321244524b2797be0b0c59353578222042c0115355822604fa9a9c4e925bd4aa601b83d8a4370b1c5934bff8f0e2ffa3a8c1b9037e04e238ac73d028e0edc2c881c70b7a227c45088232552235c1b2836302ea05dc3a8874f2436019c33886cf01b6023c34888c50fe220043eb825905ba1c5435588b0a6a317a4174534f852a3c429a6c1b9037e04ea9a5c3ff0bed4d263158214a68f18441eb53458c264b2a9a1c1570add4d063548478a67f18b4207533da5061a5298dc1cf0226066a98bc1610add4bd61fe8486a5ab04ac07c813aa58f4a642e652c3825204f295fc075014d4af630583d68ac31cec2b052bb822604ea951c8d711414a3e3fc87bea51700e495b527b8f361e9293ac1b3116949c61fe853a91bb1cec46e52698b22172a931c0f50db20baa92ec013003a0462922c8d70ea5486e3a786010ea148660199262a3c317f490c490b883e4bd2484c1df257d05ce0e38172920f00ac945490580524af2481c60124e12406302925c91ff180493d48f9857a4c6a47bc5bf262d23ce14192c682870b340a148f183b24b52475c2952585238e33992ba91bb16fc95148d38792486a454c031248922763029268911f0764947483b8bfe49d20f6c1d903d9096e0ee825a84bb077412e425983ba0962224c3cb089117362de85cc87e70f241f943f987920fe2190c3b90641081e0ed8206840b076c10244458796111218ec3b906390d861db836083e707640f941ef83b207ba0fac1d903e90b7e0ef82de876b0ed48f043c1876a0f02271c3cd09c50fd61e483f487ef0f241fb43fb87920fea26fc3cd09bd139e1e684e689c30f3427045638b7e158a23cc5c308f11e8e41d87a2907320ec41c482b907620aa40bc83b102d06ce45481b28fa322a43e848599152216242ec8a910b920be454888e802320bc00847e5905e1f923ddc82f0f751ebe41787ae900f20bc403479b913a1e6a44cc89d1131221e44e888690d3227443447b9913a1ee243ac89d10e91e7e469879e90b7234c42d484991a62122457c8eb115d21f6475887c81cb23e407248d791f223da446c8f91119209647c8824901723e440548b1920222c2445c901111521e6480887890472404411480d92022032468c8d111b9225e4688896910b2344442482d91a220b240ec8d110392256471889490cb238c432484f91c6213a3fec8e30ff91ed647187b4910323cc440486391e6218a40dc8f310351fee47987fa8faf23c43eb478d91e21e32436c8f110d91dd6483877491ab242c3ba48b792061dd245ac9090ee922ce4828774916323fc3ba46d391ae1b4a457c8d50da5178e45985e2915b22c42f147d9915e178a3ebc8ad0bc51efe45b85e28f4b22d42f141b38fae06ca3d1c7d9036503963df80e4808f1e8c023479f8f4a011a008c79f00211e6e3cd80108f2f1e5c00847918f2200423c6c78d00211f360e385bd0b9a228447c87cd028e05d447b873d0e9e227c480882305fe0d8a41ec1d90c0220f299dc03b0a460f7a1b1c3b706c50d961db83648ac316fc2b045318b8214c2299c5c10a6511ee2e1847a88870f2c22144478796111a220c3cb088113961e684e48b9316f42e45339839a172a980c1e526014ac631692b0a5a3078496852d98ce64b6295cc6d9257149b6301926ca5270edc94941f983c207e2946c3c92519492601b9248a66f16b460541f783c207da133c1e504cd09ae0f2826a84d30794134470983ce1c2210bc1e3042d08660f1821884db079413642e583ce0b92174c1e705d10bb60f382ec85cf079c17342eb83ce0baa137c1e504dd4ba60f292e88347079c0d15335806e484234bc1e30d2d483e01d920ea6671824380533181da04623eac7d503654cbe07680e725be4ad23e4c89d0f920412996c6090cbe4cae2f78700a65304ac09d481191d62042993c1cf02754c9696988dea64718441ef532180a218b4208531f817602dc011531d82520caa2e5c5bd0b954ab625592aca6370afc16089e0a60f04ac98353198c0e198a3e9c54d0b164c3c0e388ab02ea20ec3e95317829e1cfc26c85608b9f16f42e753158a9a150c57c53138c56198a194c12906514c4645188e991d623a2987c5bd038e162c2e5530ba6164c3c0b6816f1c014c3e71681691c214c36315865ea617388c703816b1d2d4c2630c92ca9eaf3d5c77585051ebd4c0e36c9302a60f)) (q (ReplayFast.packedGroup 6 0x374726926d0fc64b4ca768106a9df103c75554ed97d6023c4e254df852a0bec1868e7f1d3a463c1758e5706be0d9c11094df1cd1463e18382e906463a2a7ffcfff07e523ce06e85f9004a005c00a8013079a484c47981d9052a08dc0f887db0fc64b4c3d687b900aa463c8dc842718c253ae031808f0201015603484650f1a025c02a8c60a31f2d5c213841f234a4186a6b918e91e7484c06e85e90bce179483b88f320da109c232906108b2115ca6b855d08ea4164296804329d3234c7ffd45909c123ce909906d01ba0f34630894b083e4164206840f08fa11d4295906100d219bc222885510a21f2c00888730082138c7ff81050da223cc815521388d6109463048f388ea0ba4175832306be40ec181904d06ce4054479921320da11f483054e788ca1112a71c32305d1464e20f88d29fc717a42f28025002e004c7f1919323b203742fc80250d9a475c8398f5b03b20a5418994e3115213943f187e10aba4b4c46892470dea240c0b287410b724742a71c31323bf52fc43b4fe39fc63f947bb8e2f1dce477c295840f1f7a14b47ec51df9fb2477c2078c6d083a3ef2a6fc67103e24b0497151df8d9a135c92194df24da1f6c43684e301c6477aa6fc2fd23bf0ba47cd519389ae464c207852b2486539ca7194df23bd539ea6f8f64a9c70374a6f907d29c653963cc926ca9c70bec1749120a9bf037436684e310ee1f2c08282ff06260ba48135193a9be3d0482a9193232a538614a88f0a9bf037429694df083a3b447698e491c261b340ec829509c6513445454df8a5a135c63694dd825614daa6dc5050a063f92a6cc875108a11d424683f507e6116400585dd0aba139aa6bc5e70bca11f420694d58036115a3f5c20505aa1ff43f554d3806652c6a588118a9a308740f854cf8fd21f72a66c56525f5532e1e094c10e51532640087daa98f038c36884e4a98b19d435254c386fe2c62a04c60f2811530641c88eea97f1f2c08254bd8f92237aa5dc5e70be21bfaa5cd209040952de00b801f014552d63388690a967005ca58c01f014152be3b386a4a92b181ca4a525b8a161b3492d54ad8082017aa55c29503e123fe33888fea953157c2235283a5061a42a53c41f28f5528630f94a0a94b01749788640a9471c8c32154a1882e527e35d8640a93b0ab41618bb2a937187c32054998f6248a4222549785761a42a4ac6bf0cb9524e42287a4a92319cc94792d8a91f02243c6546ba8d62302583c991160e0adc58c535fa6be481aa46c5ed0d49522e54e82b7154952262f6869ca90f183c37f85f10d392eb616782bb1759521633a92a4a907183c3b086fea90300c411993d8a8ff032402e547d8be21c02340c6810fad51ee021805ea8f30b9c17285ef28ef007410c547588ea234aa35c04328d5515e021945684df19e403f826ea8e71adc3205471a89a138aa37c02b05fa223aa36d45703e151ae3d6805ea8d319c43eb546785f6223aa32c01307bd518e12081faa8c317b422b545f81b60bfca289325120951462fe82ff28a151761fc85dd09c5516e271945990e6210a9b3c5ff26ce223aa2bd27300bd515693981f0a8a717f438e890aa807036c17d9402a49f11d492754518d9e50c2a27c7db0fc61e349698089020d513643a87e293cf279c2488c6b092e27baa25c62d00a20862a24c031060e500aa23c675253d511630584312521510e3ed87e30fbe48a43dc9261088a025c2518690a883182c99d543f80d250f63f187b9013550ee23e922ca873187c1f954378aca4a7aa1ac069013550ce3cc81f4a8631c7428886f2a85b1854a16542f8daa1bfaa16c52123d150ae33a869ca853182c8f45427a4c21a3aa12c7410d39508e4f182ad1769508608293250de5507e2fd86b70d21507635b89c8a8371b5c17354198c264b3aa0bc37d17a907f601c81fca82b064c95f4349877e0d22a09c7b50fbd50460048058a81f1b54a06c6090e09502e0c991e6a8131b543b08706a80f2954529837f14ad50160398266a807041491e888ea803107c30f93ff80860fe29fec03127ed4fee314840ea7f31b4407184e2a7ef1e640f953f583ea4fce37993f191a21f829f7c6d525f54fb61c883c0a7d707940f182a2a7d300c40f653e78c2a48ea9f2c1b909114f8e3e08104a7c319dc34e46ad816a1ab29efc8730bc54f760ea83c6a7b700ac119860506124f6602f93d7a4e607ca9eac1470e7a0d8a9e9c5790b994f468f882a6a79f1c5c0918320a79b204441353cb8fca1efa9e4d2a30ea53a1e743823d045e40da743ce87046238ea9e3c81711551a9e353853aa52f01cc0f29296a78b1c4419053c3851e0a2477f53c1851e0a247794f2d9e5a0a1c81c53bfa0f60a1c7b15153a77e454c39091dea77f1c74391915486cb051c1c5873d06c947fe8ff8289050e3d72343c6870ea503ce387872881df03cc07781c0952b16342c7857715294ef627485349a0f067c975815304d92a162c6858f0b0e2a123c9c0130f2533660e985af0ba532ee0aa81c097ff02f45ff4a29945232ec6834a29945212dc2518cd8945328a424f8a0ca77702fc24553b9885a092a9c6c12327194ede2168250a76b4e6c17753b380e64ec633b826aa75f0e9c9b6436590460d924f3c493095a12944f34cbb9976124c66d49d38666274a332c6650bca199a9d6c0bb04220a9a9d5c10d022a) (ReplayFast.packedGroup 6 0x21b44a584588cff08dc36680e328e251ba21ec23703b21b341e686310fb61f8443688d10cfe137c21e87d70c423dfc479830905d20c8c7d148f38de61c747ed467f98c2109c7ed463183e20a4413d8fb51f0e13761b382ea80ab17a42f385f90bca484c47980551ef63dcc26e8f6f29ae3dc42328c61084e3dd226ec6cd083e31842328f7108b2115c2ae84751ffa210c43984df0a5a3dd202ad213046e0a540f887db244e19fc7e980551f92115c23e84751ffa3f0202ac237052a07c43ef92610fc61ee43ed922903b20f34034866f08ca015431884dd088d19fe11b829503e21f7445d87df24c21f6c0ec83cd0d9a380c318867f1c2118c633784650fae1a443188c609c23135c7dc840f1c17490c1744e038d9a08dc14a81f10fc61eb43ed886d244e116422b855d08ea139426f800b0a56103c8c9947f084e3eea479c5e70bf2179447987db1c0608dca554e03a4263dec7b98f690d9a038c7018f7108b2115c23e855d08ea3dbca63861f083e010c437883f07ed380e034866f08ca318420f8f6f081a103c23a852b088a485427148f38bce17941e6886d11e63dec7b486cd03be038ca6384e30aba14ac22c840f1ee23dbc03480430f1923ce43685e70bf20f340ec8237052a07c43f187b911e63e7c07194c700aa157422c8fc891e70a542fc823703e21f7445d81d92452484c2f383cd0d9a23cc17e8f931c063e3c33fc61f083e1f5c630867f0c81380e2f2840d29ae11d47c88e0180d219bca7348f38d9a0a5411b81f10fc223443f187b903b21bcc38e88f31f2d252e2ae84de91e721b41e680e3298e01542ae84591f851a0e2f485e70bf20f347188e191c66380414a86cd0d0649b43ed87e30fc21fc443687b911a21bd448087410e8a388c71687a11c3e531c2ae84590b72389c0b2806908ca026a3d0c2eb06be0d9ca5e8e1c8d0707642f485f905fa0c3c1848e1f1c46388417482eb06460d7c1b38e1b1c3a188431ac671251e52f21f5c5e90bce17e42f28025002e005400980dd11e61b343d086351c96380c7f88e3d07d621dc43687f911b21a0c17f8e3905d61e3e1af8367297a38da341c6cd286239121f5c3cd09c61394295855d081e116471f8e410c3e01a4337846518c2252c1f5927a8c6b1b3406e83cd03b20c4c70b8e150c6a138c272852b0aba103c22c8e091c16187c337855f0bc6384446887c70dea491c3a0878e8c6b0c4c0ec887710e621b43f288d9111e22a437a86f30c6a1a0c2f14e17862607643668e1710ee21b43e587e511b2491c44788a90de618ec0498c609c2f385c36680dd09c614ac2078ea90a5a3b1a70bc313128f1b3406e926d0fb61f8c3f0886d25a6234427292470dea50c4481855d02ca1d042dc8ec28f431b3406e85e90bce17e42f283cd1c2e1e844a381d9062608dc0f987db0fc61f8443692d30f7223442728905248e1bd42ae816502d61d0422c85b923a6467c14a8054928f1b3406e85e70bf217941e689471fd2077c17f8f0b25a621d448292472892107c0218c6101121e6a7f4d2130bce179480f8fe910de21c441f884f1fe6119480e845708fa11d480d8ffd8c3e107c02183f69fe7484c80f85e518c2107c80d840d29ae11d480e80690cde11127f4c4e309ca14ac2ae840f08b2406c976901c9e17237c366943124961f04436905a928f1b3406e902905fe251c46f93f6928f0374969890520e91e862fc85e51e161e8410d823f0456251c81c94cf1ff9251e36680dd0bd2179c2fc85e51fe24d44175822b047e251c7f44ff18622496c0b488df25a6491a7f4c3cd1fd21fdc43a84e309ca14ac2ae840f08b23fc27f4cfe906463a1a4a3c41f00863184232894708b2115c2ae847509ca51644694947a0620c8c7f947a18bca17e478586cd01ba17a42f383cd28060c4418582e905d61e8442388771186138c272852b0aba103c22c8ff10c3e107c02183f70c82251c63084370f7e19fc82f4ff186be40bc81e9057209e0c8c1b384651fe2401c4a58621050652423d0c35f06321fe43d093a51fd20c8c81c902d297a0d9c8014fe986be3ff4a5e8fef06ce3fa2a5ec67105064b8aa24c4e30a56103c829540381ba52f42f285f91e161b3406e85e727ef50c48ef905b8d9a037427184e50a561574207845920ea416c82992ed88ca107c6304f0b81ba0c4c11b93f69c2f1b3406e83cd1e164bb4a01823703e61f6c3f187e110da4b4c46884e5120a491c37a855d02ca1d042c28e16a8070f3436692ed28065122a67c323042d512636680dd10ee138c295840f1dee107c5f15403879a1b3497680dd0f96241477e53a58c424e92976c31306220c2c17482eb1e023bd4779831906460d9c7768eef03b6188411580410ce24bb2785cf0b05fe0c4c7784f0b847a1b3406e81050f821f0c3e3886d0f521f84271888f0a56103ca538ef69c2f16e47ac48f38bd217e4012801711e63c0c70b82371e16500c79050cf8c3e107c3214f0b81ba3c0c11b94491e5e3d9c78593f6a143109435a86409e1708dc18682e905d63cf418c832306ce3c2c78b8621008209f410394cf03e123ce06e85e90bf2009400b83cd11e641fc76a81d9046e51248aa94ed224653c418682e905d645ec18c832306ce428486786210082019c10387918fd21e42a78d3f720fd53b611b8025280523ce2f485f9004a005c4798e4d29be))) (q (q (ReplayFast.packedGroup 6 0x21c4427844708be390c2158e170ae206ec0ab8fbe9f9700f47318015004a0fac1eb8ec31f863904034850b0d9a0374209816502d238f43b38f570b7216ec71b855d0b8a19cc272886f10e22204427844708be390c2188e171c9239147e3c71d0aa53f0e28586cd01ba19d422c855d09ca21dc3e58fb9295e38f204ac0cd012a13040b28fbb8b8a16ea7dcc31102d2491a761c03d1cc6142c1f583d7002a135c723816b1d863eec7dc84590ada4cdc0dd8a6f08d2390c2158e171f7f14dc5404fb99c8e135c7dc4fbb9c8e135c33a8fb99c823e8e2b48edb8abe118c64d4ec39c8e135c76186a50cea39042b4855f19353b0e23484631c86390433a8457098e1a72731c50b0d9a03741f5802503b20c4c3028ec31db6491c3e087c725a621b43f088df09ca22a437a827b0e821a9433b86751cc6157c72f4edb9d86142c36683eb02d63b6c7ab8e631ee309ec4784f578cee1a9276dc605062607643a086f511c21f94454809317d53b0e0ec80251db63b0a76fc6770d413b6e30283130a161b3406e8eda9d8f3b1c2828ec89d9b09ec76686771cd13b1e7638ed3007a393431880dd07d60f5c2098025002a3d5c2158eab0c3e17fc1188edf050e1f6c0f84edf9d923aac29684d71ee23b7a7c3c5ff03ea07c417d83070436088473f8e8b1cae0c8c8c785ef042d3dc6913886d07e6138423a84371e163ac27abc5ff01ba3af47ab8ebd0cea3ac422f8f709eaf3d5c7bf8e9d1ee211a4a578ece9eff0c340b4923f03e93dc675e80cd13ed3d5e148827b1d9a1a9474e8e691d9e09b40b58469074e29ba785c67508ad3b3614886a50ece3a72763c63101ba0fac1eb8413002a004c26b8431085a3b2475e8eab0a0a14b476f845f1d6219d422b845908ea4eec2ae8fff0c36189c72b8215193f196494d463187d60f5c01e802509ae18c4218842d193e3b547648ebd1d5614144a34c9f81ba135c366850b193e07641898ecd1d8e3aa429684e310ee1f2c3f292471152024c76f4ecd8626142c06e94e4993f135c7258e451c8638fc4a3c46b0a5a3b7a318c0dd07d60f5c209803d004a005431886cd0a16251c7248e4b0bfa3fc471e8ecd10de21b445d88d9193e11ac721842b1c7e391430f871d1dcb1bb4770c6850c79327e01e8e4b1c920fac1eb84d7193e1ad4721842b1c2e3b7e29a8c98993f00f472485fd0826327c362842b1c7e391430f871d0c793b3601e8e4b1c921b341f583d709c6139470b855d1c8611ac35a8c9f1d9a3b663af87850b653b367258e470e8a1de46504e17807a10ac71f852d1c89251e28586cd01ba0c4c30289471da249b43ed87e30fc221b496988d109ca491c48186f50aba05949298eca928f1814189850b0d9a03744a38e171d9a3b6476dc7db0fc61f8443692d311a21394923925f0de93b660ec8ec3850e22a270bc31303b2142c36680dd02d6491c3e087c710da1f8427288a90aba157c13d8eaf1cce384633c8458928f1814189850b128d18c61f583d71daa3b4c3188ebd08d638447644e15a6ca07c2708ced31daa3af435a85050d8a327a318c03d1c9a07642fd80dd0826009400b801508563aac764861f0a5a141431883f308ea3844a6f94e49c230f3436385f109c6115c4398eb10cde178a318c5fb01ba211c42187e510e649b427186c729bd0fae01b803d0076009400b80150026185430883d307aa182c02a83eb0a0a142c3188ec89c0711ac35a86908c63004c00a8017004a0fac28584d70c623d5a4a5d4c905bd18c60098015002e00941f585050a1641dc0098015002e00941f586310a1614148ed46318026005400b802507d6141428591d9046e17e414a81f10fb61f8c91387ad0f7218c2479c46b0196027233fc66f08ca380492786908c63142c28285e70c62115c23a8ffd019219fc07e80590012025233fc0c920c21b14a0e4631a34a032421ec06908ca025a1f5c3eb29b63f621f5c3eb1c6610e62818e2a87d717a42f385f90bca0fac21c8631087a3dec7e48237052a115c0f884750fb61f8c91388691ffa3f0423e927f1fa510f62f385f90bca10f433f85031f851a562d985bb0d07055c2b8467f88b2115c11b829503e21f6c91384751ffa157443685030d9a19fc273852b081e3eea33fc237052a07c43ed922708ea3ff4281800d1f7608dc14a81f10fc61ee493c847d1f9518c67f38f791f8e1b3411b863108b2115c3ed87e30aba11d4913886d0f5a3ff47df840f08fa14ac7e884e7084a032c005805c887310e47f385031fb518c611b863128de3e7221cc4391ef610f62818f74887311943378069046e0a540f887db0fc61f7c91487b924c23804223927901361a4434a84750aba15f40b286af0e82133c2dc8fcc87d73bac2818ee480ab17a42f385f90bca009400b801500260f3426b8fe307d61a0c02a8ee91dae3bac0ec86cd08721f6c3f087f1244e21b446889011dba0a2421e8ee10cde1f5c30f8edf081e14ac33f8edb11e63b6496c924306be0bb2479c5e9002e0d9c92182ec887b116422b855d08ea137c7fe852b081e3b7a21cc2370bd217e441e946f03e23b7476d827d09ba3b6202ac5e90bce17e42f283cd00aa3f9c7bc86cd03b208dc21e8fbf083e010c63084390f4e1f6c02e809103e110e630f92270fae3ff421c847508ae3f1a21ec2370d9a103c295867f1f3a18c421e87db1f8e) (ReplayFast.packedGroup 6 0x3b4c745821b0e6a4c4c466409b804a00ec71980dd007a393404a84ff07863b543018ed91d3a026c7588017002a1fc4436866705f639fc3cc84590aba13943638f7e8f3317c433c82eb1cd20d7ca5e4667804a00ec71980dd007a393404a84ff0786539476a43c381363ac401e8e4d007638cc06e809509fe0fac0128017002a135c33a84590aba0f0c3f8886d09ca531c2ef85d90d8e39fc76c8e9d1f7e3f4473483e7a5c60d7c17543c3812a005404d8eb10cea11642ae803d1c9a076401d8e3301ba0f4427f83eb004a005c00983cd09ae1f6c1e182fb061a0c1c73f8e9d1d163f447df8f871fc639a476985d70bb2019c27288770ff200449718fe906be0b9435e866706a219721e1c7c124dd026e01d8e3301ba00f4726809507a213fc1f58025002e004c1f38ed50136041c76783c31d923b4c3cc93e28f631cd4331479980d2076406e83cd10da1e347f487990bb23aaa3ccc0dd020e3b3c7669432820f01a406e816b08c6157c08387c1245221b422385df09c90f0e06e8ecd0f323e1a04dc3e71daa01a401e8e4d03b200ec71980dd012a0f441f58025002e005400983cd05f60c341838e7f1d3a3a2c7e8809b08c6117c7678ebd0ece398c7348673064a3b4c2ff8f870fb61fc4971835f05d60b9436383231d86395a192c6bf0d3a17b439a94948137005401e8e4d007638cc17d8e7f061a3a747e883071d160f9c76a806903b2037404a83d109fe0fac01280170026026c7c38fe31da6175c2ec83c30f620c9476443c38026005c01283eb012a0f4401d8e33007a39341f38ed5002a0bec73f830d1d3a3f440ec83071d16026c7f185d90bae3e1c769806901ba13fc1e680971d920f0c42a8851002221cc7f48eab89c614ac29694ee878701a422284750786033475e43c38d7e133a192c3cd245221b43c6844509c63fa423a852d081a3aaa04dc0690fb61f8c3f892290f72026c0b2816b1d9e1d9c7318e690ce64b8c4718445088e0d7c14c84750aba0b941d6816301820c941e181c09fc70c1c7458f8703e23b4c10d86bd0ccd233610e8e5687cf00ec719803d1c9a02541e884ff07d6009400b8013052a180c76488cd07ce49b2466c4650fb61f7c7f1922924c219fc75e43e7852a01a4232860301ba0c1c745866f03b20f347c381f11da6086c33386af0d22231446692290f1a221c70084751fd2198c20687191d560f9c2ac4fe98c5618a472b80451d55199e39a86669fc701a433794429eff0bac1af83671efd3f4614a827b1daa39a47e5c6771db53e8e314840c9eff52f47344ed985223dfa70bce17020d3b0e33987f10f1a1f5c10188e29c5b48fc9364e1789ca380e43687c0984f102c71f46358c020bfc71c82eb06be0d9c71b81dd0c692ef623a847713ef103471f463186be0d9c71c82ff05bd10e62078e2484af21d44024095807618c471983eb07ae00f401d8e190c0a0254718843904ae38ba4a3d45909bd22761918370887300ec04a8e3107d60f5c26b8431085a38ac7148e250a06251a12bc03d0076386414a8413004a1adc11881f10fbe1f7493088bb0c82176c30f8e031c4a10ac7144095807610e4366803d0076386430283eb07ae009400b80150026135c04a8e1d04f6019c44e8e1713ee157476184571c5a4de476c8bbd295e095c8f68c269c5b005401d8e1d1d86115c1f583d7007a38642098025295e38b42348e29085610c423f8e251c5e38ac41d852d29b21f8a76cc03b1c3a00f470c802500264de476c87db03e220ec10d821d1c5e4d2470d4ed9807600f470c81d900260f343f8886d0fae0964a6384df0c360a6c70f8e1b042a086419193b71d8f38942968e2a9d87005401d83eb07ae27dc2ae803d1c32076401283cd1c4e19cc761845f1c5210ac2188e251c5e187c9e5883a9d8719cc033827b088e21543fc87bb0fca096404b82b303e127de22c8e271d8e1d9c34e85b3099638a4066845f13ed385e033827b0cd217b42f886751c4e385c76c8e270d9a18140ec84d70aba15c40b08fa30fb63b0c0fa4fa3879a48a443687d70892137c23a83ed0a5610447124ed99c5a1d9c76c86a29d870bac17e8e1e9c2f135c2b98fa2913b00f401d8e191c3a09ec30280251c460c3c44e87db0fc21fc446886f50e821a94334867525c6389c1c58e16812b00f401d8e190c0a0fac1eb8025002a135c33b8ec31c4e115c22c855d012a21dc3f28fbf1c463f0e187829103e93efe33b8e6323da09b204ac6770d9a1394a63800d1c3e02547118edb86ce09b204ac4750cee1814209830f052207d43f187e10f7221a446886f50e821d2434e8e2d0d5e131c04a8e289d8719dc366803d0076386430283eb07ae00dc0128ec302ca3b6c711930b061e0a440fa87e111a21bd43a083970d3a16ec26587891c5203344ed4edb886a135c73185691d8f3b6c7164ec38cee0f5c01d80151c2e388c7ab8e6304da38b41d3846314dd385e034803d007638643028025061e0a4470b81f508be1f8471488d108621bcc717871d1c55398e3b38f569c2f18141878291287a07d2318c3eb07ae00f4012801501ba18c476386cd0a16398c7618fc31c823efc71e83111f721f0443684e31c2e390c22f8bea9f7f3f2c01e8e63002a00941f583d71d863f0c72087671eae38dc3398fbf0b661e143514fbf807a3904034850b0d9a037426b855d09ca)) (q (ReplayFast.packedGroup 6 0x5409080891c420c240fa87e111a203843794089802a00ec0238121029e026c30286cd012a0f4427f83eb004a005c00981b303e21f6c3f087dd0fe221b446888bb09c614ac715852d1c4a103c2f7861b0c5202247178e310e3a18fc37682018d5e50920d9c21b0402533c0d942018bde0ba419181b3843a386a0a7c09b0c0a076402386cd012a0f441f5803b004a005c00a8013079a135c07180dd1c3e04840a787db03ea07c418783091c46388429481b31c6208042f7861b0f420bac3fa8367115a19c470e420184361ec47178221299e386a0d9c21b1cc6387441d821d1c5e386c31594ce829f005401d804701ba038c70f800d013618140ec86cd012a0f4400b8013079a135c3f8922910da053c1878e23036638c43d085ef04021164713866f08ca380422387d708ea136c2068e250a6a0f9463142018d9a0f4427f803b0026157426f852b081e3b1a0d9c0dd0076026c04a8047029e0c3c71184d703661d9c29441b387d61a920b3c3230431053e00a801700760fac1e886cd01ba038c70f87f10c0a009409081f50fc2234427f86050de61c6437a874102421a947188e2b0e3a38bc04485ef163a2c6c32e846508d615447138e291646132422b4121852209ec7118edb1c3903863908e2a811324043d08e22808f026c366809507a213fc1f5803d0076009400b8013079a19a42f685f101c2011c007800d01c6037470f8e191c4e181404487db0fc21fc491487d711a238ac09086f50de61d0438c871d0e4238bc7108663048a386c3138e25081a11d470084451c62117c1928e2882430c3c1758e2306be0d9c70e827b25c5022630285f101120c3c18482eb05d2388c71083670646387470d827b29a1011e04a809b01c217c433486cd07a213fc01e803b004a005c00983cd008e386471381d90c0a01a409087db01121e64187830905d60ba47118e2106be0d9c1918e1d1c3609ec97181f129221fdc100879a824317b433483cd10da1f5c3c684e30a560fc421c4089a4da07d4718827b0cee3872023c095013617b436684ff004a011c17f808923be02ca044c09b050e23c2023c14f02421814189803d008e022407085ed0cd21b341e884ff07d6009400983cd10ee23843df84e30de614ac38c840f02ce187c1f883ed07d206cc45481f304f6086c3318ed10cee39920d9c5ed0fb6513c3c68c5f00d2121475794951d59059e1e880130bda14ac2078ea90cee3dc472e414f804a048427f8313297d048601e8047011203842f686690d9a0f4427f83eb0076009400b8013079a392c7208e390cee01a471b80b310ee21bc43888750f961fe40088881109e3ee471e81211c8e3914333814f0f4a059c71d830b0209059e2f8866905d60ba41af832304ba080c71a414f9c8a1d9c27f85fd1c92053c2ae810502021b9c0b285570b8a16da0a7c5ed0cd211245de8e43064a04fa090c06908c652a2059c3d109fe00f400984e30cce3912044c1d903ba392c33b8e36808f03842f885ed07a200f401280170026135c3008ff1008e02240ec8e411c6e38e471e846506ce0bb472292430cce2532044c6010cd21b341e680b301121f5a059c047004a18047f885f1007a005c3ed80b11c6e38e426e8e3c81630a544544089808e00943008ff101c217b436683d109fe00f400983cd10da1394271852b081e02c4044878d07e238fc18994e4811301a47208e711d1e397c74f83131c5a0d9c1f48089184502c62df9229076e4a4c39f814f105220bc058878d00d239042b1831302d638b2058c12107e238fc74f83131c5a38040b380b30365011e01286011fe219a436684ff079a077414180b1008e1f5a058c28300ce077401286010be219a436683d109fe00f400b80130fb622a40588e38808f019c0ee87f125c6011c12c40e18be219a436683d109fe00f401d8025002e004c33a86790e26038470c8e4b1c6e0374300828303ba019c058c8cd07cd011e1e6886d0f1a139427181210162080c1f89293104a011a070c71305b2004c00b8025007600f41f584ff07a20f0c33c86750cd21b341e681d90c0a0eec73480dd01c21f6c3f08d0f1a1a38c470e87f10fae234414a890111d64b8c37a86f30d561cf438688b70eeb20941b147138076395c1dd80e301ba387a1ddc4ff0c0a004c00b8025007600f41f583d107861b3433a86791cd21f8446886f503b219a41e687db0fae21b42f684e509c616fc295873b081e3aac1dd8e5d0a5a39821ddc71303b2019c475878d07761aac09080b104060fc43cf87749d57399c754806707e21e32734d26d03ea09ec7334e578026005c012803b007a0fac27f83d1078619e433a85ed0cd21b341e68e191c9638dc71c80dd0c020a0c0ee8067119a096414c8e450cce138c43b8873100e00442f182dd04060c6410c8e348ccf14ac2968666919b17b433483cd0fee1fd443a879b115a138c29583f10ccd0f0e1e187998f320bf417f8e188f33387c1898e38878719e433a85f10bda1b341e682eb05d20d7c1e18e191c9638dc06e830b03ba019ca5e8e3b0fee0c8c43a879b1c6a138c022852b0ccf103c71f43c38cf219d42f6866903b20c4c30283091c6238747108295297a0c8c3f887f51c361f6c45681f10c42086c3d88e2e813702541e883eb007a00ec0128017002638cc72683c31daa0a54301809b0fb649b40f88f87060e) (q (ReplayFast.packedGroup 6 0x17295dc355169d4a4e38f91daa51f0b3c4d4527f831a029293ec2bb162549be58f8b850dca2e0a92fd25f05760ae44cb525f96120b3c4c7519f832e029254ed19f1539496e2a886358c6a173a92cc209065902561048094a4a71ee421e409d859a258204cc7110e55000e04e80030131492e16182bf15b52dee2508b7a8597492c4cb82cb12e5492e16682cf1549491e98885cea47f0b3c4d5521587222e7a909c2b716214836372834122592cfe906839106f22cfa906cb37070a2d4a8f3c19329a5469637586e91741467e15d8972a327464c146828b1e01464e77a828f209507de01c81f69cbb036c72e4e9f80563a7a716c02f1c59463e01794e4a173079c9b848538c02214a1ddc22f077542862fd90a0a0c30c4492d4ed9805e3b62479c02711e502262fd8088a0bf0c1ca404fe3a7864efa3e6c3850f99242617f8908921b3f8c4864d0d8bfe343282dc02f295502c60ec80b09f7300b47dc504f81764f42818c5bd2591083e28b9408825f04bc10747a380561e8a04ac129012940be1c593d49fe7071c9ae48e383ba238a454c1d911513fc628f93ee97ff131c5ff4fe9850a09c485c4fe385660ab448d491f923e0aac158891a923f247c1548926921b2434154890e9fa30eac7dfc3b302aa0dd27c3c037257d3a1e35b8ab487d3142c1f4423b9d0e08b411d8e489eff159422c4f718072065408c4edb81ce046276ac60b247502ce2a680b29d9f16ac7674ed18e220c7a42dc07300de0a9223dc5cd10b611ea767c4e918153b3600f8017031e0282764c1d30ba527d60e792ba893b06ec0db819a8933012c0e04491892212644fe849d19211266259849913e93b1e76384b3096212944ff4ec79d8e289c25389fc9d8f12d42548cb4841f083c1964ec384723a1a707cec301a203347074ec39d6a03247a54eb1858e0b3c5a04eaf9d5e0bec189910a9d5f3f4c17e8f929d573aac17e82fb1f813aae7c7831321e93aa6754912106263e6a754c2fd05f63f9274fc21f28aa016273ec54701e539a644a8870862f0b6c18b4e658cf201fc2d684589cc301cc1364e5f838e05d21f4c03106260fa272ec6cf05b92bd60c8938495e72bcc2a38af49caf1b5ca714e418dae1c02718d3df09c538ae0ec88a92582238a422cffd108a1f8a713c02928f5389607581189c4318548f44e1da47a309a70dc1910f29386612093089a1b08dc0f94ceba7e207ca65bc7a90f85309e0188104984708dca374bbd80e6028a53bc5f10bd21a92538c07304d529b60c891e693ef1ebc423494d80824f62483c611247523fe2ff8231293d23ae30c92ce919b07742fd9468916f0ba41ba48ad84364c2243ac21b244919f633e863c90a71d14376482f8dd233aa414c29b0fd520960208906900f1f94402c02f0bfe0a1c92c47f78c324bfa3fac039242d1efe23b86aa8f6348a470047a58c42010411582048f4717fc93e47a18bfe07c23cdc67704d91e5e3b287068f1f29dc2bd8cb68e7f29b42bd8c8688f31e8c23c471380764c8a386c0eb05d51b9e913886d09c613842ee843707e51aae022862707ed0fa636683e9248d199e43987968c6b4c4439546318cde11842af84408c2f1794a4645e38c224cea2b1c03d240d137614188fe89b71d0438044458dae0baa21cc03d24190fbe30b92ce87db0d9c1d443e9a64a1bd21f3c46302d629c21f2c1cd0e7615e41e1c39127da2f7c3a743bb804e032414382eda8aa018a12ec29b0409080e07684f683b70c4c0f941218c264da2083c051267d02ce2de85890dc64b2404dd3110e5102561a7832c811308f4a394047811200f401d8e19013602540238107061638ec1888e3d0f32037436684ff07d6005426b85290166390422c855d0b5616a427288770ff204843c786a51c95053e19182e305d104861e283ac816700f401d8e19020e0c2c71d83111c7a1e6406e86cd07a20fac012801700260f3403480b310ee21c44398807109e52bc72586010cde380409081db03ba38d471b83230c620b92090c475002204842f140b3807a00ec70c8107062238f406e86cd07d6005c1e680b30bde186c31a94af1c95041e01e803b1c32037436683d109fe005400981071c96053c43a885309ca138c2ae852b08b239047228e010a5a11d4613414f807a00ec70c80dd0d9a13fc01288df1c8a06cc72491df09c602cc29686291c7d048630d83ef13ed041e01e803b1c32037436684ff004a00540838e4108b215748ef84e4820f048446f803d0076386406e86cd09fe00940838e471c8a053c71e8fb90f8221b427180b30a5a38fc3148e49036717f4a18414f87d652ba090c03d0076386406e86cd09fe0fac01292d310ea3ee492384e51c7a05940b5855d1c8e1d9c34e87850b6d022604d8095029e0224090831309fe0094a724121824200940a7809b0c0a025427f80891db20c4c02386cd07d600540d986050fc6237c37a87410d4a39a476d8e9a836713fc3e44121804a053c04d80950112011c1f5803b002a23c414a827b0c0a13fc76c83130d9a135c29487c90fc6201446f86f50e82048435282df1cd20d7c13641219cda39f47318e5881c301141024089829e026c30286cd012a0f4427f803d0076009400980890f320a1c0fa87db0fc221b446884e30de614ac715852d0e3a38949fd8e2e8113026c30280470d9a025427f803b004a) (ReplayFast.packedGroup 6 0x4a22623cc4726e2109420b8ea4a6e33b1420c918c988f3ad48c0841f236930fe9b886bb0d72475a2bfc57f18ad296e1bc838f0722296a61ec60305d9303e1a08c0e8a83311c2a085490a8630ba546c545151930ee61f8c3b1886125461e4c3b893e12ac61d52ab838e4aaa906c5990b0a32b2593c391241905c60e2838f2a162c9c0b8550d80e201bc0e054f9807614741ef50c380961032733c2db2719392e725827105124334861841f1ccd4f0657f854515f53fa603d81c08a8330dc2a08c4c988f3154618854f188d2ed67f4904104e6402a4dfd3c1137e0b0c5da53c1855a0aac4f14f2d98b20b0c5134ee985120a1c7744b03a7823cb20b9c58f02e528ce2d594f8813b027451942c185822c0aa57ce51045e3fd284ed09d047a52ba9bad3751335542e0e2838f07814f669ec8b40a973078c0f08248a8671624a5c4a3b868250ca1beca3b146e0df458b4a3b871e0de451d55098b1a2dbaa83c58f16dd2c4e5898b5089d713ac29c55058a2a4b7aa80c1c72a01540e988872caa030e742c888a18dca22842e5528780564a1c3d154ff94960e5c5cf54fd8dc61ca2a7dc39d147953e62768c0aa9ef082c029525f8666497a098c5390a6a04c420654f583ce1b642fb54f386822a7aa78c31120ed53be17f90228b0f161c5b754aba9562e642a28b8ca95715442a48b88a13b52aca574ff79fee08c410e909ca9db1b5438254e78a8e173c451881111d24f3c1138098a9cb13ac96f52ed8eca1c0a761d2ed173908ee761823aa9bf2ea415689d4962726a415b8b12a9b70d3c10c53d996160adc4cc4b0f961e2692864d0c927b15276a4e82ad17612e8e5d182ad138553662c68b42a9a703040e045c98dca1722a68c1c712c5532630c8250a88704ac4fa48e7839a0e3ca21480b85b61c4418a880b11ce1c9aa5fc5870b122dca2e4c5c91143228c45088e911ae1ca43b592e6a97b01dc13550cb991231cc3748be8a1930a248645007a196401a375c6eb13954326864827120d5432e1388289219552e61c89298a95f39141188ec49cab08c410e8e54a9531c7c8da549fa93e52a2a55c22f20e552a6834821d2131527e11882271fe9480611e8225045e3fea82cd20120b152764ef948b855626ea9efc5ad26854dd65a182b716192c3e5a682b7161d26be26686c4931f0cc412842a9a6ea4f7c4c782bd055226ba4c7c9970562263a9efd37512e625d4155897ca6eb4dd415f82c905662c229bad48b05860ab455d4753a6ea1d4a9e4c6e5279114c609185308d0f0e6434353c98b223fcc1ce93c88d0f1b943434a33a7be28caa48c4d129193dbe25b8f6ea02b405413a8f02a7bf292c15f896c9edf127c4ce42c1a5da0b049ef4ea99d523dbca3f907ca91b3abc8368f7305fe407aa40c043280239364fb805c888f111c7264b0396060afc5164f0da9023bcc1388f0ca9030a1c13a9002a8ff0bfc1899026a8e70abc16389bea7271df435143b987721c5c9c993cea8e316242e5546f850a0a2c77e54698ef61a8aa2ac6370aa246d2a27d44f047a08c4721544fa0d208bc75c5449871a4b22a21c58f258f4b1c1da4f6f9d523dda755ceab1edd497e1c792c8a4274e5c92f89a724262d3a530c39914c14f5e9eb8058a87b187c9b34b85970a16345b35245a48a20ca176c02b05d950ce1c79298a8630374271432d80561e8c20f8043250d04ce099832ca84f1f940f85425a9721f6aa09c2cf13351ef6a1387de81a71ef406940e18c4e0382a05c1cf01490da607883688ff71fec3ee81f0a5c7071495ac39707812c4644688329297504c0f847998d9e252a223c1e90f3238cc17d8e7e82f7212c223417982f206940bd47cf8dca1f3c3e888e911fa4b9c3a9876b16214a8e01881f08d0f16447f992a30d0d4aae2c88ff3255605ea588c6b70e4d027658882c101392c464af82c714612a769258a9d156a269c1598b10859723e416592e297fb1464a054befa6424ad415049c997de27242508bfca83b273c19b89c2a8130b1416389daa8070b1416389e2a7c72f141568a2ca7bf262c1638b02a72f4e5c16282c7055e26ba71ac04d042d088e11c82231c6941669ef93e29edf41647b782ff20354e969d282c5058e27529e8c0750145492e9e882c7055e0b044ba48f9a49623e416282c712f93116835828f1df130fe61f8c59092631129fbc16106e94fbe0288214a64b38d41138e48a0af01349925007a0ea09dc8064e4b9c96415c13b9011083e401a9f1d01304ea3c023f3c23d0c421e943f386409c97392c13b8e36a7bf0a3c13b8eee9c9b1e647264a0b9416289c24989fea7b341ac13b900a8e570f04a60872a81371b9404d85ce905f1b9441753d58e2202ca9e8d3d113120aa44de53d1855a0afc55e436986d20baa9dfc2c313914e964f882c318694e5ea4e89e1055626f2925d24b11f226229b8d1b50d6e46da9b1c60b04a14d7637287289fef41cc1138ff6a6a341b4179901e8a6714cc59a833316a14cfe166899e953b2a7415a82cd131d4ce61aa83590cc91fce3f98204a64b0c9c10b52c9839a4b22053c0710306029a82bd07b20ae392a991d36f1691212642485cea617489c1fc52ff86d609b282bc41f20ad14ce19b834116550f8e1f18532a5db4e5c4d452e3956a2d3c16489a6a5b326441678b18a5334ce494c83b4a5934d8c1da52c1a5e2))))) (q (q (q (ReplayFast.packedGroup 6 0x55b62e185bf0b8216f46568c8f19464a442e983fd036e14daab1c51d2ac647b4aaf85bf0b7a32b43c28caeaac755946f98dff2abe00ec2de956307b6182c6fe86b5084231a43c28c66aac714746ff956b10de558aab5c4132abe170c2e085bd107e218c25c86b51bfa10b469495699b8e559e02183f4aacb37e4aaf803b0b7e1704308867525220f7c20984ff0a3a37ac10084df298e1b1c6ce81e70bee55948f69562aacb16fc2e084531946101c29a556389fe558c6f542018b8616fc2de886f10e2218c44a84b90402166aab1c5bf0b82138426f94c701aa1b1c1758d9caac32ffc011555faac2557c6ea556188ba116cab0555faac6557c6a3556388d611a4ab0cdff0bc637e2aafc0750f2a064c0be8df908ce37fc38994470a3a15b2aaec86511794afe0c892beaab700cca0a5559898221943ef425b884637ca035c7f100d6096c0a5878caaaf1b4416e5555804e0172aa8c7db2aa1554e42392270fca554645c87a30d12526a90bc03d242d553e0fc954d8c1a4da4123813ea58f1d1c300868e98bf12dc2518bec9763073496349e79762279c63384a118bd384603f8e10aa930144aa453e5a7ca174a80ac1d70ba53c5e80a828704e23c5aaa5d1f104315526316840caa8f18447ab55459d52106c755554396c62c6c3728b60aa8317b42f38662a197432c3758be30dca31c29fac60527e954fe15182a50176085a375c6e30dd554f630883daa18714549a347fb9f4618a48618051054d0b4e3fd82d2aa77091c0fc55398c56085aa9bc2452625045e39992ec821f043c08b931eaa6b181c32e540987fa49c49dfc1bf09154e961fe8432a1af0ff49dd4bad839612dc2e74adba1ae453c17e903480c7146c1ef406180c600040304abd8c160f7215cc2b9157a262415b8ada936f2eb44db4bd397a619925d4d2db033527565d489d4957718641ee42b995760b3c15c897495772aec15d897ca5b3041c1534eb18222042c98f81c102a64d5a625c34f23ed03fe01881f3247a03fa60fd2d916492f4e124862b0cb9276e4ed8c4b059e0b0c5c049dba77e276a59dd3a513323ac45af4a2d945a0b0c5ce4b1f983e2f4c58f837916752f4e1c6837b17a5307e5a38c1f17b14efe50982c5133d312e5a3940918952fa65f48b1b16820e445b14be9a77e2f5c1ca8be8a77f0e341cd8c3887c71c3c2a483e293874efc5ee82c713854efe16293bea9131794a4454c393222c941668a9e962f2c5ca618b288eeb00ec1ec41a5834e06943ba54c1906a20c4408882329820c7aa97c5b10ed1042606482872a5e0162081c109000a040aa92c22f20b5507e02186b70bf608f430f841f29494fbe3378289283d4336308869c94bb162c2ba8a5c87d318141f450618c024182686c02b1a19416e301905aa0f718b49f74af9874e47f223cc5c308f11f2606e87c8864b181c1924ae995f22ba23c7c78f19613d16a92828185023d127b1d07b219a3d8a140c29705020a4c7774f459e8a3bd413e8f0e9e8b0a547a255338c0e1a827fcc1bb0ad9391e7238ff9046e087c84f55318a2a1fda9a7c5ff05d94c96992827d269d4c9677c8283201548065528ab706762a827a2c283052e4012729c46b08ba3d12723ce531c8e08847654ff9a0f208ac7fc4e55a4023954992552fa4e607b2a96c345067a2caaa95c02b00b649cc0fa55298d9e1bd29e0c6cd0de93a7e0208e9e95d32bb4574854715c92be69e085490aa22be2866c27b21994cf614a933c974b1b645d255278c0607ca622cc4505123d441438c44aa4b3cec85f827b209513de07784f69cbf05242bd8e5eaa474ea42db537182b64dc297cc39125f2542aa90c48f0d89547e47788392a155476a7285f6aa37151c9238e7c9e5f3cbc0648e8aaa3306ec0df808124051dd63ba8ed09057075c1a791f2876f0edc388833705b6235440b882b2a2f3b44a60c1ab06c552a607c813e935b1c444d6541d8dc615342c49394a5f3166492252e1a9821cb24e9d4c126b9203e9708f2701923a0a103c045040d1dd63ba880e935b274c4d6525b87060e1453151ef8f96230a66bc251064e092a62cc49719ad03ce37281c906824fb4a6080f298a71c0c8b84bbf861a3f4a5d6cbad18960adc5df4bc38b3227f24dbc9b713b52f068a0871d22852e9e89e94a9237126de50982b9136d274e4e982cf174d034e06985cc8c6b1c3c2a3863497770ff49cc4ba581ea13ea4e9cba5181127064e0941d13c527064e98341067627024e9c9d313952ec64f3849113c9274645887430e491cae1cb871106761caa4d6c9cf135a27425d2c2bb1749285e37286e9142d2ebe0e584b324b52e9e15b8ba6935b0ae44d64ba997522eea513c1c52a3127c61cb872a93ab27548f789f09373289c62c89b893772ebc4dd4a27944e0aec15b8c52975f2f0c1678bb0944f2ebc1678bc0937726ec5134c5993ba0ae450e4bc398b20adc5e151ef857226c25e2d51723de317415b8bc4a3df47bc97c5517aa2e28b25d8c2bb176154661c7872a937726ec15c89deaa2f47bc4f14ba9859e0aec5d440218032008405055158ce249ea61ace9501923cd25ddcbbb056e30d2a89c60f0d3921267ef907905f64472214c8490851544688582f520d9543e82090df05fa45a29b8d3710ae140a67bc82ff20513e7617e8f9ca6e315bc27785baa513187c0444ea58056) (ReplayFast.packedGroup 6 0x17042de859b1bee143438e855310fe21b46b08de907a622243f28d330a3a357c3d795651af222b47e3c0d100c134ce1ef87f7004a00ec6bc8d271a66357a2cdc84d07a6096c2e085bd2676357c6f8871d0a22154c43f888910da1f942cd83df0fee00946bc8d271a6708dc189888e8983170c2de86bb019a1302672c5c30b7e01b43398448918f170c2df85c10b7a33b41fe8cce918355f43f148918bda1a821e9c3d30c1621346f784231a4921ae7e5889109cd213621084251a3d1a3611b86b50b8616f425c886b10c621a43f288c71182343432386410dca176c34643e98b8616f422e8fcb0972218c42643d384b60f4c2fc85e70c16186430883e91f8e1ad401b848f0d8a55dc11882891a663394435886310d21f9446388c103de191c47f86e50bb61a3a672c5c30b7a12e4233845d1bda373403a929f286e02842d58de30b4e064c672850b1ab134ce1188d32aafb221c2ad55778d6a00dc2e185bd1ae61c74abb84b908ce11746ba8d6d00ea4a7ca1b80a10b5635c42d3850319c955de2e085bd10ce22142ad555d8b8616f4068823d098255743234fc78c2218642fc8d790d7608c46f88d338e3a29943238885117d299638e85c10b7a156a2d0c5c10b7a3f1a1f4c6bb14ca184430c85f90b8616f4abf84b910d223041f48d791a4e37c411b871d0c8d0fa62e185bd0972219c44b888502ca0fa42d0957c87d317042de8d3307d255da699cd2d1a663662abfd57f08d6119c6968d991a7e34ce18783131a660654695557f9af255646a245a18b7e16f41f485a11a7d55f62df85bd1af235d42d0c7450b41299630886190b8616f45328d791a5a1ad423584b910ce221430c85c10b7a55de6b98c618e3a156a532c6110bf255646a286b52aee299401d8d2b1a160c4c11b8c611a1955de3088d450b7e170427f83cf2aee21b46b08d3b0a2a34fc233957b98c613a4632557789fe17042de887f1f8e34f2532cd450d6a29946cccd0b005608dca938c618fba22ec323871d1a7929961898d2b05fa04640758d308b3713fc28a8d611bd10fa62e185bd0d6a11ac14a84b910d6218c43487e5118e230493686910d26176c372863c87a71844305825b1bf60fa46a1846b2aee36646fa8ae11bce0f4c28e83cf1aba05ac53243d38c1636646fa86110c3235dcabb8dfb08d6166c01d83d31aba144c630459b88d62b846f387450b7e16f4abd87e31132166c2868deeaaf702c49988d5c9b33182c30886191aee55dc6fd957b24da02c417e8d5d1b3200ec2918e24aaf7182c3088dfb08d6170c2de87e310d212ec0658d24aaef37ec235957a87d318643058d770c2237ec2f3825b2aee0fa4abdcdfb0b7e16f424786c50d7232bc65a95798b4e3b221f4c16508ce11746fa8dd1286e064c0cb8de71aba36cc3a383e8aaef00dc30586111bf6123c36286b90142170c2e0848f00ea01bc6e8845d18d2329c97a8c92aab3170c2de86bb100a0334aac52bf80664afaab4c86d1ac155961898d0caac3170c2df9564a5f7205c1904e698a324bea273c5bf0b7a139a6b0c5bf0b821b3426f4ae18b7e1704366850715c239a426f4ae18b7e16f43a285070b35139e3a2859a84b7096c2738d6115c2182cab48d472ac255daab4cd290c16170c2e085bd006e48ec1ef8df3085a13fc6e394158aaa010c43f922707e92b862738d61282a37ccab98deb15c248ecab08d4695c355a4570541589ce3584a0a95779bd655cc6f95575846e554aab9c5c10b7a14142aa955f2ae321b443f541595c25054ab4c5e70c2237fc235846708ba351c6fc94371ba950566fe8ae10d7655846a3803707be14546fc846708b637fc6ea8675288e4a9403a84ef09d25052ab0cae108d6117c2348dff1baa37e433a85151efe00541ef54ad8cea3dfaa0ac5c10b7a123c0508ec919ea2564ab04da7a8b2557a570cae11a513606a1c855b193722144214af18c320f6a570c25b0b8616f4ab48ae11b4e096c43587af01a208e40304aef80de01d42444ae184b634a4a0a8dfd193621846c092272872371c11e85c30b822b8457783fd15e13f2e2e185bf0cde110264dd415193637f26c0c21b282a37f42738d611a5200a443587e5295a36041208d7b100a20ec3d18d0d1a8e3634144828505f601cc6ff8db51f963672a56c25b10d61ebc2738d611a5200a4a56541589ce3584694802904b6170c2de9415043609146c080d1008212ec02e956f8f5e21aaa0acd2904b6170c2de941510822194ab4c0d109755056694825b0b861704a0a860b04b6170c2e085bd2ad21abc25c8867110a55bca9b86631b0218a49468dc6aadf17042de87190ab637caab4d5690cc218a46e354398b861704a1c556b910a1552ab4c5c30b820fd40218d28aacb01a4221556382d61672aafc5bf0b8203742704bff88862246914889089cf096caaf8bff1baa139c43085c30b7a12ec0688d28a82b10b4ab4425b84b634a264dc5c30b7a37cc21086bb0971139e2e185bf0b8248a443684410886177c337800d00d237fc2738d471bd614749bb4bff80762ffc2f185231bfe1dd43fb94412ad635ec6fe87dd100a50546a34bffaabe00ec2df848f1bf255946ff95630eea0f7c2f485eb0c1637f435a8df317fe326c97d85011bd52ffe6fc85c30b7a37cc80a8c9d192232d42808bff089a37ac0768022aac755946ff86b92ac5)) (q (ReplayFast.packedGroup 6 0x16f44ab85c1198e218420984b904020f4c2018cbf09d20f449de8405085a37bc6f395731aba4cec2b6807d08a3056c01144038b8616f44ab85c1198e218425c820107a6096c2478a191bde10cc2818405080611446f34a1987a613fc2e185bd12ae170466388610972096c50c8a2528ca1142512c5c10b7a170c9838cc69433218421685c30b7a1704a6e8cc688a313cc27885650bee1144011803b140f52b4abb48c7891606fc29d486190c2231c25c84e907a60f5a463d2df10c112e62df85c10b7a12e45038ced0a6a231c5084a07940e27ee2e085bf13f5281e96f84b98b8212e42df8a650f0a33bc3c48c4f059e28624fdc78519de328c2578a18897327ec247825b14ca12e42e183fd0b7e1e24620878519a20b3c50344b98972075c28a85d289731e043bd853b277e12e24fdca6513db1e144f644b98b8616fc25c8cbc93db16fc51289fb18ca12bc4f649fb8b7e129c25a89fa944b16fc6408caf09522892508ca1118fd29962de85bf14ca31fc2de85bf1421299624785c30b7e16f466785c1281233b2508ca23095232b229ec1bf0a79257650d84af194905860b08570912728442578ce08973170c2df84b887bb00ec1ee486780863584431d45907e921862e085bd194a31dc2548a1a909b28843718a1e8f3b31fc379ccad094e33fa346c65d0c52122a260cc970dc6325225cccd30dc633521f4c43307ad080612d82010d6a170c2e085bd09820fa4346846715c2378c210871d0a1a12e4ac385528b4351342a943e98982213410086b507a6096c2e185bd07d216846f18dcd267635642858d6110de21b443188d9097241842358daf1a7a065c7c345a187a6096c2d085110a064cec6ab45a184b61c7410086b50bfa0f4c2d0887f110a220443688bf11b6358431e86470bba086c99d86f31aae0c4c9848d708d1b37b46f284210a06560a260c25b04021ad426084210b8616f434684b910ce2214532468d840211ac23386b5098210841f4825b0bfa1a3469f8d370a2a15943fb8ba51a5a34c417e8d988d1b0804233825b09821c7421086b50bfa0f4c01b83df2aba55ea260c20107a61304233846b1bda218469e44c18f3a0f4c2608d3d0d1a37b4430c51523d11a3612d8201006e1ad41e985c30b7a218444988630972104c1ed44c18f3a347c12d82010bfa0f4c212868d098235cc433803d112e21846f689558a2a0f7a430d4ad09cd1e761e994f88b4b50e468b44c18b8616f4260459baac205ac42888970b3913062128d328403096c2fe83d3109a166c10084c107be1fdc9bb8713004a34b469e8d2b1a160c4c11b871d0a221e7402f800b27f9130612d83d309fe13042b9933b0a2a16942d0887f10da358469d957b283255fa2d2c4ff1a7a35646f18d6110ee55ec3f29565283235ca276c0bd0045130627f83d304b6123c260871d0b4221fc4368d6109da14a469d85a500764a444ae958512aa10041fe83ff10c217dc94e856901d201f40114955a54a15a2276c25b09fe13042d0887f244e50e444088db11121f9438e862f07a6123c28e89551a7e34ac6858d3528a255942768d311a5a116c0f386d9007a34dc1ed86750bee100c1ff8cca92ab00dc91d843312aa257427784e91996100457780229997170c2e085bd19961e04663495d8b8616fca2388c70f024f9466949558b8616fc43083fd09d22552430c5c10b7a25643c0895c898318bc1e9825b0b8216f42478ded1a7a347c01b923b0866130428e84ed08b63734a2380751e1613bc27484010046256466c80a0898313fc2948de31ac221dc3f294191ae6343418791491b5d0806426859b0c5e0f4c12d85c30b7a123c100803d0fee0f6c27f84332ada13042d08ded1a3e11a49d280cb0a3a12ec6f1956910c155b63fb84ff04b61454ab685a10983220c43284c0aadb378c6b0886f10c613022d2d22710da50e46b08dba840321342cd83d304b6170c2de848f0b4a4cec38984ff0a3a560c234956d2b0a08046b08d1d1bc6032c2d084bb2b0f219444155858cea15a2ac1cded1bca1684a26d5711ac11696426859b289a18bc12d93a50b4a13fcabd957f0b4237b46b98d590a2a559494f8de2aaff13fc43f888910da1f946b0957f0a2a356cab28d74aaff355cab28d70aaf713fc68f8d210b42145443f95691a391696317884d0b3651349d283d304b60f7c9a3957b0b4a55fc06580911a3e343c68885a1115256063f28888aaff1704abf83fd142155fe2e18a0299871c7466145a588be0054abe80cb0b4a3c2c6e685111aa51696abb85c10b7a0ff450d85bf0b8228642e085a5144217043718781143d55f668f85111a1d55ee12d85c12af603344fc557b8b8616fc2de83fd1922322c64795770b4a325c3718781192955de6ad85111bd94e961e9825b0b861704247857308d213b49a394ad19324e9464554ad8a1a144c6ac44ed8b8616fc2e08529295a55dc4a78c8d19460ffc27693890cea17daabbc5c30b7e0ff42748c8ea95b16fc2e0957aa89b18bc1e9825b0b7e1704247843307b60f5c9488015004a13fca569577289a15cc234957b0a5155de0238d612ae621dc6b995598fca5592a26c0830b7e17042de944d18c6319c63284e90b463792a56c5c11a1e35246a8823701965202a26d5591a5a35c46ba845f295a35b294fd44d1ac134ce06584ba8b3737c4693825b109a) (ReplayFast.packedGroup 6 0x12d4275835524cd13ae0ec80311892250462892df2752135c62b88af0b0a1f5c3e08100896b075c09d444d889a1e241ae930488a3143c2c88551020247bc320444d95fa1e1c56c41a5866e0b6c0d243d3901a208ca8b432ba0f602fcaa442018b22071c9ca41b58afa23da0bbc88d10f505c60b88201091e0cac0bb41a98ef618542e981b50f0215b436a851b0dfd05de0b8877b040206a429085bf0b8605dc2e08cc5241e11042dc41a9891e40540b8c1770b8616fc2de8ccf0b82331c9a985c30b7a05dc2e08cc70b7e333c0d492df09e605c401d811882e316f42e18177197e17042de85c302ee331c09581a914fa04ec09f8bed03aa03f462181711411057e2b6815f08a106a60d485ef089906a60d485c30b7a05dc1e989570b82331c10088930bed06a62de81770b8616fc66781a90b5a16ac1e98201095317c4383444d8b8616f40bb82010b7e333c0d485ad07a616ac383444182564c9a0d4c3d30b8616f40bb85c1198e16fc66781a9006e3b3c1ef41a98402483c2e185bd02ee16fc6678157039e066a0bbc3d30952123ca0484410b7a05dc763844c82ef12a40d4817704024d4c3bf87790dfd12a62e085bd0882213467a8779088217042de83d302ee213467a877f0e020802220c1a90402123c195c32b0b46174c0da886086571dec3c084b4835305dc24781a906620cac25489fa865716f42df81a90b8233b4198820125be3fc409f41a98b7e17042de848f088233b40d4940918fd06a6195853d088216fc0d485bd0de61de43c38d0309d6315a29ec2010dba1dcc39484210e4d13ae477883927da2fea220c9fb091e50244f6432b82ee123c22084eb0655110622085bf0b7a123c680877f28121e72275c331088212a609581d7202a04f473492de86570cac220c5bf0b8216f4676878119e10cae19582010b7e16f42478d0128121cbc3988c7f1b4a10846d1432b8b7e123c3c087851a0a50242208c8282ef0cac3c4877b0f0205dc10086d70dba1dbc2df81a90b82123c4638cf3189e33c480a857309520eb4198833b263a304a254c5bf0b820ddc1cb837f150e47f461443ad8e9e2f7c1e0432b8b7a05dc2df848f04021b542e08ced10ce14f20bbc2010daa17042de817723da15b460581b503760cac1d684eb0a7212a466f8a890b2a3794282920f1ab513ae1d682010daa05dc2b681bb0b8216f429c8ca4875b123c10086d502ee15b40da85d28657123c2e982010df61b5c2e085bd09d633e46528a8917f230ac2cc839d1b2e36c416d83ad182a0f141954177840215cc3ab894f0b4616ac37c94e50ede06bc0d485c10b7a33e46528a8917f233dc1ce92e711fa1f440bb895981262e224a7c2010eae231c4ac894f0efe1c0a4a7c5c10b7a33d467c8cdf0daa17a42f88ca50d3a1a144a7495984021d5c3c08702929f37c46f4920f0a0a357a463c20111271b5496f453d8a7a122a433c3fd1421218628d856c909b16f42e0895c898317dc225856e89731b5460544b58e0608020b8c1af066205c40658d0e895308046f684691c4234f2226cc6713de12bc6424441894e32c2201c4ff080318541eb43d38c2a080212dc42d07ad080624784b90402100420183d30f0a170c12d8cc1191610162578a0284b7170c12d82010f021dec1e984c10f0a101466e86e319b510161e982010ef61e0412d85c3095e283c3718a0c8807168c9d481b70ba50f4e200820109720f4c247940925220f5c2d184e90a51100610085c108021e043c28cfb195212bc50f440184b6100c37182010b821e143bd84011955100e10085c30b82100c3c28cc9140a12bc6464403840212e41e985c1091e100c2d1877b1d92174c9c48785036a06e4225942b253a122c202894f13f2329c2fb84b507fe318a202c5c1080a12a42578c7912b64d2a202c5c1144228744b486850b3237da201c2010b8232643c2889288031c64371884d095e33f2100c40310c212e42e085bd091e1014100844107fa10044ac8cdf09de0f44011844d01721222220c5c10b7a231c4ac8cdf09de0f44242848b089a13b2100c4050806218420984b90402096c2e185c1091e11042168a191a3e378c4338dbc943317042de848f0806218410084b9080a096c220842d0826170c50c886f1ac23474a0a8dba944b55ac4214a198b8216f44308405082622042aa4441882617042de8def0866379cab983fd080235744ac8cdf0a4600ec2b4856d089a1142202c25b07a612e4201840510c20804247844109e210b424244f19bde14446ae444189fe3192202c4ff07be00eca5695770aca1014288850b1bc510166ac85031aad100e4308a2510c2299421685c30b7a0f4c10084b90b82331c4ab8403080a32fc209825b0b7e286427885f70cd231046de8d1f1b9a010c1fa8841109e1104672845d1b0e19dc6f84c418b8616f41e985c1198e12e412d820110c2100c2028cbf0a1a3104abe933b1a4131062e185bd07a6080425c88610b82331c2018405197e096c288850d188255dc632c03b07bd31062e185bd07a6170466384b904022184201840514ca10b420991e9267634ac6a88d5308be5584021921f07e929962e185bd07a6080425c88610b82331c2018405197e096c6f7850d0a2237d499d8d5c943315c40dd8537085a37bc2818de6880b104c27493bd085a37bc6f385692ae6148c6ae44038b86))) (q (q (ReplayFast.packedGroup 6 0x11d418a44ef81ba0f3401681d9062602c4716948f0fb5056e02a83cf0c16185430c85f90bca13fc016846508da13bc0ad90fb21f2407487f8941a2021b3414a871d06264fd20adc01d01aa03e422c84570aba056c23a812d081e0c544a091132236448487a841b0c3e14b47ff4315a04e408c80d9021062a106c30f852d07e70fcc4374941862602c43ed87e10fba21b446888bb035e444488690ed0e3a106c30f895a89df1454277845921f90156235846508da1fdc4a18055002e035400f83d907be179c30a860b1282135c506895d140628142888a0f8626463a502d1011efe447a501d0251efe40724a0c055002e0f7c30585e707b2104c00f89430fee119408b894112bb280c88b494180aa005c1ec87f71286104c1ef860b022e10ac30a80d5005a250428885051409250607c8af1204e3aa48c7411788d6407c8829103221214144ab40559282287c4a187f708d6283c02a841312ba407c8818603052a037447889571db2463c885910921be0c1c08b90d492bb287c5078055082625044ae89430fee03e4218842b15e2444481380dd0c063b648c790e51d521d9430a870695e300b457e9023221a2bc48774afd805a255c80d9021008614b4a0080dd108e29963e587af02022866047805a80ab250c3fb80f90cf6020c95e83d708020f6402a910d204228648884a0f9282287c4ae89430fee11ac232846d09f22994928852b21ee407450792bd21fe28662138956941f104c218842b141e43fa4a0c95d12861fdc235846d220e409414a911515fa443c27c852b14320c4c05887e111a2250488e8bdf88624af257ec7f7204a441c4788a19223e14b42008a6f885643c250fc95d08ca11b450f8a6512861fdc016846b2046441488681d9052a0f3406e850b223610044b4842b0f4629bc8774af183b20a543d183cd01ba29be021832d0fb6021c3c64a65a1f6494488a4a119422107c878925121d128462fd84f90a56283c9288a112049283e2fd8a0f2039287e4ae89430fee00b4235846508da14442828a0509f214ac50c925121ee407488086030802104c218842b21fe283e50790e894331fdc88f9107204a10043018413086210ac88e8a11a1e2283e11b9553280128163fb846b2042440c88982950802104c218842b222243b43d1823728ad25764a187f708d6119423685f10bd20f7c1eb8015082628144ae85110a0a28342158a1108621164507911d0aca4442508d0f90daa4402507c5f108ae116423a8a0f0daa159488f4a0f8bf6408487682372aa63ff2506d10721ee3dfc8814a0588d611944b49105140717ec209842b21de408c87d823708ae554c4fdc4751ff925a68828431222d25762f483df002a0f5c2f886c712861fdc07c846b08ca11b44ae89690c060a544f69107221243dc7bf910301ba23c476c910b027e045c86f49ed882610c4215911d21fe43cc7bf845708b2010c88884750aba0374296886309c925a68138431203d25764a185e907ae104c1ef80150be21b1c3fb846b08ca11b44ab9025203a407c22c842b0aba406c4ae8f7f2041257606e84e528b20d824abc5fb005a0a543d182370fc60bb496987ad011e017c005810092871fdc07c846b08ca11b44a78413128638e473c8e731ce210c42158e7b1cde39dc30f895d0c2a213400a801712ae39d406e852d12d21b1c2f884e308ae21bc23a83f3907e0fca4b4c46d1cf2180c2328e7112ae39d406e8ed90f2e39b24aece390c06111c73f926d0e3a1f843ee88d11176256e77086f6928739e47388943109a005c73b85051cea255e36a9250929f0f5c1ec85e71cf239c400a83eb1efe39d24a1ce7f0a2239da4a0c23700621c740d984270bba4d9a494c2fd061e0c4c7c648fd91fa0bec18690e691fb3edc17a8f9e91df082415348c786aa4f72254c5e709510cb611b832c91271484976488d833a50b40cc487ba80e296c92d8a588d3b17a434e48678c260942430c6cd01ba5082426c521104f18541ef48238c0a3f0a40bc0152a79204e06e8ed9061a176470b48098bca17bc383411d870a04723f9c0771fd11f1607195568f8717fc0f7479f8cea11622f9c5f30bd61a9213ccf0104f23c523cec6070ee61a723c8c7911ca6465c2328f4a8f2346dc7ae845f23451dce2f685e70cbd1d362f2840e8df317b42f3865c8de74e6483d81328da7182c314842d0cc51ac63c882048d23180c941905a8cd7494c3f1461d805601622becb2f16860cec5b8453d8c421902275c47d08ad11465378ca10b223272226c41307a700f457843c18d7e1a8a1dbc0c9283d0d8e209929086c314b4a0043178c0a33ac9e043159ed240ac81081b181ba142c0d7c6cd09c906b6308942a82b7056c07b41a58fe609620a6c5ff046e1e8c9b290ce829750940f8411d866e0b6c388873d0dca53041e981a51012239447a83c1062e0c549ae87270e9e1d3401881d90a1e17ec08e8827205e0d8c1b081ad035606bc0a5814d0ce209f476883b71026205c358861d036218ec11b822102021f043e287c324c22204348858d0aaa11343eb878d0da614b43cf444d92521e243c28942836300c40f887e325a6040208ec6e50e7a0b6c19b83d311ea1d343a7871111ca1c9c2fd8809062e4d742878315006203e4a6081a507820c6438c8811063a3b449c682210c42046c0d8811d076e1ac43358451089a) (ReplayFast.packedGroup 6 0x56c00a81af07e603741e684d700ca13fc01685fb09d6104c08b842b1cde283487490ef15fa1c7403f8861214e0c2c0ee930921a6086c12090830c42010414d86b0822f13ac20985fb0c5e11b4232846b00aa056c00a81af07e6135c27f802d0cf6441c87b852100fe01e48859105215239cc38e811710c20c2c98490d504821b1484282a110e913ae236846508d601540ad8015035e0fcc27f802d01f2020c1e983db0c2a13bc03f868129ae442c882901f291a4c94275468189fe2834877901b1d561c74366829527e913be01690fb12824072275c71d0d9a4fd21f9c3f307b613ac28a90ed2206535c87c44eb9406441a1f9c3f30a2a29bc88343f3a1da10ac88141af82b6005402a84ff005a11ac23281af0a2a13ac1f984ef07a61a0447883b71ce923c630f84130c020f2403280dd0d9a234c87d807f1cee42ac02181dd2a29234e366861f0c0214b438e84e310de21b445d88d91dc91a0643189690bc239ec2188e7287e713ac02a81af0a2a056c00a84ff08d6076414a831301620fcc3ed87e111a21a0447888628d030f2430f841b0d024432277c055035e145427f90212046178471c43f389d601540d785150792056c00a84ff08d6076418980b10fb61f843ee886d11a222ec1f9886301ba1b34277868107e2138a431d103242244421f9c6010792187c34083f322191a0630086cd0d024f02275c055035e145429084ff2236444c2f08e7e835f056c00a805508d611b488381af223e185428d83db1cf24454502910e835f11b40d78e7887e71c744ad41af88da056c23290fd00fe42b4141805509fe010c0d79025222a107446941af88da11ac883815b002a00b41e98619086213ac88a415b80aa13fc016846b08ca11b40ad85ed0bce06bc1f985150a3643f4883911f222a19e4856828312ae43c4021841d11a6218c81248d38c02234a1f9c15b0bda11944a183f321f227b487689578856255c91549ed835e250c1f9805508da443c88685212226180420e89ed07a60eec81049ed92860fcc0d7802d08620edc88843f3835e056c3348055005a11ac232846d079a03741f989ed0086287c1e98969222a43ec2fd861f0a4219e488d90ab0d9a0774033927a943f015427f846d222a408c29084ef223527b61f990ef02b611b4232805507e6287ca7089ec943f179c2f68a0d08560f6c009840d08fa43ea1f9c1af02b6179c2f6805509fe119423683f3140a0f6c00985e1141a103423e90fd0a4244022f0c0dd079a00b4021841d0bc1281606e83cd09fe00b4209842b141a010c2f0c52d140a17842ee83f9108e1f2c3d780110202021402d4a0da1e2148487a43f3835e03740ad805509fe00b423286cd141e27b490b83f2940b037401680430a5a138c532887687e7407480d86792002077403383f293db179c2f6842b07a60f6c80e8957802649324a1c1af02b6015427f802d08d61194236867b220e43dc88185210cf20374885910521524acc30086cd00ce283c80f83d307e643ac21691090e3a2184185930921aa090415186c5210a21d606486b7053626f21f9c3cd008614b4008887709c506be2358e7300aa11b40ad85e71cf21454290866909fe119473a8e711cfe39dc1e680dd008e19e430086cd07b648ac72c84311cde077473d852d0c3e38c20adc05508da06bc0ad8e790a2a39d20adc46d08ca11ac0d78a0d02b6015401688750a42145488690f92226115c23e90ed12860f4c01e843107e644424a1c1af00aa21d428a910d08da11942358a0d21f2115c23e90ed083a148488986010776250a43ac46d08ca11ac0d78a0d02b6015427f90fd221e115c28d8a0508fa180488a90f1083a010c43a9025052a234e18980b12a561f8c04792d3020521d6016886387a600f421884eba23a0fce43a9452835f015427f846b08ca11b406e81af21fa441c22c84570aba11d423e8e7921e2445418ac043083a14b418a41af81ba015427f846b08ca14842758413035e39cc218842b1cfe39dc7388e7b1cde1b3422b861f0a5a11d41f984e2835f13ac20980550a42037427f802d08d611944ab8863035e43dc50f910a835f13ac20980550a42037427f846b08ca11b4578804311a61b344f690fb12d2116422b861f0aba11d41fb9459035d27b606e852d13da138ca2c940095e313ac215805509fe14844ab886308260374016846521d243d450fc4590aba06bc43b93090f961ebc10d94ea90c711ac2328863143e407a4abc4eb0826015429080dd09fe03e4235829512ae463c478912108623aba275c0550a42037427f80f908d60f4c275901f291a463a275c05509fe14841e9815b07b6011c4318465143e538488084eb21e9287e80e84eb2035218e06e84650086234c277901d10c6408a469c0432202446c431c45908ae14b420e855d08ea0c5643184e082b7015427f846b08ca11b42f586150c160f541e7815b004600fc18a910122164484502845908ae535c889855d08ea43d488d80dd083614b4a74431580aa0f542f5815b004600fc1e7860b0c3211ac232846d062a28344a180b10fb6489c469851521fa447488a8a0308ae106ca3a48d3879e182c87c911108ae535c23a90ed221a106c4694a03a1fa535c87849439406408218ac05507aa17ac0ad8023007e0f3c30586150c3213fc07c846b08ca135c277901d203e116422b94d70aba)) (q (ReplayFast.packedGroup 6 0x248448f81ea9243231c48681ea92231534a38437586ea0ea21bfc37f124923de4938945071224fa0bbc17711ed06d638b81b483d74fac49081eb12720b0c488491d83c207941c2880b9dea09d4802438584e20a1c78742db8b0a32120f5c1e703c607ac57d893483d71e0c1c28cdb197a24dc2fa81e703c2079449d81eb12660b6c19b90dd21a2428c80b92cd21b609f449041eb92760e1466d8cbd126e079c0f081e306620d54499891d05b624840f5880b044e3faa1c2ccbd126e24cc1c2893c99b7336c49ec77d1279336e3c1893b0dca24ca65ec1e703ca0dbc0f381e5197a0e9449081e103ca00842f99058999f086c6674cd583a616bc0cd4c6d9316260c2a38986905309dc4144af3a62a2bca612c4b70956266a277cc6f184a31cc63684ef1819334e3ca932899a30bf49fa438b87162f8215ccf3322c605ac7d540d3838e163c256808f01a5050e0a182b8902705a44094ccf842e527a26cc71709b114c6388833729f906d626c81770369136626c85309997488c8674cc9839a0d04a8d4cbd874631e2658c39106820ed2657c217054d32a62d780a08da3156429680e30da255c42714c9786b604fa64ac52d1f59237621b88dc990b1cec3a74c81852a411240dc2951e51200e401881b068d1fa618d87c510061fa41034c7982aa0db2633c1d90c0619bc9e581f497f70c3c1868fdc94b72fec52d4c638056180c94181f0840f189c1034c57869a313c1b383c692530e8c8fe48fd925223f2627c34d2639312605f848c98870c3c811455f9f523ec42af8fac988351bc8224c2b954a53cc55b4c29839e32ea60ac99905922d02609ca3d059225825fdc39710f5296e43d8a5b282d2fb62cb8a74978f450c836830122d12ece5d9830f11f92ece5d98f7b05f23da25d9c2f7062240aa5bdd5230b752bf63078a1895f70d3419444298aa218ec21442b395f608741594afb9e1208c47764af18b224ad41cb924495035434a694a6f963226441648a9e94cb1b543834a2d9fba3dd417e8f96943f0c24180917085830b047614a198bee19dc1524a11857e0b0c56e49e393c6262c15e89a8941b269c5bd8b9693db4e3c4f64a058bce51f2501c0f5248527b691682a2825b04b429c49e18daa13ea227c0b9089d2776839871f20ed26f694991d692d3073c758813c92bb4e7c5169403251d256e9c7922c92af2424884494f873a30824a3c54d0a7e2bea4a1c1fd0e6d25069b885b68f3719dc3cd48f180d2025a159c2271dfd0ac64ef854713b9050e0a188f105660ac44f048f1937a0b245d942df8d9e0b7a469c52b09c5233636288758ef21a92431caa916860b244cd40d781ae309a3e4c5050f911e6e3cd826900ee0a9a227c44f09110fae1ec83eb07ad218631586808fb319dc73047d5867a2f1a358c1cb0b9d1a060948e348cfb0ddc14291928bc3075496144ef870a0b6c9ce93cd271913ae20983ba87e70324030411f8082047a1e6c94728010ede28285e0835f0d3ca25411f8452017a072c027076d031e03c847f08a9030e4fb947a80ab17bc2f4865c805b11b406380c3005a03943ba402d88da119401680c70186047c1e980551ed23e5c20e822f07e5047e4a78e1f01cb4a44291860b2239030e0638055005a119423680c3129e047c07285230836445208fc5fb1f32148428a8f9f1f2e3e5420d800e818717ec2368465005a031c0d783d300aa107c0728f69018608dc7ca955306c23e5a072c5fb241e1dd4291851d223e4454007910e818f0154016846b08ca11b420980c7220e3e4c87b933b0a46483ca2085f90bd2442c88494cd2206003c88240c780aa00b4232846d0862031c87e8f9121fe39c487d933b241e1864880901d0e3a0a540a640c78862104c02a802d08da0f347cd8f991c3e3e5c2fd80c31f2a003c1b08f9f109a00f4aba8f688187015402180270bf600b42368f991a9e35341e484d70a2a15943fb8e111ed23e0c0ec8295046e019c338832d2aa2554c3c680c7018601aca00811f01ca1f521e6c431082601541f0846508da483c01d83cd223e39e488e91150c02003c887851d01da1fdc1ef85e914210f3601d920f0862104c02a83e108d64cec29185e50bf2179c2f48619299a0f3443190271cf6445c890802f008614b428186cd07e6086c10f8233210e436482b853709d61e9c3ed882321ca065450c8a8089d7489c43683f509be11d42ae845287e700bca2b905a879b10c420980550792119430f83cd07e6446c8118e7712ba1b3411b807f2aa2233485543f3801e40ac73f82372aa60d82007c52d0c3e0f2438e85030d9a234c007800b07f2210c913883f11a222e43ec867d0dd90f368108e75052a0534889871d22190156016846b08ca11b41e6841300aa17ec1f9842b1cde3e3c87890e921de4cec90785230bd2186487a901b0e3a0a5411b87a30fc21f7446888bb0c8e1a148f08503299a43b21f9c46b08da119401683cd00aa17ec20991071f2643dc99d920f0a4617a430c910b1ce6441480f82370e3a416c3f087dd11a222ec323868523c2140ca669102879b06bc1e68117220e056c7c943cd9f1e056c87841afa1fa3e440adc5230ee9045ea6b847d07b6004c00a9461081900b6235846502b600540d7802d00aa0f6c30590f32212535c87f405580aa442421690ea80ab10c421590f2805b11b4232846b00aa) (q (ReplayFast.packedGroup 6 0x459a80ec41922ba056601b805102b10b8e3158021276219dc303801b00f609a42fb82e306e1403680d82510cb24f749cb4f23861641320acca7100e617b40ac826685c3403404f900504ea3bd413b904b120e403404f900504ea3bd480d8f230cb20b82806c09f04e20e1414490bf120e3c8c04f901b0cb20b841c24f2384a2406a781c271070a0a2448390be9363537c16182ab136119f6448865c813f406c33e809f0cae094204fd01b0cfa0a2c1398285013e3bbc14690131e0619644834f039e460efc33e8787284609cc142809f20221c8c8064ba3aa1a028a33ec28b04e60a1404f8eef05c34e5c97280a4813f0b843bf877905c21e1c04f867727660a2c79183bf050a508c35e8eff0e3e3c0c30786a485c3027c33b93b305160a1479193970efa1e0c34f8c570c0e183c77f871f1e05027e04f901a82b30084011821902b20b841b8409fa7ba19f4039826714e217b4791802104922e8c80e809f2406055493291f126ad40760098033258608625d1c67d00e60a3414283bf036e06e490c8f7906062e8a80dc2a920071e1c9254f239e460a14139828d0516400c81c93b31de53c8e816827105120a1c858912b27663c8a532c6150a362992603c337180d40062998b1516323ffe19d89ca9fe338749f44feba6de3e327f4c66f292d3f0e5e289b90a9227523a4c74b0e9247127cec2a70f0a484a0edc6050062076a4a5c2871296175c7ce4fbf8c0618147f3431786121d1418b494b819a00bc4a588f09f3b0334034949911e300bc4784f999936154a5f3cbe7139505ee337817a9f2f0c4c7d54f95862645c25fcd263262e4ae25f3cbf917cd3e461498f5d85223d725fcc5510a922fe27c7ca2d06260bec88d4f8da9562d845ac854716b93e2e0ae815900453e0e28d84009ed31c64375854d0b1247527b3c12903812c467df836e91fb23f45888f6c9e2b184450c4f0f845e08c47694e3186ce498a09ec12b027914661798e3081eb03d436c94e2840714641014f018bfa481272ec2ff1cb93b9676d817d03813b8683d944b06a2495276cc56d08a93b462908bde957f2b2455f89cb06762b024a3c94715ed103624c840c952b1ae470b4579952a15e2767c39717612f9e5f3854717c93b263ee88bb29353b0e20984009d5f15342a18bf897e32fcc2a38bf09cf317a432f4e778a8e272a4a6c02b043e253273aca710bce4b3a382c5ef0e0939c6117805e9bbb183c6ee4e6f883a387a736d3650111251e4a38afe9cb309841b94e539bbe326c2ac4e39805608cc18b4e358e821bb20fdc60d048607ea718c31b0f8938b612f82a49c3f14b46ef945927f1385e144822f18c5378631586609bbf14b49464ddd8cee1d8c34f4ddb805e4fd26ecc60505fa54a24e9c1cd0a8e1c3c4e945758b1215d45ca4a738c2e085a2bcccb314f215e45394cb38af616446594dd78be217a43504dc9806e2ef26dcc6110d41364e0218d929b5b15349874da187b20f5c00985e50819366681483131f39365e2c68bb09b2714b406e855510fe489c436945c9a0b18346824d85817202f49d54ccba80208fc6654d7f8a3a1c4a48ac3131f15243e25b951a829316140a4437f89d214da0f0c1e103d60aec0f582af121d07860f5891503c20dfc0f0890e922b1e1c48a81eb055a24b26b7c30913953556901813a8933013c24c4d4d82a2066a69cc07f0cf209aa588d04d05fe40622b0c1cb283905260a4856116224b8a699c2310bfe00ac02180d125825282698c6110c5210b435e865d0eee06b268dc60b006e10b41ed466b850e0324015866b2a49341612381fa8a3f147ca074cfd80ea33ee01b80a280030004005810499ef524c1fb4cf381ba1392675c1c123e204a4901885b0431338628c92f699bb1de432e4cdb8daa146c27c46478d76034403087af1186191632385d50c893346014805e997b033c03047ed8c4e011414d83fb0fda03820bbc17709b1274e1a089d327d931e6262940898af51cc9f14bef97de09c49ac4befa01609d477c4bb3a3f60a1c1448f6695f700c43678cd085b70e5c16d48dd8b02237252dc3bd14b52aee1bb8bb293cf075462b44918922279a513c0bb29ed208e01788228bc30d342f0425b8c16096a08bc42b022d251601e8aba927f05c46aa493d82e2346a49dc1711bb924e60b88dda926f05c46bf493582e2364a499c1711b4124c60b88d84924f05c46b7492382e234e2490c1711bbd247e0b88dc8923b05c46eb491982e2378248bc1711b71244e0b88dd8921b0a640f5931e91ef0d0451345f5846e4a1a1dcc5c1077117ce20f948086f30de492d4255a6f22fba010c1eb04aa008415682ab0efa244a1bfc2b7124d095648781eb056e2434463892683c307ac15582ad122500860f5837f004209542fa81e50be6078485f402180420dfc49081eb055624fa0f0c1e503c20dfc2fa81eb04aa0a24802402191ee079c0f2836d02aa008247bc5f5123a0dfa2fac5f506fe24840f381e5072a0e7c47b8c79123117d61bf81eb12420aac4a2437f9242079c0f28937126217d41bf839706da055448b45f5923e24e41ad85f50bd6248c3808933126924e6a5c891e926b07ac0f181e5126924ce49981eb03c2078c0f282fd200a0a6c7f749379242249a49ad08f05364302499c1eb03ce078c0f290a505364202492c1711b590dfe1bf8926923f) (ReplayFast.packedGroup 6 0x30a2266c025261200945f38bef0efe37243c286c517e62b3c9c7842b09992fce9b7818f23fd2fbe01288f897cf027c3ae9546976b0a7c19749b5815a034a012c9b50f0e26d43bc802505460a9402480b7037e06e414c81eb013e0ecc9ab813a945b301c62d48178e220f5619b809a86d728b47c794ef20ed009690b8024851f072c2b0876b016500964da8787136a1de4012825104960a7c105820d136a0a640f5809f07660eac1b3826106d6205c1ad82e1051a041caa386c50f0a0a3c266848d1c2228cc1ea85f6851f1c0c01b8bb323fe432caa28be6804b26d43c3824b136a027c012877907660eac1e8828c804b26d43bc809f04960a7c1058251136a1dfc40b87850662086c1bb83b307561c0c0e7836706d60a340129547006e1b147f1828f246e2ecc0cd91ff091e10aca2985110ae63aac5ec8bb117e52eae0df81b902812b762fe871f19952b660ea82bd15af1df41d84a2f83aa3b6a4ded153137926d690b89b4942f00d45de49cd866e0d044e64a1586d6060c1d749b5936a094215ec29903d6097c1b582bc936b0d544da482f8e0620bc5d949c5a55a27124efcfdb05123dd24e2c4ad141526d6128835b12ba092c4da89c520b20a7c7f1820b04a2027c40b89df039e47fc5d4871d11262eca4efcfe3013e0ecc8ff871d0eb22eca4e2c9c5053207ac04f885b014a064401b8d54938b49fc04f42c59e5a0b144e2428f9dd23b5c1478f78939f1e044e749d983465372146c29903d60a7c12f828c8f371e6c15149d78cee17da4e7d3790936134c5f749cd939e0b1c60449c78ece0eca4e2c2c713bd26d604f875d0d4526ce95689c69287521c78b882f928620bc50a82c719d120be4d982c7105e2fd24d9ca171389250e3758943145e0b1c68449438dd21bac60082c71399205e14c81eb026a04dc75881c106d60ea2405c8c717ad1b566018337186d121e76f82a2818301dc060445b88b6121c8bc872122d9121e38f872322e1105e2438e99082e3a42243c48722b610648b24487890e105e20b84251d19121e20f915888b744b4894871d224d0e1615381b9037e4d7a1abc3c90796455a04fd217013d0afe4a18c96855b07f409f415982b20b0c1568baa857b480c0e042b1837a06e40ce418f831e0b0c15f8ad915ba151c56b418f93c631b415e82b0830b063c0c281c0864f091498640cd80e60c9c3ca409f813e0332142c6d52601099e9bc84d0819b099c06691930cee0a12143c6c10d410a1630888750d4109c618393fc84cf0a24142827104ce42fc1438dc91e750c9e0399219030e013494b42e1839e487213ad12d06263e82133c2750ef2551c13342ab9f2e45a2146d203185109de24684d084eb099c139c6771b71099e1428385013f027c051c85b19f5027e17080a3013e464c1338ed4813f027c35e80a2813f09d413380a305c2027c8c9827704e60a34155901284ef0b848c982670146027c8258277200a0aae53885ed0bce1cd432e427584ce241c17080a30c0e3b7c06642678146099c0b386592005099e0518e5b02cf0aa432c921281470b840519193013e09d4139828d2026099c17080a3232609d4139828d02ce404a13ac2e10146464c04f904b04ee401413a82678f0e099a145c2192a9605543c9426794e217c42f6807304ce492c125834b0432004c00e923529c624a213ac2e10146464c8258277200a059e04f82a9049629c42f6807304ce02940b38bbc84d317942f688cc819b202c139828b1ddd028e051890701460b8406682730516205c77740cd85c23bd413a88172009028e5da92130d820aa4066828b04e60b8404f824b04d24ecc71b900b01a200dc9bb93d1014602940ac900900e2116c80785b1031e185ca868cd72a9509a677793b10cee006c00f807b04d2053c1b840cd976a484c36082a905c2033404f90411c7a092c068803727a202940518159207e01bc22d8487208e512c0c783272a1903361ab878705c23bd413a90050cee09a49d8807b00ee005469c903f019a38f4064815908c6411c215861107be4cec28a903d208a3db41db904282b3275c15589b2819b0aa41708275200a34e404f9041019a121c0ac824a890f0b84820903f207a121c23b89d9055626d21abc2e11dea09d48029049013e4e5c9258d3306ae183c62b904d0e3a3102170d00d05c20a2413882851e0642fc53885e724753c0e14293b31e054036142828705123cec1708385102f205c9d84e5b918e492a699c77d27c12ed63c3939285c30b84463900305c30aa45da82a9013e0b8412580a51a6629c40398bbd0bda099c0b3c01302ce47f2699d2130d5e0aa410d841304e20a1485e8e5b0bfe00ac8068d332169403605282a91896512a699d46b29350b861428289050e3cec17086c124250b8617082a9176b19649cb489d8646512a170c41305c20aa41258271050a027c90986c527662ed485e8e5b1a6642d4a258351137e1de430888cd2176281438e90c085c7010431094a485c3104c1438289050a027c1c28f3b1e663ce49d8867700f609a470382a91a66092c7988159913a512a04fd00d05c2027c80d8251049218ac171901d232629c42f3902105c2027c806901b04a2092480e82e3232638f44d88159266a41020acc41902b240f280ec2e30c560a241438f3b1d3629c42f3901d20431e1c3c1865ca03b0b8c4d8901d266a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2044474831d05f21ca2501c6e92a0636b24efc33f068a272a4e7c397146d27361c8838f149d270e74a916d084a4582417c82f138641241198e98938708d411f8e3c905f44a481682371d01206e40d882f1732150c5c4482f905e14fc5c6481b9706206c5bf49bf9d32106c74649b196d63e3247cd52d16a20ce459a489da3da4c0c9fb4893964639dc590482f8a9a206e2a38b7c8fab0f2c633479d82261c4a3ccd4bf17091d4e1b8825f21711d4603d8a55072a295a1c3c38714a91a7e1bd839314a5194600d8410875f16443a94081810205440ae83ae831f2b240c744fd80564f5a266c45d1e8d121e13e82951e250b8e863827d20d109fe11582e284f33d1413c827f0522404a1c2cf5120d60a448b3436b9dfa3e4479a43679df20a4c79942c58a0639ba141d16f1eba41d210bceff050640420c7cabf13960d143ea4159a29a206c81a409f8c3248ea03dc38d07320e6c5314025831e056404f802500f60dac3c188f8831f0564012807b0c0e078404f82c5031e1e0c1aa877d070a4f8412482a5041602dc3a893ab042d063e1628159004a01ec303818f05430914243418f858a056403d8025031e0d9c32d84cd139e090c09087510541133605182c486cf0b140c7937f02b2009404f895d070a0a9405b87511c36270c4e68f0c858b0564012921306aa1a7a0c7cbe700f5056603d86bd004901ee04f8025031e056447c87830ee60b14266905900f6075492581e106ce13f419781c100ee02ec13693ab074a20ba27ec4cd058a47fc0c7815911f21e0c160802516061c843be932d17650d9e012818f02b223e40ea836724951336012818f02b223e4925809f10b6386c0ea8367827e04ec197c1bf0d2e0a9a0c7c7870efe0d9c0ac82a9058a078404f84cd20b247fc3c2818f065e0a7c579844102fe0b82197c12b054e06e405b80bb02764d5c1ae832f075113361b381590552009404f885b1c36133434b940b0275133642d8e1b09f901ee03d92fe86cf0b1404f802502b20aa44498b0306ce47fc3908bb30f0a063c09f92370472147c9218abe86cf28444f142c5804a07e40acc02502b2196c3289291192d05660ac878903ae1e640f08025013e1e7412282a7037e02dc05d813b26ae13320acc79902b200943ce8247048a0a9c0dc81bf016e02ec1b3835512ba0b140ac81e123fe04ec2a693ab13b50d9e3cc80250f3a091415380b7037e06e45da809e865f0d9c197479d8f3a227482c89b10f32056404f8249053e1df4417813f022a044c56c49b18f3a2274581815912ba1e641248209139a270a44ec09f0f32224e42d8e1b027d1e763cc8025070b183412183848f330564909835502b2484c012869f8d3e19f612481d5252a4b5c33e469f804a1834161415982b200943278659252204fc12284fda69a0a9a0acc78502b113363bd83b286bf4a4409f415982b20d7c01286590cae1e1c26691fe86bf0094327953b05874da409f41598f0e00943618158851319f41244159804a195c32c89b10f0a0b0c3bc864f043613f414490c9094a0562144c09f137e26c4161855100e629c4a028e1b0be20d7c1b380a5032e1c0414444fd89fa00921b5c75d0f390a261b582888cfb18acaa5460f8c0e19f216fca0324a90a264ef828923b641d488c81db01b61e62144c289204641dc16f907089fb193c96742df81b61b3c481922105bd13364d889bf0aa20b0a053c60f140a1a7a012c0250ef21332012d217099a1dfc05384cd180200943c38785058626fc4d8855109fa37248ff44fd804a133460087870552092c12880a71362027c725889d1fa1029e266877f099a3004012809f0f0e0aa41258251014e0ecc1d5815509fa416458892dd296e538a27ec09f099a30043c380250552029c1d983ab02aa1c0c36284c7142a224c98d40a7804a133460087870552092c36284c7013e2b5c82c80a5296e467c0c681910306029c5408cd7043217942f685ef254a4d0c01b83df0a52110427e4ad7804a13346008787055226fc36284c7013e28547f18ad7176528561258a71014a28542f6818d23e22fbcaa54c01899a00946008c078f0e0aa2600c4cd0f0e485c266877904a2092c012809f0756185c30895470d4a17c458894e3064651da5f7ccd715010b0ea4e82c329152bce3bc83b2899b009492584cd242e0942266c02524960d542664a739eb61c7c7af49478932103a053c013014e47c24a1caf3128d17862f29368899b00949cb4139837252f42f6954a804b04e43c381390efa04e401284cd0d46313c2f080eb054a243401c803320b1085e70d8942827313345f782a5037e06e401282a3275a0a640f5809f0ef20eac1d98eb124ca0c8c588402582721e1c04f8025099a04e415282a30092085c2f292cb016e06fc0ea8a7320b22ed670d813a94e71df45da4139804a23e43bf8025099a23e415282a30092085c2f292cb027241643bc8025099a0a8c152804914e504e62668025013e0a9405b81bf0372386c1ae8138976b5224a9f4ad78e3a47fa4f3d03b202e0bfc7b544cd899a0a640f5809f03aa2ed44f385e102524eb47588ad6976b009498484cd17ce1e1c0128bb51fc61e0c160809f23fe1c8c1e28b0297e74eac09d4bb5813e01cc70d84cd03aa009405283a3030639842f683c5209e1d4465744cd97de1de404f84cd02520ecc1d58367176a) (ReplayFast.packedGroup 6 0x2adc0fb8aa5156604cc09f8a31074a0f56556854d0b1628ec54f43a5953e0e3c293845a86d7355486a41f78efa07da141c03b1db507de3c386a302b3193416583a50efa04fc0fb811317564b5c17091f7026608441418191032a0e8c3c187031286253c0ac88b7156d05660ac86f315ee16245824283874a1df409f81f702262eac96b82e104221e0c381894305062a7c50f836a8507401c4ef8282874b0e943c18aa8874b2aa4562864d04224a54953802515662adc55a8a3115422abc4b98547175a12dc451881107aa2ae41d28a9f15460cdc73343d58e22071c1ea8a9e82b305644ee89bc958b4f74554c64d0595294e01d937293bf2eac175813e8c9b277c099877f0f0e19345d58211027e4b5c8fb81cf05c2044c0a08943031e32bc340862d1589277e3bc81330d8a123c3c38211027e03e40128ab312e628c45528aa91572023c1cb92aa91ef07549b946f3a3a641c414a8f588c9b04fc5d582eb054a301a16fd1830a5a46b2099c2df13be04ca325caa5156a0b3c4b942df827e04cc109c64b0caa4a42099c13317e22eac15282a8826704cc5f882ca826704fc5d5821105d604cc16f93190d7e18a49b7821285bf04cc09f8bab05d62fc4945862f04220b7c8fb864d15d247fc55b8aa5155e28c438788f7153d1936369939885bf04fc5d582eb17e2332c16f4133826604fc5d582eb08620844109c02504250b7e5f8813f251618bc1088e4b05be2acc55b8aa515422abc4b9848f0392294a175c1e5006601cc901921885bf0844725821395662adc55789730a8e383a099c64d17e22eac66581330de6495416f92430db20bac1094ccb825614ec5678cae97e307543c38bab252a05040939539054e2a725a3c42f04ed294e19d8634916f2ae47b48aac8423084445b89df8f060b2a45bc77f042304fc1088bf08e53277c61b834317ad0846108813f2516088c3059312842308445f8813e842304fc94582110e511d4e4ef8a53163108465a38e45168e0b2c35e8ccb0ea62d1c45b8211055122de3a98ccb0c561a040a081cf0f26014400d801303c604fc9458b471c9623e43bc86a70766224c03d88b69c97063c5814753968e1d4c722c65505951d4e3a98b4705951d4e66593492a7218ac3408141039e06e496b813f25162d1c152842d00764e643bc8af30ea600944498b3f14a622da665c13f2516088a5a3c13f168e2fc60fb823a968f07540a08127252a04fc94595390445295e5f889ca8e2b1c545a347298e52332c11c872894ab383c4cd422394ae29541114a738c164c324eec9dd052a29ca71cce45083e414a0b1c01b02c647c237bc6090cbd1bc637b85d90de132de65b81029c6f45047418237206536b618791249aab450c17e903285d709841754d338eca2992684c61519d314841eb4ce7820e335e9218acf0a69332e1168e448cc318a43304a1f943e4114182907684eb09d4816436ba06a449c187914e86cf546c5a4428385060d9c1b54c81a1be0bec7d54bbf861e2efa155c2ab208131662578c58880b12542024385a0d23d3c14a91c086cf0a5c6404281870a0d9c14a8297208109e61408278996b3b7422f8fa891fb2aec47e4cb3a04e4fe48374b8d9c224a82496c1bb171907ae01281ea923706340c181c0856b179499541eb83d6246c15a892c995f0a9c15449cd8df62732649c0252985319e2f8845298bf3dfc2f8925093fb0bf488449c993fa4ab44ff84a1192526ce4e48c5f1365316e17c830f203d12a62ff8e14873f12a4a894393873e0e4c5f04be7804a2f9a3b9c7732a65315e7a5919708c646ca627c1b9091931068b18f4d02d23f32607d37925d231224fec9fd1922128c65a4c0196de30945b64bef9a7241625f3c99b15520b345b74a978bde39e253fc6070cc217b4a99496d94fe25b42508a9691231794448469d8be21a725dad07b0c5a09525d4c6e70f81218e012886285a717fc11882d2971b06dc0cc494b88be252a5c2c1e11e292e0e1848e3895fb1074a3d4647847a191a50cc1e1143127360f08afc801f106c007469f839e3ac2084c22f02110df634f837c80f701ec4e6469f871a1a7a09cc29f02712dfe2c78cb296fb4fac9c842d1804a0b4216bc02505ad0b5601282d4968f071c9344b35816e38b2513c127144d1a6e2b285150bce116400f85e909f51a6634d869903c217da007c5fd001d01ae0ee806a85a700941694109805604223f5c0250fd52bc60e38af0902700c44094691852a1a42541c1cf1751267e5a38aad0592267a2caca790b2a2a0a58bd13d1e52117c89b4213a4aa084ca7a47c5861a0c3c7d24257a98e095c3e24b01845e3ad257fceb7045e419a569c5710ade14542dd46d58daa0ccc6074acd9daa0f4c1284ac59d0a44c48a68f2901ca452a467c5951536164c54148b7a05a08bc740443d887a233c935415d803e057445b45958b2a1664673494f959a2c045628aff023a2b4a393c6e50e4d0e2e1c58bd086f30de44a74a85a896092a53cc5c5150a29e256cc5e520ad13be2778be294f311442c4858b14f12b5e5a08b6106822c6a466c69911992b261c88ab8957f4f7c5c74a818dca15449708cb0939f2ca44e78b1894c72cfc58b49cd939a53ec5a94a5794aa38ec1128fec94ab0874117822d1c9d294e1a189df16a128563cc8b7e942353645a947299d0a08bc81a431d8e22)) (q (ReplayFast.packedGroup 6 0x256e2c8858f140116064b589650b1a25c22bcc95b0af229d454d85811521301e117823d01923bfa47dc85711f5300611d8ba713950a7e74b80c91e6d030614f80c097f3388c7d982371ed908d671b8bf91d7208d47214bf9847e08cc8344ac997f22b240b582fb1e352fe682382fb21c52fb6290948280bf1eb4005805e978f196c39b4bc18a0a364a5bfd3b504e9256e5bf895a967f48b49b64647884a191a1cdc39b167d149629292ec827306f409c49d783ca275a040c01b01012b2e0f18cea95030f2467b431d866e0c7252cc0331dc928361a08a8094071534501496d96a648fc5cf44a3941a3dbc4d284a316f1127e4b68acb096e25b424f8aca8f370a9c3cd81bd06e11a76a44869d14310e660a8819e87030e641be838114b10e6e1c68381073630825ddc025146a0aec525416d82da3102530ca6107320e3c5a64a6194920e3452f494394c22d3a2c1cb4328262dba25aca3d14960dbe167896085cf160c5244163978230020a9c9a5172e0b3c5a640f18d461df416586a30efa1e74351877d0d461dec6eb80f102a60b9c1a78709026a04dc0908891096a092c308803b26761c4c28e86a11dbe0434ac2867506de14e4505816304aa10ca25ac607048a3b7c1b9c2a324250b9e0908dd705de1c3438482510c0e3b7c1b981bb24b2484a078c0f119261a8c3be80f1268a09d4173835d025212d413a88fd06462fcc3b98bc7177639544a140f19122375c9a6813f06aa03c43098a19242503c609f83550f3a47ac6eb88fd04e603c2173c2e719260b9c09f83550f390b9e351877b1bae0b9c9a288fd178e18443508edf0cea03c45dd875b17f10b9e6eb91eb0c22485c76f88fd01e30ba417380f106e52f1e2688bec870f0df45e8838716311e760128c1e82a71e740a9811326ed054e3ce86a3039e33ec9bb81530b6206725e0cbc1184a12b44d34bc1934a12bc5cb47c5854a484a3cec79d06010c0e3868709025230a2180c92d264d09d613a830106063c8c7b64303860a0c0c7bd427584ea1f1481d83111ed5126629f8498974f30445e383050612410254cca990b063402217c42f091908ee5d38c071781088e11d930d044530465e38dad2065301e3908723238530160e594d09527163c2bb8a9286030c1c18083091f6d2fee7e4845f1dd52fce5f98bfb29e23dd24e1c4310495256e906895a884310844e14bf997f214a2210c42108463a625f9cfaf1f2a41125f8c48504292fb610a82aa84ef09dc26a4bdba37e1c748dd4bd9853206ba5ebc241048a4a840d7848497974a8483d848493df02e424442b99d8e27ba0b6c16d05712f262ff83ba977f466483390c5237e38ac7e64bb788564e62505c1e10856282c2684bb59b0a122a5d1d549254213b213bc42b04ed2d960179426960b0f143c5435186a2512a576c2451bc125e64bc897b023a2632205d2d9017602fc2054a1380863a94aaa84bb8baa4c2c3d3406180c255bc25d4405880a284c24b8cc092b732e42c18d02844b089410e8e4282df0dcc172416d82da05bc771426f92b609ba17acc81061a0bd47c94a85996e017a4f7caed23ea12bc25589ee86970d2c5424a5b83ae2fca4dbcbc51372150c4db49c9817a08624e2c32328f109565da825529b513b60839243289506be0d7824a86a34de4aa482a2842b27244e284ec837308641a88214833306f40dc819890f72434152438ba092411438e904c85ef0bdc7b94379871621ec52d83788717296c1c5887a941702e424644ed98b2282424a8a0a817302e42764af7a7e21bc2576cec723f231a24b3d5190275127e24f896695cf062c09d4ad195a2543a330c6070cc1062e0c5818103812b96310814a95bf4db49cd4ad585ce23f200ec01d299d16560ab856a88a316542284ad198b6544217ccad115aa0be46214ad5a2360bd483b4ad1a2e2438417e9044959725b44b584a314f92b268238f6d02d63bd2155c2ab177e41b41888f728ea71d4c6154187830e2e8a560cac915820d041998c1095932b046028337189922de0208621116d2b1e4d2808f14912b1653c8bed197128b651689cb17b60cec5e64725a48e1c92560c9cb17b20cec5e54aa98d161bd224ccc1706663152206c4990382103405c8022945b28b419983411831295e01293d88dab1b544e58bc906762f5a328d50d0f291026204840b0bda5352227c44f0ca105de0bb8ad0947700949ba49e593ca30b415b8bb682ef2b2c572817715cd23e647c8a9f15922a9250fc0251331277e14d87e693bb06e4087819a91f323e456f838d158d26f651e808f132d253e5b68b650942266a47cc39b072a2b0201ac03527a122de97986408df71bec37e85f68f7b25f45d889868e531ca456a8ac306822bb2379c60b07b919364e58eaf14ad192e8db8f4b08da46ca1eac7bd03e104ce09983d48adf184494841338f0a04ca1eac133074b1e2416542e191f24802108c61119d107de30583de82b3132c3514133842207dc09980250efe192a099c211004a2adc0fb8aa5156625cc1708a3107aa0094108897305c204cc1bb8a31156e07dc5528ab302b204fc07c92d7153e0ecc1d483410ece0ed441b87d11cbe2ac42b791ed257e13a455785471d0a4b240658f2885c308440128ab703ee2a945598bab027e4b5c8fb82e10226063c4a18aaf155a2a7c74286e901a23322099c0250422) (ReplayFast.packedGroup 6 0x43d4028840f149e091486e9255077e512c14c82d101a2292a527ce7f242e1d2c47e902b004a08bc54f4a4d8832292e99a910a9017485c3a588fd1f3e39fc52590e7242e40ac1178ac3048a43741df880a9497009490b902b1cfe08bc9f487e30f5a10b471390f48e9739fc3a59123242e40ac117802b004a4cd44838d7f2216104c216911b2226034487a84bb8a5a010c75284bb00b91d2e8738025242e40ac30193350c164cec8858e7f223e1ae4015822f0e96119c9424a498bfe08dc3d1841f1d91291e2ff8ec9254529162ff8237083e25fe0218bf48b8f106475243f38f7249e2030ca452246032490b902b045e0094015897f29523e7c01d85e32236484488f910b0846171c1f980610f5611d43da88f1012e44040328f0a92ff09144bf4a458192485c815822f004a00aca9287e30f5a1ee4a0880969487109c88d4a41848e4ada51fc43107a528f6211911a947348f40814a378322194609b81350ca128d69278ffc835f06bc1284a31804a3a1a4c2c77d0ef20b2a4c1c0b925e910be21784889303010410f8bf492c34a4405643d58c060f523fdcb0d16de0aec4cd47e78c1637823c7c5c10b7e328a354c02f287e304a1c3c3870f1d16662cc858f1735174e1c9845a8a974a54567401d8bd2179400e94e28a7f094409944cf834647b49d044b5884a1f9a126c1fd0e5e0932259d38f0ff512be09a892c88f71dfc909439f8ec60e7a1a9c6bf2a6503ce2e98785099d02b691d8a82813b02740798a48813b02b409f809d06a6291a056c09d148e02b40798a4906a7260c23d8a4d06b60d6451840f38f0a12d2056c0ad149203cc3c284af149502b60568133013a291c1a9898308f629342938bc686a728fc259854506a503ce51f80f30f022932079c77b149e28dc04e8a4712c215240798789147912be0998a37013a291c4b0920f14822f1c2578a4d08f629243bd8789149e0ecc5938a3c88f7151c1a9409d946e04ac29f813b027e027452583311482260423d453f815a0dbe28e92de813b2584357836f16d60b3c51e835501390dbe4b081d5185502b61b78a45015a292425ac789096911ee3bc8a4e86df29140568785149102b62e28af712c2072c2e283530a9a14fc2a58a4d148e28fc9b7812b24e20f8452180ad0eee297c23d86a90efe292a1a9c35314722eec527896103960dbc51e8783190229321b7c96103962eec2e788ab10720dbc5258a4f0efe32bc526435392c2261451e8cb7149a0d4c51882b726fa28d265bc985147a25840e58bbb149e173c4558839195f32c451b498586de26125ddc36f0ef2292a1b7c6af096a1df41b78a4d12c2072c2e788ab10721abc5278caf147228dc6588a3d17764e1c04e4bbb92c21abc5dd4caf949e0dbc52689610396320640b8a3686df1e0c1b74c2b859e28f21b7c36f147912ce51f84b312c1307e5e3813295ef29244c1c983148126163c38a4a930712b44b0498192c21d040ea81d700f628f452484ad1b2d25f657b81da834b189c0d247bd8f7a1dfc4c547bd990226043c28c2b13061b1409593a9130a307c4bb8787130e123c4be89f512be0e3c2bd87bc9903320460fc787183e25f2640c9770f0a261c2a687870f0a261c362848f12fa51244b94c2b8f0a30ac3bc898c98571dfc4c589870f0e25f44e98976983f0d044bb4a53827e075c5294c13805e07c25fac02b28d907960f2920304da09ac4868c28946300946098a3097d751a426a4a99983e2a647244b39965e2c745b88b73023a2ce2255c03b17b5129e25384ab16a92f6e30583da94bb3f3c8e1831320d11d363a683da89632f6c8d944ab96be12ac5ae44a7894e12c22bfca5d0afd2cde77385111ec9129e25284a7172d12c65b684b116dd2a6620e9054952753fc5a7438795262a621c1c58f05cd0e061c1838f166d0df61be838118560e1a0d2c29b008a069250ac17f246119365fa8bf70d0a2faa24cca2d158219342a684988b27090496845758b2628542ba8b6c844b0894a574c718c064cf482d4c6d88621bca2c9c593142931a602a940c98b74dbc40d4c59a3963d5423691cc98ab0a241284c0d8dd646945944a5f94be162c2c48a4e867730bc606833b18e131366cc912320fe0bec7f34c43a3be4902620c1e300a2008a52fcb9b0b2e292219fc61507b90cd619f833516551c162f287048aff15fc52f4c2d861a4ff21c9c07b072528065008a9e98370ccc1a08c1a979f3ffc5e749cf9d7a390c17e8e7287270e4c4e74c2b966e0e0c51e438187020e1a376c6051d490c8e2fe86ec80a70c8c02942e7971e0b9c5b64c25a3da4ba42b44c218bd20f6a243d055232a0bf487942179ec6121c10b4c1f9c72109c20d8e3e890f121c7b146ed8e3a1bb2546c41b084e3a8c0238e0885ef00947c642f585ea407c17b9040937f26fc213841d22b51cfe39f85510a8e307a39fcc210e7e15ec5464c21990615146784c1f94ce15ec63a4a938b8a2a4c3c74c1981a231b24ecd39913b12c4e0128b12982f0d5490948ef91de484a608c209271d1d4660889a887270e4c3a84c11804a49f45ce43fd87fa121256ac3ab15a92e562bb8b94960f3be47a983131dc51e6656389bd1b2e26aa2c9c7990b262e6a54dc025160d061e0528033030d15ae76c856a94eb4cfc5c04a0195462ae4550811d156d27264e4848c92cb16f42e085c3198d))) (q (q (ReplayFast.packedGroup 6 0xc9635f8431064a1dec26a45c78826109c20e8fe51f821afc31495350cc21ddc1928248882f032c2118ea48707462475f841f238d0d46232919a8697185c53b86a513ae19d41a8937913910bde303865d0eb65222108c7870ef21af417b89c70726105c30883d3218608441a58ba304950bde35e85af0c220f4c86182110696092c3bf8ba3188e14d417b404d8f260124026818485cf234419140a9813a0b9c1c180a8897b26ec4dc8547178912b60768bfc867f149c19f4497884e17742ec823f2945124e3bd8abe872b2764981437b948a3f021b6c39b06da0dea1c4c1cf25b606721bdcbe116520dec5ea436d8e82298c1c4839517a102060408265027d0a264a78289134a124c4ce4289892e12b45bc426586b20d6c126c77f059505761ad835905950206085811101020d6c1ac8135185224341544081849a4ebc0e78155022212fc25e811303c22eac8fb8b6b06da22741d1819101020994144937918ce0572132c73725ba0572126c1cf02aa044425f84bd022601cc03b825f04ca341c7b38133074e0a2439b824d1012552a144c1332a9e0a2225fc1e126e512f68fb84bc86db055456f836c897b06540898111021605540e781e1097e02e465d920306e2065456f807f097912fe0ca8b3f23fa12f63bb81a30f021a52254ce8b05fa39aa22fc6751b7109d613a89ca88333a9c1199132877f06fc0c3934c872f0aec5af434b8cea4a441ed93470d4a005429485a908b10cae0128a571626154458740ff801603fa169c60313010b463918646853b09143f3429b8c16319212ec025045e3a92110c42d07a50816302802b061208cc0f940e18ec6029a030c3bd06960a641694045a42e40ac030908901c2442c02291210442188473f802b084a07b601284a911fd011602281ed21e9011603090891cfe010490b902b043e00ac02280e122161064305911b040a01743d387a9244e1f746ef91130a3a1c4c8f4912320b63c82102ce7f01c203448854045808a07b60f69101085a182c0309089242e40ac10e80e1221648ec1ed8f210026252c23a8fa283db01848448e7f0082038488580d1242e40ac10e80251a62448c3018a3d1d49011690b902b1f3e00c4070910b00c2422487a8627008a08740f68603224639fc068841900ba1e9c91392090f7e09748808205215d07b690b902b01c2442c87a8061211208740228e7f0297009406885c681c301848449217205608740a591230c0607b488080e10fb622e482d8f21266a045c89090f522361adc20d949a81c307b4880829b242e40ac0309089043a4824070811721e907b614d806121120a747909335224207b43ed92090f4a39fa0f6c29d1e424cd40f69120853b052c8919217205619ac73f429ba42e40ac0a591230c060184844821d004a0a74790802d20b61f8c3ef87b924c20a6c8808fe911e10a6e90b902b0296448c0309089043a0a74790905b0fb6489c14d90af287648b487a84750d560e5c73f429d80c2422414d90af05320a7469c9100853b052c891933522421adc03090890c420a7490b902b0c06087401281d91b3a366c1e5866f03da1f6c3ef87dd0fae498445d93ef0d1e190431f84610e72104c385911f116622c4954815b115e23d427f8f9f01ba30b43a741eda42e40ac01287a31cfd052e0f680612112485c815821d004a4cd448391211cfe104c21585ff0c4200ac02090f5104a052c15d8a4883db3c8473f80c903d9099e33a8352840b48b403f938f276107b603090891cfe010490b902b043a009474f861d0baa17fc3d391212412484412e8205002a42bc14c93b080c307b40308f21019239fa030c06122420b4435d910b0d6e448c0f682cf05761abc012832b0d461df43bd826716110cae3ec80a515f21a8a168c2d1224607b40309121004a485c815832b1cfe03245248f2121ea10ac483432b865607b2168d21720560184890802505a243d45248e7e85a307b490b902b00c2448411885ff004a18b402883bf220219bc168910b0856103c2958e7f0f46032463187db0fba3c8488d846110da22ec9548427223e13fc320815b0a2a17747cf943122250b4616881ec877f07b408b832ba2160b460688e7e83db39fc03091211486485c8158061224208c4012934e80c3009490b902b05a23c8473f822f01920cac3f1905b224601840f684312216117c8808c9f12e507b673f82d11e42009490b902b005e08bc19587e303da1ffc30580c917b64a440098f9f060e43741228aed26921abc14c82d486570b447908e7f0192485c815822f0f5a0cac87a80432aaa0e5e20e911a865721a43dc82d11e4239fc0649217205608bc012842d2a9211d4195910b129644046989123005a549447986b9152a12f43ef84bf0cda108c3fe926105ae1a4c1cb820086570144315842d081e55241688f211cfe032401292172056045c24091010cd623c48918463292a447c77090c30db62e12168ce7f06560b4487a8043242e40ac117802b004a4cd488580d11d4a01742ea87a7244e33f41fb847722010b4621680510656485c815822f05a218ac012840f154e09141df432b85a2104c52690f50e961a5c122832b12360f1439a8af30cc91d2e52690f500a218ac209840f05a20efe92a835100e652a470d8f9e85a318ac01292172056439c3a58f9f11fa202c2098e7f045e4fa43ef87fd149a) (ReplayFast.packedGroup 6 0x13348be44ed89fe0c4c51c88a8890350b428a8197235246848ce848122bd133606e80c10a5a04042bb8e0309c1130e1178bf4890b00dc3fb92a907be4174209842b0c2a4684756917d2352010c24291a70a1a130c0528313005605941178a84898746a48d387452342143433d8fc5296206443b4915f061e2fda242c4c3090a3f12261d1a10a2202941898165032e040c8af87c70fc22322202c48f06a2119c8d39145080a3f12242c193296110162478351080a468223bc3130c021b3428581b110ee21b43f288d9155222a2202c45d08ce469ca1691a9080a4174a98919d08ee120606e831120c2237c96989051d5911de8cf915e880b00dc22e8467234e101413e8293233e2ef485b44058062117423391a7285a46a418985110c0200dc33d81f50fc64b4c226919d0a2a4aa4924840502ca040a202c1e1091e52cc27c89830d8a1012226c7e300620c4c3e4435186a211ac266435186a23d3a083c603020d0afe32d82be818310745e040498092030221ec1cd1809088e10d822284ab18b412a439980420e6215fc35b057d0bde39d83ac85db00840e7839885af04aca868cd285ab00ec28e93308443384c1178efe82f71844a62414b804a267a077cbab091101d6a1b85650be2031c27d8ecd01dd0186110813f02f6018471980cb085a3f0402184311fa6104c03a80d12a763dec015814b00ba17543d3922707ee11dc94d8fc8844304fc0bd8061019610b47e084311fa638cc110953b1ef508860218fbf029505ee71988ad045e3dea065c0611c6601d476a83d31dd63dec0bd82211fa6032c15c8781202a3f7417b842317663efc176422187a63dec0bd80610c160f6c00c801500263b5477583d71c6601d426a8a5b1fba294c34b812b064a3e049fd8fe71f7e01047e08295083a2fd20f6d29d098105ee0308e330c1601d410d821f1bc23e02030c0611c65041e232806920b605ec3378465052a1aa42c28c70812f109429e40619fca009411e80971dd600dc0838fe70bf61adc0f680d11fa60184209842b1f823f74a4d8a49117222f47bd922724c2285c1b08f891fae52d4a988fe108c24f447e44061812e3bac0f680d11fa63f940838fe70d6e00dc11e802500ea4aa426a83d31ef600ac52486611f82171c08b8aeb1f922b34030846113aa3f8442d8ca883db3f9404b8eeb020e3f9c35b802500ea269a083c02500ea241c11081071f8210ac0f64221920e00dc03a80d127a252dc7e986a30ef6282a083c025065a50647bd40979fca08f40128027019208847f3810705aa3f2403480970f661ee43d487e30f463dec01e82d72a7a104c215805d00863f0216bc02500ea07b67e986bb134d041e7f282211fce18440648083004a0b547e48bfb08c63f4c7f08fdd084e0b5c7e0842b07a64d1c8618f7b09fe3f5c40285f503da1f6c005862d2a92041c276886d090214ac50c86c709c50b5e0648027047a009419685f31ef614b4a988fd685ab3f941108fe700ea117a110c0e51f82088423584650c423f4a110c6b7019227fc03ac6af1c6619947f3802500ea3bac01380c904423f9436285fb01ca3f0408b8fc908ca10f2110c66500ea3bac71982211ef63efc0648fdd05aa3f04021841d04b90b563328fe700ea3bac71982211ef619ac7e48fdd0d5e08bc06495250fbe1ff416a829905ae0ef421681171fa611ac21189e4844308842268485147e3f4a242ce331f82010c01e80751dd6032401380250cca3f9c357846b090a3f8432a805d0f5621943da9261098623cc2c886928cab086c95b44859f82182c71980751dd603244aa8fd70a6a3f7429689f880eb009471986551f921a5499a8fd301a201d47e0848508ee267203ac69500ea08847bd46958cca3f9c7f285fb1c6608f436286551f9201d47bd80250d5e186491d8a17082610ac7ee8f891f82526c45c88bd244e49841b094b51fae1184a988fe08cab01d401a8f7a80eb38cc0f0822f006e1b6c7e480751f0e1aac34a860b266a346c32a865907be3f4c7ee86a719b2306234ac0250cca38cc35786948db700dc719822f004a19947df802b03e21f7c9308fe70d5e49ac22e84611fa63f8499a8fe5149207b47e0804d08561d34a8283d88d5700943328e330d5e3b5434acfe50d8a292408b8fc08cdb012c0c287928ccb1994719823d0d29199671980250cca25cc06886c11fa5199635e8fe5004a38cc35786ab1ef6094401585ff14923f0403086651fa6109406882ec8ccb38cc3368eeb0cca028e0518a3a8d5719b4a0c8eea8d2b1af47f2466d8cda485c7bd466d9c661af47f281e90d5e00940648805149225cc3ef8fc104a21ff45ec82d48ccb3f9411880250d5e29243d181ed1f821f7c3fe842b022e241c7e48eeb08c603247f082d521860a642764661804a292470b8fc10cde188608b8fc88c3b08dc4bf45d984662fd229ec5ff0d6a11ac3f7869086f70d0459242bb8d7e29fa0f6cf8103da00941bd82bb1dd610ac4838fe70a7a171e2138fdc8a7b08ac310802b1cda1e8215dcf81004a0dec015822b0f421f7c93087db245207b42ff82bb1fce10ac08b867f1f910aee7c0802503da17fc15d8fdc83db00ac7e984251f0208ac31081ec85e30bc402243258d7e36e453f8c970df10aee015821f03e21f7445d87e30f5a01040ff81e90b8e047c4128fa5064a3f9429e82bb15c9)) (q (ReplayFast.packedGroup 6 0xfc1a881f303be180c33780011dce056c209842b1c263d040218e130c0607a402f40d781d61c24a7183190566081c78440cf85fa0c3c78f8f39032a3892000c1e91eb600047b28d09082610ac7098f410086017e1108bf480030c4c4548511089a1f6c3f18f5524524b4c3d685151c262414000800d01b63c7c5d2855d089211d402f822f19a1017e209841d1b423d0201fc10908ba00fc8da810908ba07cca16803f238600dc0ef81e900be148c28a8fcf235e00c422688a9107a0b8c8b280cb80e6254202fc10908ba07cca16803f2386077c30181e9255247a420985e523ce3f3c52e80310a223ae4219894d21320144027821b046a333ca67831912ad013e01881db27fa017c3f1404b8a5a0c4201fc1f3285a077c301803f00963b4c012804f082610ac8ca80431e1e2fd2027d42d02b64aa40658515239e141402740c5860e08cc9fe404f81ba50b40278c2d233e45e2027d42d1e1d012e01f804f03be180c0f981090cde012c1f8829311521f7c93080cf018a1a3a067c5110c0603640678afb0729033e3a18511062622a43f192d301ae1f6c40080310e421c6c36f80cf0fa9036606c8413083a4aa428a918a81b30c4c28888a90fc64b4c00084c2819f3a9c6928d23072a188c31388d525f63972062c1df03e600fc027804b07e20a4c288831311521f8c96987e111a21eb430186850d661bd46ec86cb0d92035c0188001020a03641ca822f19a213f420e80c5019e370c6e09274872b3b0473d851507290a4e0ef81f304fa0a4c8cf8dc921790fc60ef844d07430094454404b806e07cc215923b0bca0e8402543b98d164f021d0c1f308564aa428a804f007e077c29583110a220c4c21b8031107a467c8b543118a220c4c30180dd0d9a113427188a910da1a2c46c8404809f077c0f99145062210ac91d92a90bd213fc28a8fd51c5e0ee42959243009e232421d404f8d9a1f6c43693f909c63e6c06a82e88097103c00d804b009e0614050431183e6451471781df03e600fc8a28fbd006e04240158043083a0e841f884ff0a2a3f54366852d06221f6c41e843ba33e3eca1d0c02b0c0619bc00f8025045e09740f880a10fc21f7c0b28197105a49847d992c7061e1d1c16783a087e307cc92481df007e180c8a280a5032e3ecc464830f0e8e1f8446884051faa110427c43cb845e07c201fc1f3006e00fc4a98fd8807f077c0f98025285a476445487e30f5a00fc8e385152552104c2158ec5231a00c40f4909d28f500fe0ef810908ee142c21f86cd01ba0c4c01881d9079622a43ea87db0c3621b43c684e3007e14ac1f8918d0856103a0f9c10908c2474408484611d96042423081f3241e47740ef845d237611947b080250c0613ac4c0909f0902464402193db17ea454410d84cd2396140c21d44cd806e14741ef85e520ae061a240c981213e483c8ee81e9085618b495484ff0a3a472c24086cd099913ae015920f23ba180c0f48413083a4aa48c884ff0a3a12048e581f10d9a1f844688901229245ca266c02b03e22fd43ed800b007e21b4469840e8903086c6738e468877042423081f3241e477436681df0056010c20e852d06221e9c73841f3821211842328f61006e3f7c21d83df0c2a477428881f28877077c08484611fbe00c42328f6108ba46ec0f484ff087647749f3851b082610ac8e58ecb2322037429684cd00861b9c42483070f4e1f0436b915119a2040472381652966538a21dc4ff021211847ef81f3821211840ef84651ec23b2c1178603062600c40f984378fc64b4c08181650149077e084846508c2077c7b088eb20f10c46913886d07ea10dc26f41df821211740ef835111d641a20efc10908ca12040ef88eb1c91077e0848465090200dc4a9810903be485c7bb41df88ca1204a1683110bd2186483e90730a22077c82a842b2552145483780dd087651fc48287c1077221b42958cb2887750b483e842b2552145483786cd01ba41cc2888029077214ac92184e310ee1f2c080816529660ba21dcc42b006e1d34027866c825b04b470541df88ca1204a1683110c3241f42fc83e109d641bc28a81df0d9e0e5481341dfa0e641f4288813f0662107402183e1005219bc1e5839528fe409c0ef80db121224143e092d3244e1f5c3c688df0c4e188c21d86f507ea1d0c1dc44eba0e6107483e85110052037436684cd1d520c2c81b83e120e62a6429686e709c61e9c437947b107e086c6ef801d1ff50c460148465090200dca16923b07be2554209842b09fe23ac839906f20fa415429684cd01ba1b3402186e709c63aa4188830b0f4e21bc824903728f620fc0cb821b1bbe0fe43c98ffb0c36533a266c0dd005214b45d4810489033bfc90583d30fee54c499d8413085613fc7098f551dce3d6c7a0802901ba14b437387a7115a51ea202c503278104262408f4708da469c75681090a46056c99d87f7082617e41dd905c821312047a38405233611b48d38ead1f8a133482e8603234213ac68491a90a220c4c507800b021113ae7e284cd09d64172266c3d32a6210ac8ce91a1076e45f2242c5d10eae16ea240c4052336121427f84811f8a149c291851d2352469c8ce8745242e417408987951d5a01c40378b83246644e2240c48111d64172240c405233612140528481234e059427f8031004a13b48d493e70a364684215919d1d5a) (q (ReplayFast.packedGroup 6 0x529c7d341dd814618bc5fc8f6d00da3ed40848fa90cde077476e84650d210776051862f17f2388c7b6806d1f6a50b47d78061084e1c7432288c30fca1e8c0d2c27d1b923e12084ce2301463db40368fb5022e3e9c524829519fa3b72057c06d1f6a1ad40518e231eda19bc22e8e16814700f405181a51f65028e012806d1f6a1adc0518fab1c4608f40578edd01ca10e47d340af80da3ed42fd8619007a48ec057842b1f5e0f7c50b8fa71f0a0f24a4d81dd0ce222e445e823f244e49847d883610d1e3eb43a2851b00c1028e0518f7d00da3ed435b85fb1c46109406884b513be09fc14c8f85004e39d476e40a380da18bc7da86b71c4608f406881090482028a0d2ca41027d05363d887da81473e841688fae80db01b4012899b1c46032476e814d0f0e028a0a6c02516de1a8c167877d16850016002820680db388c7d7806d120e3b740648a1f084e108c7d98fab0d7a54cc1e087770df1031e01584ba80db031c11a80250c2200dc99a842b19fa4ddc7118bbd1f663e9c1ab8faf1f5208f47c281dd00da19cc0d28f7d047e053428d8fad0abe14d42968569170d05367d78e2300c21c740a68f6d0b2604fa11fc61f006e50b44aa80611f5a17f4366949306c108d606380251f564ddc0528cfb19b22bbc14440c79dba08d47d580c708d23ec43ad817a846b3b7471180270192009411a8fa908c610ac2188fb11f4e3ebc7d9832d047a3db42f99531192908d676e8e23004e0324012867506a63ecc11e842b1b7205ec7d38faf09961ddc2f989a50a8e26a2119c7090bd24da2110c6050626013a10fc6cd01ba085e2968207a8b64ffa0fac71f047e433a0f4c51b29d9077e02081e70e3a077a0f3c42719a1077e978810482131ef44c4410584563c0206fc46524d5036606889a681af037462140cf985e2b8c16489e8818f32d47d540c5848e183435e88910cbd02be209923a80d719bc5404065804a305455340538c3e106c321403f8dae1e5a016c03f08da00b40329191109a3424753803d0826014c82a4065800200fc235802d08da045c8dd884d0a4200f42008eb920d2104c029c603077500b601f846b08da000433d80af00ca014c01d806b022e46ec99d85230c321a6c8348385235e46d43668503005a1f6c3f0886d11a224040629164805b18042358c1324da086c11a949f05fa0074016406b800211b423580af00ca014c035803b0c02464499d8523231a186434d905523160a5428180c7182649b410d821f0832121c00e9092818f1b3423691910fb61f8443688d11202456c062c1951c4a00b4a6392571bb102d622680b080d73ae408b8ea680cb11ac000806b00ca11b40008511018a045c8c8918b2a62159428a80b520a90316235846d000246ec8d795310aca145483480b5974a283c06d802c815f470c08b919480d746d408b918c80cb142c06e8a0f08d600040328117242e4152032c50b01ba283c90b906880a73f3c08b8fbc807f00fc90b8efe807f000401f8f4f08ce3d840298f5500bf1a6c28a83df002a005c62f405380a63b9c01f8f4f08ce3d8430181e9000219ec06e805f1eca148430a8401109a104c00b8e131eb60fa428280c51e5602bc10b89811e12019417d8e571e3d0196018806500d502be018922d1c220ffc2ae93010d8e1b5c6798f1f10ee0bec3f2806b83d20884a93406581ba387202fc0531dce07a4000867b08ee1574708821701b222a2029c03f1e9e119c7b08001241e3d9401d8523019e4cec34d8f5500a6017c0ca8f1f01c61b347098f5b0056140c03284e50aba16d43bd85b880cb180c43b886d0fca23641dc81f480bf180c79c87471eb6384c20293f11191014e2f585e91e9e119c7b0800101d638943868195167e02e4181403f8002045c02f8ee70076483c7b2803f00ca0bf4184830f1e3e3cac79c81e700d6148c28e80af0be202d494e84cf02be06ec0de8052816b031c22c807d246502be1b4856d018e48ca035c117241e3d9417e8f1f13b200ec63280cf1c4a4c0c2f48c0b018e0c0a032c1171e823d6c057920f1eca180c03580650086384a035c60309fe148c28e8f611eaa1d14366840511b2238443687e509c600140fa4065822e3d047ad80af0792123c0f481d91a8210d463287751c26179c2f48413005617640fa8f2b0fb61f8c3f8922724121eb41fa83f901ae11d42ed86231e3e48b422b8f1300ca01ac3c6825901be02d41178cbd08f102be295852d1eaa147497b85e918c9017e7ad8001022e3d04709804303d2107402f88470f5e0884668405f8c06000408b8f4100be384c021841d20be123c0f484350cf6041430d85dd0c4e189405783f50a5614b42978f5526063c7c17d80db0212200416e8321102a2164238850f04424ff2084c03101f207a43e087db184e07d459b82170c2a0a12057c1171e82384c021841d03d202ba082c41d0086180c0f4867b020202be23a922d042e130a02fc0310002045c7a0848f0c0635046a1867b007e017c7b2831311521f6c3f087df0fe2489c468926101b23d5428a8f611eb61d1448185df0bba1b2c364868f0d6622d442e80af0202384a057c43508ea4d04356922d015e09647894101808610741fb40d9889a3d6a02fc4ff0a42146c7b08c591eb603742968e13018215dc2c784e11c06040201fc1e92785000633d81df03d200fc7f1810908ca) (ReplayFast.packedGroup 6 0x34a448c81170cd6375210ec5c30b8208743f6429789ea13e42d394b283d31ddc35140c78e8a14346ec4009960610c44078413085a02cc06380091d123a0c2358e04818f40cc779846b20710026004914d226a010c06386ed228e07a48aa40098056180c12e81f10012010c3f1912f07e63c92101d34d091505de5cd8bb116a5033e08992f6815b02b43c281cf019e04440bb818704060a5c3c4901507320b2c2158a2724250a5e06781770222042c3c2818b121a1e249094293836a062a146c1130fed080e06787890f0a044408581cf02ee05fc0e081b5921a484a0bbc0cf02261fdc067813502660444089936307bd033e06780f38f0a0e92067c13f264e1e240df80cf048a3e72067c0ad264e04ac093882b027e485c12580cf043203cc215932104aa55e45c640f3815a10cc07980370ba22a0a079c0ad0866131499381bf0f1205dc9938127242e092c06780f307be179c41582190f121dec0e781e1150624b42d383ab08a60a344b341778f0a2ef43e240f3837e06ec0e78acb19a9033e90b824b0f121e141069212815b073c06780f302ee110496d80ad0bca251a079c1cf019e03cc0bb934d150633f4246417782261dd2067c5a7052e16bc3ba80cf02ee073c2d785a704064b6c95483d907ae100495e83eb0bca251c546918b083a3b02067c781019e05dc0da83bd0b4e16bc2b9877b039e432c1498c4b02521ca49938ae7055a042c088890d0a862ee415b89ea85270ef486586d5055a150c63e89eb17ca0a4c63a42ad9396320c4f98c8905270e440e482f6819f06d41de85a70b5e15cc3bd8c7313d231bc0e4873b0f02033c19d90cb07862f8a067c3bd1896033a0bbc5af0b4e15cc3bd82ad052604fc993833102520acc040835b09de05dc3fb83d7257a2b647fb42b3855a073c2d785a704061dec865870307d64722156c5af0eea073c2d785a704064b6c15941b58b4e16bc3bd81cf055a1e24149813f08824c9c96d8331040604a40da82b387ae4af41f585e5128e0e0a0dacc2f186230e46198c0309b206d438b8879183a239404094fd186d0ab63c482ac8407080c9a684f6852f0a5c9b742ad855a4dbc2d782b2855b16bc15682b38f021502156c5a7052f04ac0f081cf264e042c0888181081a14e42f78e68852716bc3ba42859ffa010c72641c593ce071403082fb0089071617e8914838702740e281c3132d09fe686802b28ad09f69d484e91ff109260128b0b072e2662123caa517622aca04ac7830efe025211fc2ad0a7d025616580952425025e04b8fb2846b0b244d541a59c2a18fa059c23f050a1e140128b7116da09f40128247163a09fc5978711034a266c1248b4303920cc410380b313a602745b3944316d1069611a81a5052e08341498025091e1de4362878514ee0a2405f8b84852f09243bc81a5271e00943c2828916da266c5a181c916e60a5c3bf8b70852f009412383311686081c04e81a5054e06fc13f8b2f03c24f545b3810f264d0a4e012899b04fe2cbc1238331046a06940f0862f0cb2195c122832f16aa2dc41538711017602dc5d78b6d14b64af2142c24706b608d213fc235069e091a124c23506aa091e11a81a5048e0924104823f04a2196432b862f0f0e00944cd8b55165e2dc42be8711175e1e145b6426b8f0a26ba123c235047e55343c381a5004a093c1048247091e0f4c15f857d165e2dc4135827d8ef22dca135c025133608fc3c38b4303921e145b693d5040e2d9c9aa809c848f08d40d2823f2a9a093c10486c5283208fc3bf8787004a266c2be880e847f08fc123425983ae217a123c0250b0508fe11a877d118e1e243c181a5270e009411f83a316e22dbc0b18b6d165e2dcc58e809d27921c4419b8ff30d6e4c44393423f846a1df43c181a5270e009459c423597ce1e1c43142078b223b3a0d2ca3b0f0e00943fd41518cf65482098c51b0cb2195c3c281a502a219641e986bd0261069632c83d30a421af48ff87850cb21af4707899b13322694252864a82a34b7c7c64131a0b214843c286bd0a36196432486570c160f4c1ed8015184a38440a881a50be209ac9508131092231147c641a583c2196432486570c1617dc66e8a0482a31e441e991ff14a9042623e8408820f054444640af852e4b1200ec241003a4892051d44b24864c82036c0971f6602bc99a8fab00da3ed40838fa908ba19bc0518f6d152a388a083ccfd015f3b7471180a31eda01b47da95250fc61ee40368fb5015e3eac0518f6d052a49e40048603020e105c7d74107814608bc7b640af81463db411780971f6610c43ef92610fb648a40368fb501463db414a8603015e3e9c08b867f1f5102be3f187ad01463db40178afd1f5d025e0518f6d00da3ed43178e2317f2025c7d880af1f56069476e905b020e1f6c1038fa9244e045c0848a351f4d06960578fab012e3ec40518f6d1c4600ac3178bf900da3ed430181a50f421f6c3ef8207244e498491d93e70bce01843a2922f1f52045c95289fb1f4d06960518f6d00da06947da40af81463db471180af03bb00943d140af814618bc5fc806d1f6a388c7b680971f62119c35a87dd117642842ed802518c5025e051862f17f2388c7b6806d1f6a07747d580af1dba025c9b2905a815f07747d580af19fa3ea20eec06d1f6a1adc0ee42078fc61eb40518f6d1c4600ac3178bf90856))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec3058027001a16fc23183d307ae4a446fb8d791abe145418980d71bd109ee0348019001a170c2df85c10b7a09ec2fc860b0c3237ec6bc871d046e154c43f8885245222fc22485db0c8509ee00c85c10b7a09ec6f482871abe155444188950567022c6fb851507ad0a1e28e83dc84f70064ab992911abd087623684e683bb170c2e0821d108609ec0ee8dc284f717042de871d2872154ca268dba843b17042de8873110a35842a9871d1bcd04062e085bd0aa9021e2098019001a021c6f8842b086237146fd8d27287217f438e92271172014c10d8237261235e2043c413001a170c2e08101085610c46e18def1a4a010c1fa8843108221cc442884f1c02374410e808709fe140c2868c651bce1a6c6fa4087886235846f3805f010e11b46fa421d9bde17042de84f10aa90406215800d02021c7420985c30b8216f410e827b0aa621fc914886d1c0235846db8dbb00be021c2368dbe84f700342de85030a1a36ec6df805f2a6236dc6b58465052a2db43c08b70843b040438e84130b8216f46c041b19ada35d402f8d70820310ac6de80e51a3d031614a87a2810f17042de8087098e13141598ca509d23272043c5c30b7e17046468c8f09d2322a023c5c30b7a0b8c26384cb1922024450440198202244c00c89230c22011c0068087123e01a40d8827b0e321c74390893b12661af42168773018a3b7c48b8245124e24c410e893684f7104c2e185bf0b8216f42a9887f110248a446d8ce5089224c42eb85df1c6a3d5a0d8c4ff0a221c4c49f41018c22011c2098019001a10ac21881b1020219d414341b1886210ac30884130b8616fc2e085bd036236f469a8dc300d21c7413d855310fe220491488db19ca11246c185df1eae1d04191427b89fe14443898d508363170c2e081b1287207761fa80431a4906c630888431082489c442884f1172339413d81b103ba362a0d8c61f036109ee6c381dd8cee0a1a0d8c5fd0c2217042de871d0aa618f427f85110d5e1c4c76f8d4a820317042de8dd11b6e373438e9439108622142a984ff0a221c4c6a9408b8b7e16f42319562808f021c00c800d0b7e184402381010362077448f893b011624e4861934707a6247427f86bd124e204c93b892483bb003400c8047010e04040d880f907a607741928d7683bb0c4c1d086110b8616fc3ed922903ba1afc6e8828700d219a422441dd8fc223443ed9229268e13fc3088db90d463b7c3a086f10e321be46e88ce51b1506c64918d4307a61afc1a992bd07820aec69686f909fe1d0410d83130e3225f2080c1010ade34aa080c6110b8616fc1e99291127e35746a98d490d7e0d4c15d80690c0a3b7c334821b1a96112413d8b6510a9011e0438019001a17042de856f268e13fc0238d531a1e34ac05984631ab6430c6ac8d570e3a109c2d04047801a0064043934709fe0f4c30885bf0b7a011c0808267036235b40ee8d7484cf16fc2de8d191a420776231859a83630c4c27f95650fc64b4c0d88dcf02d6040a0d8c5bf0fb61f8446892290b8601a4ab0844908c6177c0d98dec820334dc6968d0b2aca1f6c9148ce51a5e19dc43a8ede808f003400c8087268e13fc1e9953d2186011c6968d3d1a76040468540478c2200342df8047009e06c40ee88772ab235b2027c5fd1ae2378c11b8313084e013a0eec5bf036221dc43887cb0fca213c7dc956519ca35a47318d6482031134ab2408b8b7e16f4231956110a221cc44b808b127e144cab1408b87ba147427f8d611239021e22f877902f5019e2e185bf0b7a2ddc2648b8e808f011c68e40618fca226a00cc0191b921a8c030948526f20b1a030c025014a16fc2de849280331e146e480250b8616f45bc93790f0e2c3a006c00d1bfe077400c89071a8d006605981dd056e00346ff82dd1baa34a448c81d900c23634a1d8dc70c220064043808b065a099c6fe4061801a37fc308806703b2006616e8dd51a52009c0ee800d1bfe24642e185c10b7a54f42b79347022e005400c806109fe371c3cf8f0b0792010c17b83031bd6159c0f68df30c36040420e8a248607557c06e866685ef246408b8dc703ba00346ff856f00c234a42de805f1bd603046f942dd83ba00346ff85bf0ade18449a383d300c213fc6bd80b308c637e48618deb2abe204c4388db5109e398c18141dd9a5224640ee842b1b8d077617b8dfd05ba35ec2099439108e1f940ee42f785ee37540068dff04ce2462181cce51b190bde17b8d4705ba35ec48c8037177a10c46948d8d1bfa00ac41d884b19c90bde16e8d7b082624642e0802f085610c46948dc71bfa08dca1c85f3108e21043f2884f0f460244ab042dd9232009416e82e38b8616f426584c716f10b760068dff0c263b7c6c686a10cea37540128ce510aa1fe447182990d460b1e3be9212856716fc2de8b8f14460b1c67f400d856600346bd843912310b46439955e8567371c1598413001a0ade1e98d7a856734a41598d470b86170402183f5244e22e448c9335251237f2159c00d1af6246451f80e51bf90ab601283ca801b34a4015860312320ab46a393351bfa08dc00687db004a07c2006c919266a37f42e185bf0b82489c914886d1ffa371c08b842b1baa4aa43378fcb089213fc230800d1bf2138428a8dea855b34a42e185c1055a371c02182b30fb6489c1fa841d1be50acea928d28855b) (ReplayFast.packedGroup 6 0x35c18988eb1aed013e030802f001a16fc2e0804f1ab2378c3668d61079a21dc6de87e50856559404f8d72809f01840179335001a109c0a681dd10fe10ac436809f1ac2013c6ab40a19a3a00346b0886d11b20282057c5c10b7a1c742ab40a1801a1b34030802f266a349468f8d0f03660c4c4758d1080c300bc99a80370032003406380cb00c237ec6f780af0a06358443b87e5040a23246d28db30322028409a81372a1901860179335018e032c00686cd242e00642e185bf0b8217f40ad821d1be235cc6de81d90086187c20f83cd1502141c33780611bd9087626b8503084e07720adc02f00320034215811702b61dd427f8d6110de22040a68dcd1bda02c46f8414d8b8216f417b40cb801a1b3401780191a4a347c69385030e3a09ec6b08d1710da10ac46c815b10a63482063c02f266a031c913814d0606104c21580cb0b4a3492065c02f018e489c0a683030a3a00dc1ef85e925ee2edc2158413242e4cd400c800d03ea37140658dc283eb170c2e09566819703b42e085bd287236f46b5871d1182032a0a6c02f266a006400685c11a3a37a46f394011b7610ac08b815b0eea372c6f284ff0161031e0179335001a17042de887f018e378c68e8de70e3a109c2ad40c7917221fc3ed802f266a00dc00c800d0a3a03b418183df082610ac2fc85e925ee2edc063814d03ea032c6fd8dc50e3a08dc02941f5805e00dc28e83df0bf20c0c2158413242e4cd400680af1ad61c740fa810500a6359c6b1821b099905362e085bd18c23492065c8c914da36cc3848c231b1d031e01780370a3a0f7c2fc8303085622e43ed9217266a00640068d1f1be237bc6b98dbd119207d46d78a371b4502d62308fca806700cc9e840b188c221aa057d2171aed022e2df85bd171e16b45cd4061aab63732017c00d00c2022c017893e811714444894087908a5592017c02712460184017800d010e12b448e40878a06244a030c02f004e248c00c8921001a00dc043891d1ac221c4436884f11b20184291893f20c2249406581971262339405740619ac221dc3f280370b7e47a43fb80610c16249c23b893b127e064c712893d184624d2043c02f004e248c01b85c30b7e17042de805f0a2a25541ec85eb010e32fc6718cdf09e6260a043c02f004e248c01b89550c1624ec28a800d0b86021c3c08cc31225021e28a9249006e0f6463c8296805f24e401780191242003401389230e8a022c30586191276249c0438912811748ec045893b2476104c3a285bf0b8216f4489871d0aa6220c44a84e70b3e11840b280af9f0e247a045c4130b8617042de842d122624f4a0a8916810f24f438e85c10b7a109c11b8553110a220445f88db23c100be006850d1225009e013800d003224840178939010e485c49340879226021c48e850d043a226c44b88990fca232c46f882309ba031c49289311c6224d2017c027001a00644908913010e24742e185c10b7a017c28a891f0cde1194700885124522214462802f124e251420980af124a022c49f85110aa9022e0768f70805f170c70088550fca1eec2328087123a00bc14a80b1286a053449f4087810e24e4489808b0a4624fc05a892707a6104cab9408b9226140c6b0886f110217042de83eb08261552043c46d15c101862e185c10b7a0fac6458c9d18f23262013c2b3058e022c0138087001a0f4c15b830300c235246ad8745043a226c44b88990fca232c46f882309ba37640368d4b1c62353a030c00d004e022c163808707a60acc15b830300c2135c15d81b101621f6c9138ded022e36fc2e185c11a42010c20e83f48577022c013800d0b8216f43a2846d043a226c44b87e5119602c426e8d651c220b743bd82ba80c335b46e78d53043a018405843038a3a1dd215bc3d309ae17042de857302b6017c28a81b11aa64af40588dd11a321f8c44382b705ef1c74213855285670b1c0458027010e00341598dcb1ac221dc43887e5112a08746e7815b07a6354c0588d6c85670b1c0458027010e00342e085bd022e0bdc18182b306225374652846d064a36fc00685291bda511419043258b8216f42d582e28623045c9de83108567170495e83eb1bce0acc68e43118ef6021c0458027001a170c2e08311191a33343458b74864309ec6fa431187a617042648311064227e4510868514390c862e083211956326465387450b460b346f28d75253e416a190c08f151e1a1454543118b4e302a181c5c30b7e17042de83030f1e33b466284c919de1a245c34303822e537217bc3d3108e210c3f28873112e358410e81b11bca02c40ad8d5685c7256454442dd994213a465542bb85763272163c02708ca02ca15dc5bf0b8216f465284e9195905360b282d48117021c00684ff01161dd4503408b804e021c006808b02b613fc15b85110b8625145ef805f1a9213c46a982952afa05343d142b78b8625140ad805f1ae635646e6814d0161022e27f815b07d6022c2888de2856750046dd408b87d6355a013c019004e37c2034c0690b8616fc2318bff0115009e00c80271a4d09ee2e085bd08361c747cc9438804f0064043827b004e3714143c5c30b8216f420e941484f7006400685110a1a357c0ad8df6804f006408b8dd31a4e01a400c8087001a170c2df827b084e37ec30580270886214443988971ac237a414382b31abd009e00c827b084e)) (q (ReplayFast.packedGroup 6 0x62035c011093a170c2df85c103a6066c0ab806b0856131429d8cc480d700342df85c118ea3e0c29c403f802215cc24e800d0b7e170408b803f03a6066c9578157098a31d47c18536807f045c0088573093a003430a85bf0b8216f401f83d718fe0dfc63b403f822e15cc24e80198a7615cc2df85c10b7a33b44b28157098e066c67a8a1b03a20b3c6284017805e0184008800d0032148468487f7109a10ac00a8017007e10d4035853500ea13142d3845480eb0184017800d0dba1dbc2e085bd060233e41bb874f11f605c42e085bd194a259423784c70d0a33d2035c00d0e821d843b28e650ef609e4045403f801a16fc2e085bd007e1d949ef877b125a14dc676403f8b8616fc2e085350d06027c2d94017801a213400b852113c216b45324019803a356c00c92171ae9006600685c11a420094064822f142636fc2158ded1f0601d2008c00d003a01ac21584310022006427f85210a3600fc6878d171a3a369c013403f807e011c6de8085aae636ea023c1f5050e210c1688de2807f003430a85bf0b8216f46ac8d511aba356c6ab81f5079a210c3638885112e154c2cf871909b50066008801d00d610c421587f723ca00fc6878d511aba00646a4403f8fee10c4215801d007e011c04280871b8636a411b85ff05220c3407f8bf4810f07d442387af00863344603805a810b00343fb842b1ad635cc143850f090a35d2023c7f70856003430a85c10b7a011c6b58d73050e03040fa850f1ae2210c6ba88850eca156c38c942e808f10c42158047108e07d45e48dc2808f0034218842b008e370c6f782870a1e12146fa40478fca1ebc11b80c5008e51ec6e24047801a011c1cf403f8fee10c42158d251a22345ca1c8807108d004600e806b086210ac0068615010e14843fb91e5011205a40088d251a22345c68a94390eca00fc42385bb1a261f940ac82fb24da349a008c169001a148430a80111bde35cc6de8daf287208dc01f88471b2a1f94a33401182d200342b99573002236ec6998da8802355cc1e4828703ea010c07d884710821ebc427805b011e0214ab0801103b206c2043c4310856007404387f723ca02240b58ded1aea34846df8df5046e0a1c07e827e8113170c6878d511aba35242ff8237050a023430e4087885600342e185bf0b8216f427f851b010e343c6ad8d571ab2354404483151a9e035422289d923da33b404fc4c5198901ae00686150b7e170468483d707b63e0c27f801700d6021c6878d5b1aae35640448d4f0dae111417491ed248631d2044c5c30b7e038ca63831510e2354442781171aa6118cab0408782d637b403ad5731bc901ae0068d090b7e17045338a69277a045c2b44061805e007400685bf0b7a24fc030806b127205ac03a8a6b035229a203ac01d127205ac00685c30b7e01d404381a914f5021e00e893902d600342df85c118f206a4543407582d6170c2e085bd14fa4e0c544406b801a148449f884d0802005c4899573123a017c66d891f07fa01ac3bd8a6480d700342e185bd0b7632443b0846512410186489893f003a00342df85bd00c224e4ab9891d00be083c532891f12424f7c3bd8465195901862b98a82809f11b4059402fa41e0032013d43903ea349200ec00d003a483c695401d803a13fc491800d0b8617042de85210a3634fc69d8d3d2abe21bc4388881109e009c69b86311a8a342cab985570826109c38c8d430eaa0ad4a4a4027803a34f427f806b1245007669e801d1a7e143c491800d0c2a342c1438d3508560f5a00ec923001a342476887f7082610ac68591e31a8634b469a8019846e50e44fb94a6801b0034013802f003a013c69580190fee2f7c6968d431a1655943f188871a7a14440a64019804e007400c8d45005e003427f80611a76145469e8d3f016234dc035c1171a6a0a1c6854061804e00740278d2b001a00646a285bf00c234b423b80b280c300bc51f806107a5013e0138019003a3514017800d009e34ec366806b09fe148c6b08d3d1a7e21b43a288d9064651146a1406b803a009c0278d3b005e31b43ba8061804e00746a1802f001a10ac69e821d1a15013e28e8027003a1fdc6968d0b004e0074017851d18da350c11b8027003a00bc28e8c6d1a86003400c8d450c020c0c69e841308561c7469a8053244607d200ec02f003200342e18037266a018400e84ff07b21fdc1ef8413085617e4503957d09e2013c10e871d0a22357c6ab8d491aa201d40ec802b046e50f430f80431aa61b84035401d80c200bc99a8037001a00741ec87f70856013c04480871a4a09ec68b40899aba09ec6a84087850e370c6b580af2b025592027c5c31ab237bc68f8d73010e36f200ec019001a013c28a80a1003a37c46f680b11b9a347c01781171b7a187c00c8df10b863ff420f92271172022200ec04f0a2a0284030802f0032003413d80c7003a356c6af8d510162045c6a9401d801a053444487e510fe48a401b802f0032559400e842b022e027c6b68d79016a35d200ec00d029a220446d945111121f94ab2871d084e221445f810504f600646df8dc51afa35ac6c88853003a125c6cf40c7801a013c28a80a104f6345c0278515005e006400681171a4234640588d26814300bc99a8019001a37ec6f78df50162374408b8dc3050e3492027c061005e4cd400685bf0142013c6ae8de70052) (q (ReplayFast.packedGroup 6 0x1a640bd415ba37a1d1c8df414d86b604c615f801c825f00ac20980250f4e1ea491387dd03e217542168431226244f402183f7092a02ca087c1e12a3a18a49b7410997da1d8453b40f585fe0c4c1858413020a1c7428881091de23bcc77680f51df61b3406e810f1dee191c2158ef8821f187c10b41098616104c08280290e3a4c2410d9453021210ac7928e191e0904263238f071c323c9a082c22b03bd040638e80310626076c9b387e10bba23440d940ff845a0c1c9f440fb815e092a071c0e303aa1df49ee83770f061e241d1802515662ae455b8a01154604a439e856126d62ab2071c77d0f061e249ee81e11316261c4c6897701c625e44bd81290f9a257c4b982af12ea4eb44b440e3874625cc343895e81af0724a6540cb8196383420a8e088197108c20e8f3e818f46dc83291b31d6a46ac8dc802b062d03165da8202815f193c32c9291027e196476a82450d86009432b86590c5e1e143bc8787015e383c7f584b3065502d63a283d4816316044ad8bc3145502be4c889991352265c4d28a0d1355028691682a4813f10b45ed4091886214fa045c9b314520d0461d4089801a0292043cb49169a2d444cb890f169d0036006898480e704d434f400380062742034cb4d0e4a2d42006c00d0eb201a2006c06901120fbc0e781e100e605f4006808705d63d9c1528c54810f05f4088810b039e01bc486808726ad0036034808900e61de404581110216044c3be835b001a31a44868166811705f4088810b022601a41f781cf0eee1c14128834f001a092c486954a80e701cc1c4408980e62a0c0858111011204d4034811306b6486c045877d10f61de4909408b839e1fcc0f2408980d21d640888073039e0784176801b26e501ce039920f00d101ce04480690eca01ca044d42d00d1021e0978c5480d32614034813f010b044c035d21705360942034c0850ebe01ac0348a82810b01ac034830080e7066449681cf15cd01ae03583a700e62614a5b834f05c901ce0398779242e01a43be877b004a484c3ce80bf09465242039c7790efa37243e2406b80d61da40428073010e06140f080372405021e0df8069264d02163bc877d077e1f12035c77900d21df4035875d05624bf43e28c290fb101ae03587790efa485c034877b0ece03c45f582b905561e72034c069010a1da43be87790216044409a8292810b1de40c4877d021604440da8a1480eb1af4307406b86b62612034c0690c221df43bc8edf0f8901a60f0877d0e261de40879212805f1d4c0178095066a2a941998aa080cf062450a4063934a0b245594061825227d2017cb19153e1d4c19c809516290076099865b0a7d005e012809c801b04d409b8a588007003430a801d002e000c6de80471225007601780170006003400e8615006e48ec41384130a36021200ec02f0006003430a8037008e0074209957300c62472017c01700060034017893f1aa21854023c42b2475009e3aa806a803b003430a923b0005005e0068615003a000c8f484ff0a36005c6f1401d8006003426b801d285a18546f6920f247635642098509008e347a00ec02709fe0072013c06110de20fc001800d0c2a019c99a923b0826009a033c2871279018600685c30b7e1704aaf84e109be002c2ee83fb10862214080841308360cfc001893f266a357200ec0031c42003200bc2871a3900465638b6c80070074008800300d20184006861508260f6c00a83d70a4213fc7c1833f00ce021c3bd8017093a1e1466c8539014e281403a878f08b207cc6fd406980d2244a043c087127a109c49d40878826003430a83d70a4213fc7c1833f25be104c2e080751a4a37d46ae841d07ce370c0848dd080eb104c213841b1a1e345c084826680d3003430a841307ae148427f833f1ab2347c6f68def00d2107c6e681171b79019e030800d0c2a004420983d71f0600742df85c10b7a019c6768ca505c628cc99b870080cf003400884131f064b7a030c00d0c2a004420983d70a423e0c19f801d0b7e16f43c080610a7209f424e8cad1522023c5114061803a17042de8a1b194a023c5418a88807f0cfc09f4003801a00442098003007e18542e185c107ae0f4c7c18bdb0a420054397806100ea19e4aa090590262019c225856b16ea06ec29c4075801a18540018011082600fc1eb83d31f0614845ed80150e5e018419f801d0b7a11648f6878504da41645b68a83158d0186008841317b60054006861507ae14847c183d3000600fc2e085bd0cba1be4314862b08b2115c29a89ed23da2fbc1378b8903521e2423f87c4807f1af43aa81ac800700340088413003a018401f891f0006374c35f876300d7433439786f88007003419f8d531a12373c0b580250b7e16f42368d190192000c3db87b9112e1f8c2ce952509fe25146b6403f801a104c19f806b1a1200fc6ad406b882600342e1806b1a1201d427f851b00d23794aaf8871109e38046728df71b121afc6ee40759d860032035c00d0802003427f852100d224e2030c00d0c2a0044209833f003a34241e983d71f0613fc030803f0b7e354c6d58d6d1026372a030c5bf1aea356c6d888131bc900fe23180b28033024404e40178b4e055c0e9819a80230184017800d0b8616fc2e085bd0c2a004400b8573007e01ac00c8c7f18d631dc4a484b902ae13040cd8407189d00662b9849d0856) (ReplayFast.packedGroup 6 0x182c1af40bd88621ddc03a4091a42e117c0a2809109a209dc00186a3112210ac22f8c49017a270c0dc87550eba03c20a3c30905e105163c2946882131af4a3441018c0e219a039c14702f605147a780030436009430884130d4602cc53b8f570efe1e140a4809d00e631943fb86ff1dc63be47a981011e9501ce059817b004a07840848f4d2686052c58780730549052e2c68b94821319ec2b981090b5611cc7a98f4b10ae1c744528b99172626a45d081cb27a505260b285991e9a16ec2db851502c20ecc1bc8f32828f05147a78611119a0094308845f24263b7c7a182991e220dcc4718e190fe23be470687db0f45051600186110d7a0a840b3413d8cc602bc32e41238e8a458a06cc0250d720362026c04d299d03ce3f9887a81c702bc09940a1846217fc0d2409b96322c8c6cb8b2880e706f44ee4065883a377a031c0890d45015e23580b280a702bc001402f86c2488c0294003805e1e0c02b86af005e00940798a9d0582018c55980030a8e15345578aad03aa4a549948115021a2df4567936e8007018c017802500ca018c012897301e62acc0e580570d5e0b0464984b7102e2a843728003005e0d349ee80e306ee080404e4003804a018c02b86af192603cc5598973096e072c160802f0ed6000c3be8ab901364f2419880e30139000e3b8876d0ed60094031805712e603cc5598bad114623a444f86af058200bc518800300cb1df455c406381e6009402b82cd134a1abc1608639153a07ac0178991068607544c289ab0dca018c04e80650e5a23b447288a7101a01cc4c9834d275a04a434f92c280e707540128711023a26541d1892902aa0f1c16c904f063e01cc0d3819d0ae6172a032c02500c6027402b82cd01e6269435782c10a8e15344d0944302d5018e0128057059a26144d5802f1322075435782c1068603cc4d28639153a071ca80859114060e742a387cf02d6268499480f9022a04340ba890d028a487202bc02f004a015c3c38ab480af00bc02b83c50265015e0178783004a015c0318b9d00ca2ccc19e8985173e0284494809d02462a745678371037a0a9a091c0250f122e5c592950126de151c5c540a185b200940318985173e00bc3c18b9d00ca2ccc19e8789172e2c940d186e525be2e2c9c692391cf90196017834d27b9018e3c3802e80af00bc3c3802f004a015c04e800d0f062e7459e8b9f02662c9408e834d1665015e017878700ad01862c780b280af00bc3c18025153a0b0459e89a7028e07540798b9700c2128c03180570a8e2e2c059808f25aa05ca031c025134e24bc495802f0f060b041a19361130a2e7a030c02f271e152c6074057805e00944d3892f12561e0c1608b97130a2e7ca808714805f2614165877f059600940308185004a01845a8805716a61534031809d004a29bc017950080c700940308b5116a6015c4cb81cb0b12153437180a1091e0aa40f08a6f005e205c2e4839b2a362cac59a8b49275a4d5c220406180ae00940308ab7157200944b981c90246019403141238f0a0b2a032c911115620e46588a6e80c30b2c012819902d20d140be8057004a1534a198a6e80af0094017806100ae052c050848f059600940328ab71572048c0d4809c8247009455c812303622aba091c129004a4dec921812315610196030812900ae052c012816902fa0b2403289a126f6490c4d1812389ae05244fa809c80cb00940d6870f01420b2c01284cb015a019404e81c30c7615244f84061804a015c050848f05960b840c48061024605a40be82c9134204f403184cb015a019404e81c30c761524395413d839a539a091c06100ae062401282e1156e2ae45578123027a02740d8c0ad035b018c4e98a6e827b028424782cb004a081c9718063106a132c264887d00ca0f8c5554061804a0b8402b814b0142123c165813d013a018455c81a9840e0662030c2cb004a01840ccc78500c506260128aa10592264a09ec113039e0d7409e40618142123c012817d040e510c04e405782960284247802516a22a944cb8057015a044c5a681cb14221734451881100c20b84595818908822d220c4c635044e4f3a02bc0250596015c0c2c7851699015e01281c3013a265c5528b5316a2052c050848f05963fcc44f888b030a08f411c80570c6a01945a484c701662d1409988dd16964dec1ae41858142123c012809d03862d444cb8aa505960614032863b08520f8401786352645061601284c7016626d45a2417d804a08d45a94169804a278c1648b5081430b2c01280a10f0a0a2416581690552093436286d3277505a616587850d7a261405082a9004a09a453b828902d24a82050c2cb0efe05f41548133065e0cc416581e1004a26143c280a1154a2ae45598207013a4c9c03993ad06b902860be813303f20894154832f014214ec02892b119ae26140f0802514de0614039851f07662b420c2d32707660bd2050c17d026607e40c2822505961e144c282a9065e0784012881b014227d499092b100a209541d9938b04be29bc9d582f481430094165817d0f0a04cc0fc818510360894315898505520cbc9dd860b0cc60f444fa809d0166166457f944112aa16dc96d934d014215c20c2cb0120c905f616586c505961de4059817d05961e14012802f268a513c5598ab911f21634123417d8d7a0b2a0b8c02b055905ae0128a7482d3)))) (q (q (ReplayFast.packedGroup 6 0x662046c019011a2dba04cc36b01324d42089ca79119e0522088c049264d042e1a78002819f02b40128b4c8173012409f408980920e22042c5ed089d01e632d86f280cf1dfc04440498006042c0888085026a01240c5890d03020d3c0ce81cf242e092caa585e52675012602481cf010a04d40c3819f02ae4bac1aa835b022602b4012800d06da1c0c0b4857522e9012614681e1021604440428067017224340bf8191032a04d41ad819d022602b40e7800d049606bc0a891f1009217bc29d9357019e01e42ca87130e06416440d857502d247520cec113033a194c632419d8226044455e40238046082c5be4199871e0e3404e41898eb201520c2c073182d05f65eb8bca81ff009407f41758eb239020b9c737180105b62e2873e82c7123c2104153803226a4049896e82a3073c625954a82932b14228403f829200fc39b4147875600341d440fd8c0a180c8e240118d46484c001803b001a04843ce80fd0412051c08c887b0cee00420a3c10d0e2503f601d8b7d01d61e6a008c00300760084086877b16fa0044106820b0df64eac59a8b7e81ef3b7c43d40f3945a12dc06cc0d918122f7419b8c5c81b3306c5e740d38022484a066d00100b902ae01287508133051c1b5407d8172008c244807d0381025e04883d281130224012954316362d845b18999015a1e1c5ae8be916822b5c14789d307ca2d5c5ac935316b50226012954316c6000c057809d0f0e2d0456b878516ba02240a88af081132d8c5ae8207168101ce0018355002101860f0801510b63532008c00300220d6c4ae40118f3a0184008816a80c301a4198802500e601841c883b5039a20dc453891113b6510c04e8207010f123c25390d7094501860348025132e072c5a784b700060d3c59588170aa2018459d401180061e741a7802500d20cc40068011013a070c59d84a70aa2173c45188ab11d220e4a858b2b169e18dc04c40738e3201a401286e500e6274c4d082cf171501ce4cb81cb010d018600887190f1500463bc801105464e3c05e833104e602242688069004a4e3c251879d054e02ac00684130166485c0304069804a054a030c09d11ce265c4de80d31e0e3be41698f50802302f4012800d013a0cc403080a50ef21e7404880b302c601cc00888e7137901860018209041607fc012800d017a070c04e83310ef21e741ad895d00c203e409b813501e6276c03481530b1615342e587d32532228c0d58b2b10224f12034c09d071e2984595858b0a9a172c18e88a280c3018436e80bd00061de41ad895d01121e741048025001a070c04e809713b603f43ac806d071e250c5308b2b132e12dc2a687111fb61adc034409780060d6c1208245041208341058025001a02740f086fd0df60f449a692db054a0334130826307520e040119203012e03dc28b8ac880c302f400182450ef21e741208025001a0274198816d02e631347548abb0d6e03640308b9682e705b405e80030ef20d6c3ce8241041208341058025001a078409b813501e600ec09b813902320be49978c5a81e7078408a93ab021a03ca0b6c00306b609141208209041602f400681e103464b7c0b680eb026e4e6c0b981151f1624349184173807638920b6c7790f3a0034012934d054a0fb43b48bf3103616a40b68e1104ee0aaa09cc3a91f1648c409c837481b300942238c4d1d52036435b8b9717622d3a0b6c48f0d8a058a0b5c02512d905a6606926e80ab01549994017834205b400b41678a02387a0a2c45b0e6e09d2097c6d70eb21c1a082c4270209047e2138f00807300e47128c4b0465001e114872106360d1c40c881f10021eb4003811e82531814184872127e60812084c6290279034675b8427237502f61aa80028147000c35186bd08660784308817b1afe1c4c7ab87f500764ee4086808f93de21ec0514019811e006202ece85004a02f4094914b02664cd410d80af227a03440a28413085a44c40218109206a00ac02e812f134d0426094914b028a10b405e9335227a04cc0578167229a00d40848bf082cf04a48a58145085a44c40998243211a189c02180bd266a44f4068821b0d7220a43f590b3053239d20a2c0bd159a04ca05ec129229602f48a6814b028902f6094914b026602bc059929b0d4602f458b41458252452c09980af01b244f2094c1290c66158a094c62f0a7d0336720941b0eb23962040c1670d2e18ac3408243037606dc0948c55015e04ac04081bf0c5e0a940668145015e086c329865b04e600220b3c697027d0516012879d162a2c844c88b1b0f061e2438b89cb175e2c8a040c14510c202bc31580810c121cbc32e4081828a020434b8861048612ac0e2414581021a5c4308243037606dc0948c550256086c0df86530cb605a40e282ef004a0a9456d8af50012059c0a289a9134a151c4d0416990c2196c3298697048606ec0db812918aa02bc10d81bf0c56078c0b4885f02d6216c004416b939a029a0b4c65b0ca6086c38180890eaa0022040c69710c2090c0dd81b70252315409281bf0c56078c172808102d238b442f40818252049417485e905ca06fc0db81bb18aa02bc10d800d01021a7409e8009027e0bac0c88ade82d31a5c0df81b7050604fa0b3c1671e5e032478c82fd1de5059e2548e3a82c317b42f3813c8297052c21882650c1654dc02993a32672484a0a5c4310293) (ReplayFast.packedGroup 6 0x3adc89f812926d2419a02ad01525ae537402a40598a464054024851d0a4e07ec2b680590eee1e0c1d940598c5e272c1c391bf2702028a02ac7370866321c63d82df0ada05b200ec013024214fc09080130c561af402a833f0022007437b40558d7a04843088013007604cc08389cb013203ac07b80aa808b483c39b40418bfa4fcc3e1400581da1fd4002824b0005001e6b79064800b00ec04f803b00b203cc03c85270c16001484b805d1d6a46e40208bdb08264f6c9039064800b0164977805901e601e4293803b01c20124047800709fe182c38486c7000a3a0c75e8e511d663a843908e5308262f6a002c04500aa019420e800480cb461c094920720a10016002909b0252481c7fa4055a36204a49039062808b422c89d8055225e00162968627000a021a003c4ff202a0ca406c809f000e3a0c02a80e6800f001c728909b210a424484a8721083a1b42003c0451d6645fc8d89103083a0bcc0034045808a1c8407e8e7321d610742ac8c9b00c9011675e80451cde461a07ec31b0e420bcc401851881b3425c02e91ab237246cc88282f30636095c5e6857b14a101e60479015015e0124070803b00f22af4712809317564b5c20994dd065228bc2b680e71582126406c89c123660b3c2bf40e7a116017489d913f21aa059c897408f8092038401d852300f2389408c80930a4a2eaca6e832901ce28bc047908b00ba44ec741914321aa0b1489740f38266016607990971d6a005c009803b1482419407e81710fc61eb4020802b00b228dc70740f380060784057803b01c203cc0848135026e53741aa810b0546289c3f993ab03ed042e25e89b70a464052084c03b020f196c5ed40f386b6024a076c21b000503461be8b1f2a5e0db2062c03b027d02fe3628072814f2f4c004c2230011028e8a8814b227d023e0eb80ed031e270424c821b015e03cc6369181220a46ac8dc909705e61fa2045cb4709a9022600b813e80ab108c20e912e80a702fc2174017802e1ccc02985210e05014e3ab80178c121ccc029832703c21b74317801702c204f40c4805518d24ce408786290ef60224047810d022a2df404584d50189023e3998053002e31a40c4805501121dec3048161021e4ce419386dd0c5e4d34153808b09aa1a32045cfc30115005e3998053011e2a5c1aa8431202a005a047c0530e66182400183550e021dec069408b8116050c4dd8bc5069e10f44d68724811b07240e689a4806f0d9c5a84021804200dc083408b811626cc5148c3b093e547c3964017815e034a00ac1d705ad004e90b801300060d3c0248017017a0344009800d153629dc30b801500062b540e781552a9603ea00bc0130092485c00680d1000603ec1068a77269a2e1200ac731274d004e06887790026042c0688003015e184490b80fb06960052009c00306aa042490b80d1014a000c05786af0662004c247842b02b202cc1c983b3011a009477a8f311c0e292479c4013a42e034400180fb00060d3c06880030f0a042405180af02f6029430881e11eae004c04780170866512c95080a6802f0ecc00b408f87a2250428a808f0865004e08486170c221a947ab80d10efe1e14051817b242e0f7c2dd81132976004c10c8299254200941448bbe82131de406840e180920b52068d469004d030e38e811e814f00941444095848a014c53940938c1610b4084407f9c863af418989cf0e1238a200ac01504d501de03b807f0919005635e86c10f0a124430883db002a3c2c3bc8067268e1844483856f25b64d3405987870126073c4b08f6704221dfc1ae409395a616dc2bc80d118ad019e3bc8066811b006404680930f3102364b1896b1b2e25c2044c5b10111009e0c28002802302bc0138011011a04fa008c0af0cb6029c3be80e10021023605787330eaa029a043c41d0186377a039c6b7004a007e00f8073172e20ac001401f80e62e5c3bd8b25011a021c00f8073172e000c1ad8b9f169e0cc45998b9d0dca04740568b3d038602741d993ed1066235c9ad82db172102360398789172d021e00f8573173e0cc40398b97000602b41ad8355134e070c04e8a93173a2d3c59283b30dca0eb439d8b910b461c0c04680a51e79007e5998073172e1e245a7815100e62e5c3c49213134e021c04e801f170204fc3bd80f9013a01cc5cb8789169e2e7c549859725c620dc3e8808d02f1007e0398b970f122d3c0f082590ef6005400f8b9f10f64b8c129825f10620d9459e408780e602b45cb4073812a01cc04e9355010d0256001833102924aea039c5c502ae05a45a7921300e605345ce8131012a129c599925f164905360a68b4e82d3055c0018783173a0d5402e9295164a0cdc59941578006055c3c18355173a151c9538b8a82af2d3c0a4815706f62e72043c0870f06021c5a7815782920254599815186662c92043cb810b0e000c0a88331010e4aea0a8cb9d02a2055c5a78b810a9a161c0ea89a70efa072c5cf9031114623a4592853123e62cca0abc3bd242505465c08b9d0b0e269c0e59031114623a42a6800302a22d3c9c38b330efa2e7c2988b2482a32e740a6c37b0293021c0a49507013905260069509173d04c60988002810f05240438b8b0a8e15145ce814d16bd021e0438b24829b05340014149964a4a640a49214810f17141de9213010e2ec40cc8391001a2e7a0a4d299001a)) (q (ReplayFast.packedGroup 6 0x1454036904d208600a406086cd01ba14b4271887710de1ebc41f805b09420fd201ed04100ae3bd2016c431208200ae23380b2803b039481e40019d32013c041802b2252004c8bb8001241e45b48bc8601016611b401691730086107429187f72092032412e4001805644a40099177000200f40368e99009e007408b915b00be45ac8b683b7016500f6027802b2252004c01e9176809f3ce467e802b2252004c8bb8001800202ca015d217005500f602791728057263c001401da2ca002c00e805922ed00768b28163004a3a64001821b242e4124301802b03e21f8c3d68fc722c9005e01c8058802b00e4031400b80721b12002c0151df23d2c0028ee300163d4c28880ed002e1c6438e8f4f012638340658220802f005c7a880051dc6002c7a980ed002a3be40ed87e325a62c1c7a58511184e036c78e810302ca1f844688887089a3d2437887410e8a3d3428a93030a563eec2ab4017800a3b8c7a5800b1ea603b400a8ef903b611347a487e325a62c1c2888c2701b63c7436c80d50fc220740098f270e420d1c18c82e8802b0054002813e802b383401e800b1ea600147718f4b148238647a781051e0d002e002813f1e96002c70680151e9e109c0028ee300ba03b40098e191ea23c1c2fd86b7116d0056002808880170014771805d1e9603b477c8015002e3c9c18380ff001601ac3f184ff0f5a383457e825b1e7d005677c80051dc6005400e800b00cd007677c8f4f000a3b8c17d830d1e3a00747994067800a3b8c201806a802b3be47a780051dc601747a580ed082600540098f270e460c1ca1e8f3f276e000a00ec6d71df217fc30a80051dc603b4097817509fe146c096806704e21cc479340159ea202fc7a74005a41e005400d80ed000a00747a88f331e963d4c300807d1e4e1c84182807f0dde2384410834880ff1b3403f407d802a006c0768005003a3d443008f331e9601f477c8281061e07bc3f088d1080a01fe0708f4880fb00547a580ed0c323414a318e0d1e9e3c1c07080c31e9222fc366850305cd002e02e80ed00163d2c70680f900fa02247a7407d911e49cc0f3406b81da00947f8406781aa037466d8f4880cb00e4351405d8052383201cc0390d7a004c12881010585016624786a30ef6004c22f80ef042901160ae803f827e011401f865b026501460338b3b00a2000a02aca4700d901463c380550efa1e241aa81d50f0600941248b1b094e2d744cc8b6316c2304402840558f12126c3be835503aa1e0c012824916362d744cc8b6316c24e1c028c1cb165a26c440b4039802604ca013c5210b7500769078013183e00e40784015802a00140288027241e0074091916880a31d04009920f0d4600e635e812102e5009e8b3920f0039005600d80050a4600e43fb85e320d6009c317874100a23d4400a843280a3178c2ff841307763aea01cc0050036178c013862f017d0056291933b032617942dd81932ab64a043c9806f002a122420840278bc6009c028920f007210b48ac8747230d00e601c916480a34704216918480731d1c8e1402787c25104219401b800a000c255801b07a6092a00ec74902b5006e00187750a46405400d824500261b14013401b867e00ec02a833f07a62e9c01c89ca800b03b4002801b000e0cfc00e805d23721dd427f85230a3a46cc8d586cd0072014448391b710a623843f288eb237246dc3009065061200940f74051803646e48d586cd00ba3d2c012921720ca0c246ed40398e3201aa00ec01d053a084c042401d8036004c8db80bf2369001e07680050036104c00e8007002638648328eb5241e46e401591b7236a17ec3628025187e05c43ee88bb0c8219142ed8719016a0f5425887410dca1bac291864c800f0014076801d000e048429f4007a41e03b4002801b003a014402e91b904761cdc00180070072272c179910480a3017427f85270a46147490b80c6803b0074009807d00b10076099801b00ba07ec832865b003a149c047401d9d6a10b48c0804308264f6c8dc401b8076007438c804900fe019429385230a3a4054086836f00a2025496b801b0ada021c0408721237e0094054401b80fe019400d852700760074086836f00a21c640f188f7026602bc105810a810f007438c803b00fe0194293810d06de01441e78523202a147402481e302be021c0a081d5013202bc012810b04121e740548533227d026631580e30cbd021e01d801d00fe0194293810d06de014403ec719012901460f18433047601449908135026e01f2032c01d010e483c01d80491c4a1c640f180e124ba335ca6e9243012608ec09b8064810f00ec024801d0e320464074808701264c84047823b2466120c0be408f8eb21c0a043c07f18ca182c219407f803a1c6401d833f010a08ec07083d925be148c80a8013010a2ba41aa86c501a501ae042823a803b0074209833f007601ac0018085010e38641a789cb18421c2403f842720d227f48e14087803a104c0358085000653241b140858c1618ac09e40798c1604f2035c01d08260cfc01d826500ab2f6c39b401d803a016402a406586aa04e202cc059000609141aa86c512b90166024877706b20eca02ac05500d6000a02ad2d700921474291852700b2015496f810d0076310431680510a4e1cdc291901525ae012427f81e3081e4c8404283cf03da17dc1c386c7237e) (q (ReplayFast.packedGroup 6 0x141aa80070f0a0024000800d0712004c00180af0d8a1de41988393004a027400a80b3014a002a006c001001200140098003000e02bc36287790f0a0d5419880250092194404e8393002a02cc005c599053d000600387790f0a000402485230b75000600387790f0a002c0068b7b004a0014198800306aa004c1ad80070f0a02bc3bc86c5091e15cc005839302ee002403681c30002003c4d489a511422642007c009000600141aa80070ef20e4c0528c348003000c05787790726003c00086c5014a1e140128f8d002e224a006c025000a0cc4001835500260d6c0038785015e1de4362848f0ae6002c1c9817700120004036800f014a070c095800d00223e3400bc0b3002a006407a80271e7900564d28031132d00460128c35135222844d2400d804a26444498c348017002400280130006001c05786c5091e0d6c3c2834f066200940e78111023606ec092812b024e12bc90b80fb03fe00840058991162a272c59188930d624f1c9e2400ba42e00240028003069e23f46e4816e801302cc001800506aa004c00380af0ef20ecc0a38155039e01241bb86c5091e0d6c3c28331004a026c014819b0ae605dc00486e516a22ec45cc4009800a0cc40098003000e02bc362848f06b61de41aa8025076601240048997019e072c22080368013000c00283550026001c0578779076601240a38155039e00a40cd857306620ddc362848f06b61e14012809b069e02349f68bb110662e6459889a511ae1c4406b8c85171e11042d5881a800f000c002835b06aa004c1988025003e257406980ad000e09143bd8025013a1e741c983b302d6000437286b70166029479d92f91379001e001800506aa1e741ad895d24260a9c0df80d3017602dc01689db0dd20a8c05681d702764e14003877b0826004c001821b004a0e4c1d98703001e45ec79e80c90fea30f400e4007800600141aa879d06b6257490982a7037e034c05d80b7005a276c37480ad00a21dec2a783930766314a002c03f0012001c0018025000a1e1c00587790f0a4df42479001001a2d445cc8ba1040e02e404e400d800a1de43c3813f00920042002c009000e000c00a877d12ba003400d800500d2093c10580170a9a04fc11f8bab13b600ac22d8e2d01a1006e3bd8014801b00543bd80150efa00341d4895d0012000c03480170a9a276c09f803b021a21ec12f8022802f00543be80250012001c001824f0412033200ac0150f3a005c9ee4015800e005c9ee895d002a02b400d4015802e4f740b5895d0dca001c034802f017205ac012809d00f6070c00a83ae805f4f74003854d13b64d5400dc23f00f6116a00bc009027e2eac01d8049054a0ecc1d8825f005d002600481d5039e484c23d8b130ef200460038003027e09441d981fd0ba50026003800317564b5c09f8251049e3d9c2f0954a800f000c004954f0cfa004400b800300124e1caa7878903aa02bc0df812b054a4ba409f803b05d612fc00d80530116001a00dc40b00ee006a00bc00903aa4f7400881bf054a031415e4011801207540a040099756000c0579213054e090c0048003015e484c153820d008a01e2004c003015e1f1409f82eb11de009409880110ca640040044007800604c405786530022029c09f802520021e249ee84a3000d001600280118072004c0088033002e0244003813e8067000c0098bc7007203c2008c0130006004411f400580ca00e400680330572135403a80a5016600940288005003e2b1ca2a8152806700e40f4401b8936134c00d4031891e02c45d84029814a06340c180030066485c07d91f1017a00340cb8049028e0d3c014806119f500a6a5b828b006217b4014403380060294006835b015a2c12018c14f138900be0f088f680470784011402d83c2296a015c1e1275500a65388b10802b01cc000400f805200b4000800f1d36004c01c80970c2202449a38e81105e38f494884ff0bfe01b40a282710a360374749400f805a00042fd80151c0e00a401286b7001e38f411888050fbe1f7493088bb01be3a3c08b8e8d0056526a007c0b3002a381c0168001005211b41e987f71d2e10ac74a85210a2a003a00ac0331d2e005474d802d00021adc0178e3d04620094052942d1d2a064c74e806d0a221c740188313014217740204033802a3a6c01680010d6e00bc71e8231004a00a405984611d1e045c0198e8d00560152017c02f016600d4747802d000200a42308e970c3254c4023942d1d2a003e7498e8d001e3a72017d4191d3500b60a580298052485c71e40299d2200b474880291d22005c74d802f1d2202cc76a842d1d1a3a54233845d1d2e3a3ca20805f285a01b4749804b1d3900be00580011d22005c0398e9a805b005c74d402b937e3a52014c0571c0d007671e802d000200a477a801d005a000421590410d6a0094005801e805300b400085fb082600ac215903d0052411c059846119fa40fa014c0010c3e411471e942d209a00a427f85230a2a01b410f9042805350b41c5904d0002411471e91e90bca00bc036814500520414a2f890b1fde406410d804c805f4924a16838b209a00048228e3d250201c40379233205a20bc56e802f0a563384821402b805a4104015942d071600043238e3c805741040159046805b104c8228e3d0c1610b4218903d2082010c0169047007a50a499d942d09fe) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34575 : (runProg 6 (evenMask 217) (s34575,get4 s34575 0) p34575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h68 h72 h76 h86 h88 h90 h98 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7189,(R u1 Z3 1)⟩,⟨Z927,(R (R Z4875 u72 72) u102 102),Z927,Z927⟩,⟨Z1798,(R Z5585 u90 90),Z1798,Z1798⟩,⟨(R u49 Z2546 49),(R Z6713 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z244,Z3726,Z7321,Z244⟩,⟨Z1085,Z5172,Z1085,Z1085⟩,⟨Z2010,Z5780,Z2010,Z2010⟩,⟨Z2761,(R Z6818 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R Z481 u12 12),Z3881,Z7611,(R Z481 u12 12)⟩,⟨Z1299,Z5309,Z1299,Z1299⟩,⟨Z2137,Z5864,Z2137,Z2137⟩,⟨(R Z3013 u90 90),Z6915,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z704,(R Z4777 u72 72),(R Z7777 u108 108),Z704⟩,⟨Z1505,(R Z5400 u86 86),Z1505,Z1505⟩,⟨Z2356,Z6291,Z2356,Z2356⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7067,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,Z7221,(R u65 Z29 65)⟩,⟨Z974,(R Z4893 u72 72),Z974,Z974⟩,⟨Z1835,Z5662,Z1835,Z1835⟩,⟨(R u49 Z2598 49),(R Z6736 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3759,Z7397,(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5195 u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2039,(R Z5801 u102 102),Z2039,Z2039⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6849 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4254 u86 86),Z7631,(R u15 Z530 15)⟩,⟨Z1366,(R (R Z5334 u86 86) u90 90),Z1366,Z1366⟩,⟨(R u98 Z2179 98),(R Z6015 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3087,Z6970,Z3087,Z3087⟩⟩,⟨⟨Z722,(R (R Z4793 u72 72) u86 86),(R Z7809 u108 108),Z722⟩,⟨Z1526,(R Z5417 u86 86),Z1526,Z1526⟩,⟨Z2372,Z6467,Z2372,Z2372⟩,⟨Z3328,Z7107,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7241,(R u1 Z91 1)⟩,⟨Z998,(R (R Z5079 u86 86) u102 102),Z998,Z998⟩,⟨Z1892,Z5727,Z1892,Z1892⟩,⟨Z2670,(R Z6756 u68 68),Z2670,Z2670⟩⟩,⟨⟨(R Z349 u72 72),Z3799,Z7443,(R Z349 u72 72)⟩,⟨(R u24 Z1195 24),(R Z5224 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2055,Z5820,Z2055,Z2055⟩,⟨(R u128 Z2899 128),(R Z6871 u68 68),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4539,Z7670,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1407,(R Z5363 u86 86),Z1407,Z1407⟩,⟨Z2244,Z6089,Z2244,Z2244⟩,⟨Z3177,Z7006,Z3177,Z3177⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z4813 u72 72) u90 90),Z7830,(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1629 u64 64),Z5496,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6589,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7144,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3689,Z7271,(R Z166 u12 12)⟩,⟨Z1064,Z5145,Z1064,Z1064⟩,⟨Z1932,(R Z5754 u102 102),Z1932,Z1932⟩,⟨Z2696,(R (R Z6788 u68 68) u108 108),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z424 1),Z3849,(R Z7583 u108 108),(R u1 Z424 1)⟩,⟨Z1273,(R Z5268 u102 102),Z1273,Z1273⟩,⟨Z2105,Z5840,Z2105,Z2105⟩,⟨Z2975,Z6893,Z2975,Z2975⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4752 u72 72) u86 86),(R Z7713 u108 108),(R u79 Z660 79)⟩,⟨Z1469,(R Z5380 u86 86),Z1469,Z1469⟩,⟨Z2318,Z6167,Z2318,Z2318⟩,⟨Z3220,Z7031,Z3220,Z3220⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4856 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5541 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2522 49),Z6651,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3493,Z7169,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z7194,(R u1 Z8 1)⟩,⟨Z948,(R Z4879 u72 72),Z948,Z948⟩,⟨(R Z1812 u97 97),Z5605,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2569 113),(R Z6722 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z256,Z3732,Z7331,Z256⟩,⟨(R u24 Z1089 24),Z5179,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5788,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2769,(R Z6827 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R Z485 u12 12),Z3885,Z7615,(R Z485 u12 12)⟩,⟨Z1303,(R Z5316 u86 86),Z1303,Z1303⟩,⟨Z2143,Z5872,Z2143,Z2143⟩,⟨(R Z3017 u90 90),Z6929,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z709,(R Z4781 u72 72),(R Z7782 u108 108),Z709⟩,⟨Z1509,(R Z5404 u86 86),Z1509,Z1509⟩,⟨Z2360,Z6335,Z2360,Z2360⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7081,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7225,(R u1 Z37 1)⟩,⟨Z978,(R Z4899 u72 72),Z978,Z978⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨(R u113 Z2623 113),(R Z6741 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3763,Z7416,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1183 24),(R (R Z5199 u86 86) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2043,(R Z5805 u102 102),Z2043,Z2043⟩,⟨(R u63 Z2814 63),(R Z6854 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4299 u86 86),Z7640,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1388 u95 95),(R (R Z5339 u86 86) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2185 u108 108),(R Z6027 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3094 u64 64),(R Z6977 u108 108),(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4797 u72 72) u86 86),Z7816,(R u15 Z730 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5454,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2380,Z6499,Z2380,Z2380⟩,⟨Z3352,Z7120,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7245,(R u65 Z126 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5084 u86 86),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1897,Z5734,Z1897,Z1897⟩,⟨Z2680,(R Z6761 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u24 Z365 24),Z3813,Z7472,(R u24 Z365 24)⟩,⟨(R u24 Z1199 24),Z5236,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2064,Z5825,Z2064,Z2064⟩,⟨(R u49 Z2914 49),(R (R Z6877 u68 68) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4574,(R Z7678 u108 108),(R u15 Z622 15)⟩,⟨(R Z1420 u12 12),(R Z5367 u86 86),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2250,Z6103,Z2250,Z2250⟩,⟨Z3196,Z7016,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4823 u72 72) u90 90),(R Z7836 u108 108),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5511 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2475 u64 64),Z6603,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3418,Z7151,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3694,Z7275,(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),Z5152,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1939,(R Z5758 u102 102),Z1939,Z1939⟩,⟨Z2700,(R Z6792 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z7597,(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),Z5273,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2110,Z5850,Z2110,Z2110⟩,⟨Z2981,Z6899,Z2981,Z2981⟩⟩,⟨⟨Z688,(R Z4762 u72 72),Z7717,Z688⟩,⟨Z1479,(R (R Z5384 u86 86) u102 102),Z1479,Z1479⟩,⟨(R (R Z2342 u111 111) u125 125),Z6191,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨(R Z3228 u125 125),Z7040,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z864,(R Z4861 u72 72),Z864,Z864⟩,⟨Z1773,(R Z5550 u90 90),Z1773,Z1773⟩,⟨(R u113 Z2527 113),Z6667,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,Z7173,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7199,(R u1 Z18 1)⟩,⟨Z960,(R Z4883 u72 72),Z960,Z960⟩,⟨(R Z1817 u97 97),Z5636,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6727 u68 68),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩⟩,⟨⟨Z263,Z3742,Z7363,Z263⟩,⟨Z1093,Z5183,Z1093,Z1093⟩,⟨Z2031,(R Z5792 u102 102),Z2031,Z2031⟩,⟨Z2776,(R Z6832 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z496 76),(R Z3990 u72 72),Z7620,(R u76 Z496 76)⟩,⟨Z1307,(R Z5324 u86 86),Z1307,Z1307⟩,⟨Z2152,(R Z5963 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3025 63),Z6939,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z714,(R (R (R Z4785 u72 72) u86 86) u90 90),Z7791,Z714⟩,⟨Z1513,(R Z5409 u86 86),Z1513,Z1513⟩,⟨Z2364,Z6415,Z2364,Z2364⟩,⟨Z3319,Z7099,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7230,(R u1 Z43 1)⟩,⟨(R u24 Z983 24),(R Z5057 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u98 Z1856 98),Z5711,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2653,(R Z6746 u68 68),Z2653,Z2653⟩⟩,⟨⟨(R u15 Z317 15),Z3769,Z7423,(R u15 Z317 15)⟩,⟨(R u24 Z1187 24),(R Z5203 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2047,(R Z5809 u102 102),Z2047,Z2047⟩,⟨Z2860,(R Z6862 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z556 79),(R Z4310 u86 86),(R Z7655 u108 108),(R u79 Z556 79)⟩,⟨Z1394,(R Z5348 u86 86),Z1394,Z1394⟩,⟨Z2212,Z6051,Z2212,Z2212⟩,⟨(R u128 Z3110 128),Z6983,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4803 u72 72),Z7822,(R u15 Z737 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5460,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2393,Z6519,Z2393,Z2393⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7258,(R u65 Z130 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5102 u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1917,Z5739,Z1917,Z1917⟩,⟨Z2688,(R Z6772 u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u24 Z372 24),Z3823,Z7567,(R u24 Z372 24)⟩,⟨(R u24 Z1203 24),Z5248,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5829,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6881 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4611 u102 102),Z7682,(R u79 Z645 79)⟩,⟨Z1429,(R Z5371 u86 86),Z1429,Z1429⟩,⟨Z2259,Z6135,Z2259,Z2259⟩,⟨(R Z3201 u64 64),Z7020,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4835 u72 72),(R Z7843 u108 108),(R u79 Z787 79)⟩,⟨(R u98 Z1753 98),(R Z5521 u90 90),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u128 Z2494 128),Z6619,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3456,Z7156,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R Z7283 u108 108),(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),(R Z5159 u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z1946 u34 34),Z5772,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2707 49),(R Z6810 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,Z7601,(R u65 Z449 65)⟩,⟨Z1290,(R Z5279 u102 102),Z1290,Z1290⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨Z2988,Z6904,Z2988,Z2988⟩⟩,⟨⟨Z692,(R Z4767 u72 72),(R Z7726 u108 108),Z692⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5388 u86 86) u102 102),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6211,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨(R u63 Z3240 63),Z7045,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z887,(R Z4865 u72 72),Z887,Z887⟩,⟨Z1785,(R Z5566 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2534 113),(R Z6683 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7179,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,Z7216,(R u65 Z22 65)⟩,⟨Z969,(R Z4889 u72 72),Z969,Z969⟩,⟨Z1825,Z5648,Z1825,Z1825⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6731 u68 68),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨Z271,Z3747,Z7380,Z271⟩,⟨Z1129,Z5188,Z1129,Z1129⟩,⟨Z2035,(R Z5796 u102 102),Z2035,Z2035⟩,⟨Z2781,(R Z6836 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R Z510 u90 90),Z4146,(R Z7625 u108 108),(R Z510 u90 90)⟩,⟨Z1341,(R (R Z5329 u86 86) u90 90),Z1341,Z1341⟩,⟨Z2169,(R Z5999 u68 68),Z2169,Z2169⟩,⟨Z3071,Z6959,Z3071,Z3071⟩⟩,⟨⟨Z718,(R (R Z4789 u72 72) u86 86),Z7799,Z718⟩,⟨Z1517,(R Z5413 u86 86),Z1517,Z1517⟩,⟨Z2368,Z6439,Z2368,Z2368⟩,⟨Z3324,Z7103,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7236,(R u65 Z69 65)⟩,⟨(R u24 Z987 24),(R Z5075 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1874,Z5716,Z1874,Z1874⟩,⟨Z2665,(R Z6751 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3793,Z7437,(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),(R Z5207 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2051,(R Z5813 u102 102),Z2051,Z2051⟩,⟨(R u24 Z2875 24),(R Z6866 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4326,Z7664,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1399,(R (R Z5354 u86 86) u102 102),Z1399,Z1399⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z6075,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨(R u63 Z3125 63),Z6989,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4807 u72 72),(R Z7826 u108 108),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5467,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),Z6575,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3378,Z7137,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3677,Z7264,(R Z162 u12 12)⟩,⟨Z1046,Z5127,Z1046,Z1046⟩,⟨(R (R Z1922 u97 97) u102 102),Z5747,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2692,(R Z6780 u68 68),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z411 1),Z3842,Z7575,(R u1 Z411 1)⟩,⟨Z1235,Z5264,Z1235,Z1235⟩,⟨Z2084,Z5833,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6886,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4678,Z7698,(R u79 Z656 79)⟩,⟨(R u76 Z1439 76),(R Z5376 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2266 u12 12),(R Z6151 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u128 Z3216 128),(R Z7027 u108 108),(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4851 u72 72),(R Z7847 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5535 u90 90),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u49 Z2511 49),(R Z6635 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,(R Z7164 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,Z7287,(R u65 Z233 65)⟩,⟨Z1081,(R Z5164 u102 102),Z1081,Z1081⟩,⟨Z2001,Z5776,Z2001,Z2001⟩,⟨(R u113 Z2745 113),(R Z6814 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z459,Z3875,Z7606,Z459⟩,⟨Z1295,Z5299,Z1295,Z1295⟩,⟨(R Z2133 u97 97),Z5859,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2994,Z6910,Z2994,Z2994⟩⟩,⟨⟨Z696,(R Z4771 u72 72),Z7731,Z696⟩,⟨Z1501,(R Z5393 u86 86),Z1501,Z1501⟩,⟨Z2351,Z6227,Z2351,Z2351⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7051,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z4870 u72 72) u102 102),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1789,(R Z5573 u90 90),Z1789,Z1789⟩,⟨Z2541,Z6699,Z2541,Z2541⟩,⟨Z3525,Z7184,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7190,(R u1 Z4 1)⟩,⟨Z936,(R Z4876 u72 72),Z936,Z936⟩,⟨Z1799,Z5598,Z1799,Z1799⟩,⟨(R u49 Z2548 49),(R Z6714 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z247,Z3727,Z7323,Z247⟩,⟨Z1086,Z5174,Z1086,Z1086⟩,⟨Z2016,Z5781,Z2016,Z2016⟩,⟨Z2762,(R Z6822 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R Z482 u12 12),Z3882,Z7612,(R Z482 u12 12)⟩,⟨Z1300,Z5310,Z1300,Z1300⟩,⟨Z2139,Z5865,Z2139,Z2139⟩,⟨(R Z3014 u90 90),Z6916,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z705,(R Z4778 u72 72),Z7778,Z705⟩,⟨Z1506,(R Z5401 u86 86),Z1506,Z1506⟩,⟨Z2357,Z6315,Z2357,Z2357⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7069,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3589,(R Z7222 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z975 24),(R Z4894 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1836,(R Z5663 u102 102),Z1836,Z1836⟩,⟨(R u49 Z2606 49),(R Z6737 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3760,Z7411,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z5196 u86 86),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2040,(R Z5802 u102 102),Z2040,Z2040⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6850 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4258 u86 86) u90 90),Z7632,(R u15 Z531 15)⟩,⟨Z1369,(R (R Z5336 u86 86) u90 90),Z1369,Z1369⟩,⟨(R u98 Z2180 98),(R Z6017 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3091,Z6971,Z3091,Z3091⟩⟩,⟨⟨Z723,(R (R Z4794 u72 72) u86 86),(R Z7810 u108 108),Z723⟩,⟨Z1529,(R Z5420 u90 90),Z1529,Z1529⟩,⟨Z2375,(R Z6475 u108 108),Z2375,Z2375⟩,⟨Z3342,Z7116,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7242,(R u1 Z92 1)⟩,⟨Z1000,(R Z5080 u86 86),Z1000,Z1000⟩,⟨Z1893,Z5728,Z1893,Z1893⟩,⟨Z2671,(R Z6757 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z354,Z3800,Z7459,Z354⟩,⟨(R u24 Z1196 24),(R Z5225 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2056,Z5821,Z2056,Z2056⟩,⟨(R u128 Z2902 128),(R (R Z6874 u68 68) u108 108),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4543,Z7672,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1409,(R (R Z5364 u86 86) u102 102),Z1409,Z1409⟩,⟨Z2245,Z6091,Z2245,Z2245⟩,⟨Z3182,Z7009,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4815 u72 72) u90 90),Z7831,(R u15 Z760 15)⟩,⟨Z1644,Z5503,Z1644,Z1644⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6591,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3413,(R Z7147 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3690,Z7272,(R Z167 u12 12)⟩,⟨Z1065,Z5147,Z1065,Z1065⟩,⟨Z1933,(R Z5755 u102 102),Z1933,Z1933⟩,⟨Z2697,(R Z6789 u68 68),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7584,(R u1 Z426 1)⟩,⟨Z1274,Z5270,Z1274,Z1274⟩,⟨Z2107,Z5843,Z2107,Z2107⟩,⟨Z2977,Z6894,Z2977,Z2977⟩⟩,⟨⟨Z669,(R Z4757 u72 72),Z7714,Z669⟩,⟨Z1470,(R Z5381 u86 86),Z1470,Z1470⟩,⟨Z2319,Z6171,Z2319,Z2319⟩,⟨Z3221,Z7034,Z3221,Z3221⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4857 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1770,(R Z5544 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z6655 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z7195,(R u1 Z9 1)⟩,⟨Z949,(R Z4880 u72 72),Z949,Z949⟩,⟨(R Z1813 u97 97),Z5606,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6723 u68 68),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨Z257,Z3733,Z7336,Z257⟩,⟨(R u24 Z1090 24),Z5180,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z5789 u102 102),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2773,(R Z6828 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z486 76),Z3886,Z7617,(R u76 Z486 76)⟩,⟨Z1304,(R Z5317 u86 86),Z1304,Z1304⟩,⟨Z2146,(R Z5955 u68 68),Z2146,Z2146⟩,⟨(R u63 Z3019 63),Z6931,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z710,(R Z4782 u72 72),Z7784,Z710⟩,⟨Z1510,(R Z5405 u86 86),Z1510,Z1510⟩,⟨Z2361,Z6339,Z2361,Z2361⟩,⟨(R u128 Z3316 128),Z7095,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7226,(R u1 Z38 1)⟩,⟨Z980,(R Z4900 u72 72),Z980,Z980⟩,⟨(R u98 Z1845 98),Z5694,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2624 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z300,Z3764,(R Z7418 u108 108),Z300⟩,⟨(R u24 Z1184 24),(R Z5200 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2044,(R Z5806 u102 102),Z2044,Z2044⟩,⟨(R u63 Z2824 63),(R Z6855 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4301 u86 86),Z7641,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5341 u86 86),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2189,Z6031,Z2189,Z2189⟩,⟨(R Z3096 u64 64),Z6979,(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4798 u72 72) u86 86),(R Z7818 u108 108),(R u15 Z731 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5455 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2381,Z6503,Z2381,Z2381⟩,⟨Z3353,Z7121,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7246,(R u65 Z127 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5085 u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1911,Z5735,Z1911,Z1911⟩,⟨Z2684,(R Z6762 u68 68),Z2684,Z2684⟩⟩,⟨⟨Z366,Z3814,(R Z7481 u108 108),Z366⟩,⟨(R u24 Z1200 24),Z5237,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2073,Z5826,Z2073,Z2073⟩,⟨(R u49 Z2917 49),(R Z6878 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4593 u102 102),(R Z7679 u108 108),(R u15 Z630 15)⟩,⟨Z1425,(R Z5368 u86 86),Z1425,Z1425⟩,⟨Z2253,Z6111,Z2253,Z2253⟩,⟨Z3197,(R Z7017 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4824 u72 72) u90 90),Z7837,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u64 64),Z6607,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3420,(R Z7153 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3696,Z7276,(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),Z5153,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1940,Z5764,Z1940,Z1940⟩,⟨(R u49 Z2701 49),(R Z6806 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7598,(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),Z5274,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2112,Z5851,Z2112,Z2112⟩,⟨Z2984,Z6900,Z2984,Z2984⟩⟩,⟨⟨Z689,(R Z4764 u72 72),Z7720,Z689⟩,⟨Z1481,(R (R Z5385 u86 86) u102 102),Z1481,Z1481⟩,⟨(R Z2343 u111 111),Z6199,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3237 63),Z7041,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z875,(R Z4862 u72 72),Z875,Z875⟩,⟨Z1774,(R (R Z5552 u90 90) u102 102),Z1774,Z1774⟩,⟨(R u113 Z2529 113),Z6671,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3501,Z7175,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7200,(R u65 Z19 65)⟩,⟨Z961,(R Z4886 u72 72),Z961,Z961⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u113 Z2574 113),(R Z6728 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z267,Z3743,Z7367,Z267⟩,⟨Z1094,Z5185,Z1094,Z1094⟩,⟨Z2032,(R Z5793 u102 102),Z2032,Z2032⟩,⟨Z2777,(R Z6833 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z498 76),(R Z4006 u72 72),Z7622,(R u76 Z498 76)⟩,⟨Z1308,(R Z5325 u86 86),Z1308,Z1308⟩,⟨Z2155,(R Z5979 u68 68),Z2155,Z2155⟩,⟨(R u63 Z3035 63),Z6943,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z715,(R (R Z4786 u72 72) u86 86),Z7794,Z715⟩,⟨Z1514,(R Z5410 u86 86),Z1514,Z1514⟩,⟨Z2365,Z6423,Z2365,Z2365⟩,⟨Z3320,Z7100,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7231,(R u65 Z66 65)⟩,⟨Z984,Z5070,Z984,Z984⟩,⟨(R (R Z1869 u68 68) u108 108),Z5712,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2655,(R Z6747 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R Z7429 u108 108),(R u15 Z318 15)⟩,⟨(R u24 Z1188 24),(R Z5204 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2048,(R Z5810 u102 102),Z2048,Z2048⟩,⟨(R u24 Z2863 24),(R Z6863 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4314 u90 90),Z7657,(R u79 Z557 79)⟩,⟨Z1395,(R Z5349 u86 86),Z1395,Z1395⟩,⟨Z2214,Z6059,Z2214,Z2214⟩,⟨Z3112,Z6985,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4804 u72 72) u102 102),(R Z7823 u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5461,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2395 u102 102),Z6523,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3373,Z7125,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3668,(R Z7260 u108 108),(R Z139 u68 68)⟩,⟨Z1023,(R Z5103 u90 90),Z1023,Z1023⟩,⟨(R (R Z1918 u97 97) u102 102),Z5740,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2689,(R Z6775 u68 68),Z2689,Z2689⟩⟩,⟨⟨Z375,Z3830,Z7569,Z375⟩,⟨(R u24 Z1204 24),Z5254,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2081 u72 72),Z5830,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2935,(R Z6882 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z646 79),(R Z4619 u102 102),Z7685,(R u79 Z646 79)⟩,⟨(R u76 Z1430 76),(R Z5372 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2263,Z6139,Z2263,Z2263⟩,⟨(R Z3203 u64 64),Z7021,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4836 u72 72),(R Z7844 u108 108),(R u79 Z788 79)⟩,⟨(R u98 Z1754 98),(R Z5525 u90 90),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2502 u108 108) u111 111),Z6623,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3458,Z7157,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3703,(R Z7284 u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),(R Z5160 u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z1950 u34 34),Z5773,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u49 Z2719 49),(R Z6811 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,Z7602,(R u65 Z450 65)⟩,⟨Z1292,Z5292,Z1292,Z1292⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨Z2989,Z6905,Z2989,Z2989⟩⟩,⟨⟨Z693,(R (R Z4768 u72 72) u86 86),Z7727,Z693⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5389 u86 86) u102 102),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2348,(R Z6215 u108 108),Z2348,Z2348⟩,⟨(R u63 Z3242 63),Z7046,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z888,(R Z4866 u72 72),Z888,Z888⟩,⟨Z1786,(R Z5568 u90 90),Z1786,Z1786⟩,⟨(R u113 Z2536 113),(R Z6687 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3519,Z7180,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z7218,(R u65 Z24 65)⟩,⟨Z970,(R Z4890 u72 72),Z970,Z970⟩,⟨Z1826,Z5650,Z1826,Z1826⟩,⟨Z2594,(R Z6732 u68 68),Z2594,Z2594⟩⟩,⟨⟨Z272,Z3749,Z7382,Z272⟩,⟨(R u24 Z1130 24),Z5189,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2036,(R Z5797 u102 102),Z2036,Z2036⟩,⟨Z2790,(R Z6837 u68 68),Z2790,Z2790⟩⟩,⟨⟨Z512,(R Z4190 u86 86),(R Z7626 u108 108),Z512⟩,⟨Z1343,(R (R Z5330 u86 86) u90 90),Z1343,Z1343⟩,⟨(R u98 Z2170 98),(R Z6003 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3074,Z6960,Z3074,Z3074⟩⟩,⟨⟨Z719,(R (R (R Z4790 u72 72) u86 86) u102 102),Z7800,Z719⟩,⟨Z1518,(R Z5414 u86 86),Z1518,Z1518⟩,⟨Z2369,Z6445,Z2369,Z2369⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3620,Z7237,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z988 24),(R Z5076 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1875,(R Z5717 u102 102),Z1875,Z1875⟩,⟨Z2667,(R Z6752 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z343 79),Z3794,(R Z7439 u108 108),(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),Z5211,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2052,(R Z5814 u102 102),Z2052,Z2052⟩,⟨(R u24 Z2878 24),(R Z6867 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4362,Z7667,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1401,(R Z5356 u86 86),Z1401,Z1401⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z6079,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨(R u63 Z3127 63),Z6990,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4809 u72 72),Z7827,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5470,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2400 u102 102),Z6579,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3380,(R Z7140 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3684,(R Z7267 u108 108),(R Z163 u12 12)⟩,⟨Z1048,Z5137,Z1048,Z1048⟩,⟨Z1926,Z5748,Z1926,Z1926⟩,⟨Z2693,(R Z6782 u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z414 1),Z3843,Z7576,(R u1 Z414 1)⟩,⟨Z1236,Z5265,Z1236,Z1236⟩,⟨Z2096,Z5835,Z2096,Z2096⟩,⟨(R (R Z2961 u123 123) u125 125),Z6888,(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u79 Z657 79),Z4682,Z7702,(R u79 Z657 79)⟩,⟨(R u76 Z1440 76),(R Z5377 u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2267 u12 12),Z6155,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u128 Z3217 128),(R Z7028 u108 108),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4852 u72 72),(R Z7848 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5538 u90 90),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u49 Z2514 49),Z6639,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R Z7165 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3718,Z7290,(R u65 Z237 65)⟩,⟨Z1082,Z5167,Z1082,Z1082⟩,⟨Z2002,Z5777,Z2002,Z2002⟩,⟨Z2753,(R Z6815 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z466,Z3877,(R Z7607 u108 108),Z466⟩,⟨Z1296,Z5301,Z1296,Z1296⟩,⟨(R Z2134 u97 97),Z5860,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2997,Z6911,Z2997,Z2997⟩⟩,⟨⟨Z697,(R Z4772 u72 72),Z7732,Z697⟩,⟨Z1502,(R Z5394 u86 86),Z1502,Z1502⟩,⟨Z2352,Z6231,Z2352,Z2352⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7052,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4871 u72 72) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1791,(R Z5577 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2542 49),Z6703,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,Z7191,(R u1 Z5 1)⟩,⟨Z940,(R Z4877 u72 72),Z940,Z940⟩,⟨Z1800,Z5601,Z1800,Z1800⟩,⟨(R u49 Z2550 49),(R Z6719 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z249,Z3729,Z7325,Z249⟩,⟨(R u24 Z1087 24),Z5177,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5783,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2767,(R (R Z6824 u68 68) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R Z483 u12 12),Z3883,(R Z7613 u108 108),(R Z483 u12 12)⟩,⟨Z1301,Z5312,Z1301,Z1301⟩,⟨Z2140,Z5866,Z2140,Z2140⟩,⟨(R Z3015 u90 90),Z6923,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z706,(R Z4779 u72 72),Z7780,Z706⟩,⟨Z1507,(R Z5402 u86 86),Z1507,Z1507⟩,⟨Z2358,Z6323,Z2358,Z2358⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7071,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7223,Z35⟩,⟨(R u24 Z976 24),(R Z4895 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1837,Z5665,Z1837,Z1837⟩,⟨(R u49 Z2608 49),(R Z6739 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3761,Z7412,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5197 u86 86),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2041,(R Z5803 u102 102),Z2041,Z2041⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6851 u68 68) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4266 u86 86),Z7636,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1370,(R (R Z5337 u86 86) u90 90),Z1370,Z1370⟩,⟨Z2181,(R Z6019 u68 68),Z2181,Z2181⟩,⟨(R Z3092 u64 64),Z6973,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4795 u72 72) u86 86),(R Z7811 u108 108),(R u15 Z726 15)⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨Z2377,Z6483,Z2377,Z2377⟩,⟨Z3345,Z7117,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7243 u108 108),(R u1 Z104 1)⟩,⟨Z1005,(R Z5081 u86 86),Z1005,Z1005⟩,⟨Z1894,Z5729,Z1894,Z1894⟩,⟨Z2672,(R (R Z6759 u68 68) u108 108),Z2672,Z2672⟩⟩,⟨⟨(R u24 Z359 24),Z3810,Z7470,(R u24 Z359 24)⟩,⟨(R u24 Z1197 24),(R Z5231 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2061,Z5823,Z2061,Z2061⟩,⟨(R (R Z2908 u88 88) u119 119),(R (R Z6875 u68 68) u108 108),(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩⟩,⟨⟨Z618,Z4550,(R Z7673 u108 108),Z618⟩,⟨Z1412,(R Z5365 u86 86),Z1412,Z1412⟩,⟨Z2247,Z6095,Z2247,Z2247⟩,⟨Z3194,(R Z7011 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4819 u72 72) u90 90),Z7832,(R u15 Z761 15)⟩,⟨(R u128 Z1645 128),Z5506,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2454,Z6595,Z2454,Z2454⟩,⟨Z3415,Z7149,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z194,Z3691,(R Z7273 u108 108),Z194⟩,⟨Z1069,(R Z5148 u102 102),Z1069,Z1069⟩,⟨Z1934,(R Z5756 u102 102),Z1934,Z1934⟩,⟨Z2698,(R Z6790 u68 68),Z2698,Z2698⟩⟩,⟨⟨Z429,Z3858,Z7585,Z429⟩,⟨(R Z1282 u90 90),Z5271,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2108,Z5847,Z2108,Z2108⟩,⟨Z2978,(R Z6896 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z671,(R (R Z4759 u72 72) u102 102),Z7715,Z671⟩,⟨Z1471,(R (R Z5382 u86 86) u102 102),Z1471,Z1471⟩,⟨Z2326,Z6175,Z2326,Z2326⟩,⟨Z3222,Z7035,Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4859 u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1771,(R Z5545 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2525 113),Z6659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7197 u108 108),(R u1 Z12 1)⟩,⟨Z950,(R Z4881 u72 72),Z950,Z950⟩,⟨(R Z1814 u97 97),Z5610,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2571 113),(R Z6724 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z261,Z3735,(R Z7338 u108 108),Z261⟩,⟨(R u24 Z1091 24),Z5181,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5790 u102 102),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2774,(R Z6830 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z489 76),(R Z3982 u72 72),(R Z7618 u108 108),(R u76 Z489 76)⟩,⟨Z1305,(R (R Z5318 u86 86) u102 102),Z1305,Z1305⟩,⟨Z2148,(R Z5957 u68 68),Z2148,Z2148⟩,⟨(R u63 Z3023 63),Z6934,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z711,(R Z4783 u72 72),(R Z7788 u108 108),Z711⟩,⟨Z1511,(R Z5406 u86 86),Z1511,Z1511⟩,⟨Z2362,Z6347,Z2362,Z2362⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3602,Z7227,(R u1 Z40 1)⟩,⟨(R u24 Z981 24),(R Z4901 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u98 Z1847 98),(R Z5708 u102 102),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2636 113),(R Z6744 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7419,(R u15 Z309 15)⟩,⟨(R u24 Z1185 24),(R Z5201 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2045,(R Z5807 u102 102),Z2045,Z2045⟩,⟨(R u63 Z2826 63),(R Z6860 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4302 u86 86),Z7642,(R u79 Z551 79)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5342 u86 86),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2191,Z6035,Z2191,Z2191⟩,⟨(R Z3097 u64 64),Z6980,(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4800 u72 72),Z7819,(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),Z5457,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2384,Z6507,Z2384,Z2384⟩,⟨Z3357,Z7122,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z7247,(R u65 Z128 65)⟩,⟨(R Z1020 u68 68),(R Z5086 u86 86),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1912,Z5736,Z1912,Z1912⟩,⟨Z2685,(R Z6763 u68 68),Z2685,Z2685⟩⟩,⟨⟨(R u24 Z369 24),Z3816,Z7486,(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),Z5243,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5827,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u49 Z2920 49),(R Z6879 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4597 u102 102),(R Z7680 u108 108),(R u15 Z632 15)⟩,⟨(R u76 Z1426 76),(R Z5369 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2254,Z6117,Z2254,Z2254⟩,⟨(R Z3199 u64 64),Z7018,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4825 u72 72) u90 90),Z7840,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2478 u64 64),(R Z6611 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3452,Z7154,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3697,Z7277,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z5155,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1944,Z5768,Z1944,Z1944⟩,⟨(R u49 Z2705 49),(R Z6807 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,Z7599,(R u65 Z441 65)⟩,⟨Z1287,Z5275,Z1287,Z1287⟩,⟨Z2115,Z5853,Z2115,Z2115⟩,⟨Z2986,Z6901,Z2986,Z2986⟩⟩,⟨⟨Z690,(R Z4765 u72 72),(R Z7724 u108 108),Z690⟩,⟨(R Z1494 u95 95),(R (R Z5386 u86 86) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6203,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨(R u63 Z3238 63),Z7042,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z885,(R Z4863 u72 72),Z885,Z885⟩,⟨Z1782,(R Z5562 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2530 113),(R Z6675 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,Z7176,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7201,(R u65 Z20 65)⟩,⟨Z966,(R Z4887 u72 72),Z966,Z966⟩,⟨Z1823,Z5639,Z1823,Z1823⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6729 u68 68),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨Z268,Z3745,Z7377,Z268⟩,⟨Z1095,Z5186,Z1095,Z1095⟩,⟨Z2033,(R Z5794 u102 102),Z2033,Z2033⟩,⟨Z2778,(R (R Z6834 u68 68) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z500 76),(R Z4038 u72 72),(R Z7623 u108 108),(R u76 Z500 76)⟩,⟨Z1310,(R (R Z5327 u86 86) u90 90),Z1310,Z1310⟩,⟨(R u98 Z2167 98),(R Z5987 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u63 Z3036 63),Z6944,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z716,(R (R Z4787 u72 72) u86 86),Z7795,Z716⟩,⟨Z1515,(R Z5411 u86 86),Z1515,Z1515⟩,⟨Z2366,(R Z6431 u108 108),Z2366,Z2366⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R Z7233 u108 108),(R u65 Z67 65)⟩,⟨Z985,(R Z5073 u86 86),Z985,Z985⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨Z2656,(R Z6748 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7435,(R u15 Z320 15)⟩,⟨(R u24 Z1189 24),(R Z5205 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2049,(R Z5811 u102 102),Z2049,Z2049⟩,⟨Z2871,(R (R Z6864 u68 68) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z594 76),Z4318,Z7658,(R u76 Z594 76)⟩,⟨Z1396,(R Z5350 u86 86),Z1396,Z1396⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z6067,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨(R u128 Z3115 128),(R Z6987 u108 108),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4805 u72 72),(R Z7824 u108 108),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5462,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2396 u102 102),Z6531,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z148,Z3670,Z7262,Z148⟩,⟨Z1025,(R Z5104 u90 90),Z1025,Z1025⟩,⟨(R (R Z1919 u97 97) u102 102),Z5741,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2690,(R Z6776 u68 68),Z2690,Z2690⟩⟩,⟨⟨Z406,Z3837,Z7571,Z406⟩,⟨(R u24 Z1205 24),Z5258,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5831,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2946 113),(R Z6883 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4630,Z7687,(R u79 Z647 79)⟩,⟨(R u76 Z1437 76),(R (R Z5373 u86 86) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2264 u12 12),Z6143,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u128 Z3214 128),Z7024,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4849 u72 72),(R Z7845 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u98 Z1758 98),(R Z5531 u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2509 49),Z6627,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3704,(R Z7285 u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),(R Z5161 u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R Z6812 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,Z7604,(R u65 Z452 65)⟩,⟨Z1293,Z5294,Z1293,Z1293⟩,⟨(R Z2130 u97 97),Z5857,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2990,Z6906,Z2990,Z2990⟩⟩,⟨⟨Z694,(R Z4769 u72 72),Z7729,Z694⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5391 u86 86),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2349,Z6219,Z2349,Z2349⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7048 u108 108),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z889,(R (R Z4868 u72 72) u102 102),Z889,Z889⟩,⟨Z1787,(R Z5569 u90 90),Z1787,Z1787⟩,⟨(R u113 Z2538 113),Z6691,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,Z7181,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7219,(R u65 Z25 65)⟩,⟨(R u24 Z971 24),(R Z4891 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R u49 Z2595 49),(R Z6733 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z273,Z3756,(R Z7389 u108 108),Z273⟩,⟨(R u24 Z1136 24),(R Z5193 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2037,(R Z5798 u102 102),Z2037,Z2037⟩,⟨(R Z2800 u102 102),(R Z6838 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z524 15),Z4194,Z7627,(R u15 Z524 15)⟩,⟨Z1363,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1363,Z1363⟩,⟨(R u98 Z2171 98),(R Z6007 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3085,Z6964,Z3085,Z3085⟩⟩,⟨⟨Z720,(R (R Z4791 u72 72) u86 86),Z7805,Z720⟩,⟨Z1519,(R Z5415 u86 86),Z1519,Z1519⟩,⟨Z2370,Z6447,Z2370,Z2370⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3642,Z7239,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z989 24),(R Z5077 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1879,(R Z5721 u102 102),Z1879,Z1879⟩,⟨Z2668,(R Z6753 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z344 79),Z3795,Z7441,(R u79 Z344 79)⟩,⟨(R u24 Z1193 24),Z5219,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2053,Z5818,Z2053,Z2053⟩,⟨(R u128 Z2896 128),(R Z6868 u68 68),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4366,(R Z7668 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1403,(R Z5360 u86 86),Z1403,Z1403⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6083 u108 108),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u63 Z3128 63),Z6991,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4810 u72 72),Z7828,(R u79 Z748 79)⟩,⟨Z1606,(R Z5474 u102 102),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6583 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z164,Z3686,Z7269,Z164⟩,⟨Z1049,Z5143,Z1049,Z1049⟩,⟨Z1927,Z5750,Z1927,Z1927⟩,⟨Z2694,(R Z6784 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z415 1),Z3847,Z7577,(R u1 Z415 1)⟩,⟨Z1259,Z5266,Z1259,Z1259⟩,⟨Z2102,Z5836,Z2102,Z2102⟩,⟨Z2965,Z6890,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z658 79),Z4686,Z7703,(R u79 Z658 79)⟩,⟨(R Z1442 u90 90),(R Z5378 u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2295,Z6159,Z2295,Z2295⟩,⟨(R u128 Z3218 128),(R Z7029 u108 108),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4853 u72 72),Z7850,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5539 u90 90),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2515 49),Z6643,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R Z7166 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,Z7291,(R u65 Z238 65)⟩,⟨Z1083,Z5168,Z1083,Z1083⟩,⟨Z2004,Z5778,Z2004,Z2004⟩,⟨Z2755,(R Z6816 u68 68),Z2755,Z2755⟩⟩,⟨⟨Z478,Z3878,Z7608,Z478⟩,⟨Z1297,Z5307,Z1297,Z1297⟩,⟨(R Z2135 u97 97),Z5861,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3008,(R Z6912 u108 108),Z3008,Z3008⟩⟩,⟨⟨Z702,(R Z4773 u72 72),Z7773,Z702⟩,⟨Z1503,(R Z5397 u86 86),Z1503,Z1503⟩,⟨Z2354,Z6259,Z2354,Z2354⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7057,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4872 u72 72) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1796,(R Z5581 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,Z7186,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,Z7193,(R u1 Z6 1)⟩,⟨Z941,(R Z4878 u72 72),Z941,Z941⟩,⟨Z1808,Z5604,Z1808,Z1808⟩,⟨(R u113 Z2568 113),(R Z6720 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z251,Z3730,Z7329,Z251⟩,⟨(R u24 Z1088 24),Z5178,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2025 u111 111),Z5784,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2768,(R Z6826 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z484,Z3884,Z7614,Z484⟩,⟨Z1302,(R (R Z5313 u86 86) u90 90),Z1302,Z1302⟩,⟨Z2142,Z5869,Z2142,Z2142⟩,⟨(R Z3016 u90 90),Z6925,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z708,(R Z4780 u72 72),Z7781,Z708⟩,⟨Z1508,(R Z5403 u86 86),Z1508,Z1508⟩,⟨Z2359,(R Z6331 u108 108),Z2359,Z2359⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7080,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z7224,(R u1 Z36 1)⟩,⟨(R u24 Z977 24),(R Z4898 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1838,(R Z5673 u102 102),Z1838,Z1838⟩,⟨(R u49 Z2610 49),(R Z6740 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3762,Z7414,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z5198 u86 86),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2042,(R Z5804 u102 102),Z2042,Z2042⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6853 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4270 u86 86),(R Z7638 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,(R (R Z5338 u86 86) u90 90),Z1375,Z1375⟩,⟨(R u98 Z2182 98),(R Z6023 u68 68),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z3093 u64 64),Z6975,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4796 u72 72) u86 86),Z7812,(R u15 Z727 15)⟩,⟨Z1536,Z5440,Z1536,Z1536⟩,⟨Z2378,Z6491,Z2378,Z2378⟩,⟨Z3351,Z7119,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z113,Z3651,Z7244,Z113⟩,⟨Z1011,(R Z5082 u86 86),Z1011,Z1011⟩,⟨Z1896,Z5732,Z1896,Z1896⟩,⟨Z2673,(R Z6760 u68 68),Z2673,Z2673⟩⟩,⟨⟨Z364,Z3811,Z7471,Z364⟩,⟨(R u24 Z1198 24),(R Z5234 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2062,Z5824,Z2062,Z2062⟩,⟨Z2912,(R (R Z6876 u68 68) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z621 15),Z4561,Z7676,(R u15 Z621 15)⟩,⟨(R Z1418 u12 12),(R Z5366 u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2248,Z6099,Z2248,Z2248⟩,⟨Z3195,Z7013,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4822 u72 72) u90 90),(R Z7834 u108 108),(R u15 Z762 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5510 u90 90),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨Z2465,Z6599,Z2465,Z2465⟩,⟨Z3417,Z7150,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3692,Z7274,(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),Z5151,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1938,(R Z5757 u102 102),Z1938,Z1938⟩,⟨Z2699,(R Z6791 u68 68),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z434 65),Z3859,Z7587,(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z5272,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2109,Z5849,Z2109,Z2109⟩,⟨Z2980,Z6898,Z2980,Z2980⟩⟩,⟨⟨Z682,(R Z4760 u72 72),Z7716,Z682⟩,⟨Z1478,(R (R Z5383 u86 86) u102 102),Z1478,Z1478⟩,⟨Z2339,Z6187,Z2339,Z2339⟩,⟨Z3223,Z7036,Z3223,Z3223⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1772,(R Z5547 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2526 113),Z6663,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,Z7172,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z7198,(R u1 Z15 1)⟩,⟨Z951,(R Z4882 u72 72),Z951,Z951⟩,⟨(R Z1815 u97 97),Z5615,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2572 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z262,Z3739,Z7352,Z262⟩,⟨(R u24 Z1092 24),Z5182,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2030,(R Z5791 u102 102),Z2030,Z2030⟩,⟨Z2775,(R Z6831 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z492,(R (R Z3986 u72 72) u86 86),Z7619,Z492⟩,⟨Z1306,(R Z5323 u86 86),Z1306,Z1306⟩,⟨Z2149,(R Z5959 u68 68),Z2149,Z2149⟩,⟨(R u63 Z3024 63),Z6935,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z712,(R (R Z4784 u72 72) u86 86),(R Z7790 u108 108),Z712⟩,⟨Z1512,(R Z5408 u86 86),Z1512,Z1512⟩,⟨Z2363,Z6407,Z2363,Z2363⟩,⟨Z3318,Z7098,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7229,(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R Z4903 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1850,Z5710,Z1850,Z1850⟩,⟨Z2647,(R Z6745 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z315 15),Z3767,Z7422,(R u15 Z315 15)⟩,⟨(R u24 Z1186 24),(R Z5202 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2046,(R Z5808 u102 102),Z2046,Z2046⟩,⟨Z2859,(R Z6861 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z555 79),(R Z4303 u86 86),Z7653,(R u79 Z555 79)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5343 u86 86) u102 102),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2198,Z6043,Z2198,Z2198⟩,⟨(R u128 Z3108 128),Z6981,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4802 u72 72),Z7820,(R u15 Z734 15)⟩,⟨(R Z1550 u86 86),Z5458,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2387,(R Z6515 u108 108),Z2387,Z2387⟩,⟨Z3359,(R Z7123 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z7257,(R u65 Z129 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5087 u86 86),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1913,Z5738,Z1913,Z1913⟩,⟨Z2686,(R Z6767 u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u24 Z370 24),Z3817,Z7488,(R u24 Z370 24)⟩,⟨(R u24 Z1202 24),Z5245,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5828,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u49 Z2921 49),(R Z6880 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4598 u102 102),(R Z7681 u108 108),(R u15 Z634 15)⟩,⟨(R u76 Z1428 76),(R Z5370 u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2256,Z6119,Z2256,Z2256⟩,⟨(R Z3200 u64 64),Z7019,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4827 u72 72),Z7841,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u98 Z1752 98),(R Z5518 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2479 u64 64),Z6615,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3454,Z7155,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,Z7280,(R u65 Z221 65)⟩,⟨Z1075,(R Z5158 u102 102),Z1075,Z1075⟩,⟨(R Z1945 u34 34),Z5769,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2706 49),(R Z6809 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R Z7600 u108 108),(R u65 Z447 65)⟩,⟨Z1289,(R Z5277 u102 102),Z1289,Z1289⟩,⟨Z2116,Z5854,Z2116,Z2116⟩,⟨Z2987,Z6902,Z2987,Z2987⟩⟩,⟨⟨Z691,(R Z4766 u72 72),(R Z7725 u108 108),Z691⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5387 u86 86) u102 102),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6207,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨(R u63 Z3239 63),Z7044,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z886,(R Z4864 u72 72),Z886,Z886⟩,⟨Z1784,(R Z5563 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2531 113),(R Z6679 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,Z7177,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7215,(R u65 Z21 65)⟩,⟨Z967,(R Z4888 u72 72),Z967,Z967⟩,⟨Z1824,Z5641,Z1824,Z1824⟩,⟨(R u113 Z2576 113),(R Z6730 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z270,Z3746,(R Z7378 u108 108),Z270⟩,⟨Z1096,Z5187,Z1096,Z1096⟩,⟨Z2034,(R Z5795 u102 102),Z2034,Z2034⟩,⟨Z2779,(R Z6835 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z503,(R Z4126 u86 86),(R Z7624 u108 108),Z503⟩,⟨Z1311,(R (R Z5328 u86 86) u90 90),Z1311,Z1311⟩,⟨Z2168,(R Z5995 u68 68),Z2168,Z2168⟩,⟨(R u63 Z3037 63),Z6945,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z717,(R (R Z4788 u72 72) u86 86),(R Z7798 u108 108),Z717⟩,⟨Z1516,(R Z5412 u86 86),Z1516,Z1516⟩,⟨Z2367,Z6435,Z2367,Z2367⟩,⟨Z3323,(R Z7102 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3618,Z7235,(R u98 (R u65 Z68 65) 98)⟩,⟨Z986,(R (R Z5074 u86 86) u90 90),Z986,Z986⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨Z2664,(R Z6749 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z7436,(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),(R Z5206 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2050,(R Z5812 u102 102),Z2050,Z2050⟩,⟨(R u24 Z2872 24),(R Z6865 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 Z603 76),Z4322,(R Z7662 u108 108),(R u76 Z603 76)⟩,⟨Z1398,(R Z5352 u86 86),Z1398,Z1398⟩,⟨(R (R Z2237 u108 108) u111 111),Z6071,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6988,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4806 u72 72),(R Z7825 u108 108),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5464 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u102 102),Z6571,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3376,Z7127,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z160,Z3675,Z7263,Z160⟩,⟨Z1038,(R Z5114 u90 90),Z1038,Z1038⟩,⟨(R (R Z1920 u97 97) u102 102),Z5743,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2691,(R Z6778 u68 68),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z408 1),Z3841,(R Z7573 u108 108),(R u1 Z408 1)⟩,⟨(R u24 Z1208 24),Z5262,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6884,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4634,Z7697,(R u79 Z648 79)⟩,⟨Z1438,(R Z5375 u86 86),Z1438,Z1438⟩,⟨(R Z2265 u12 12),Z6147,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u128 Z3215 128),Z7026,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4850 u72 72) u102 102),(R Z7846 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5532 u90 90),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u49 Z2510 49),Z6631,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,Z7162,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3706,(R Z7286 u108 108),(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),(R Z5163 u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1978,Z5775,Z1978,Z1978⟩,⟨(R u113 Z2733 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z455,Z3874,Z7605,Z455⟩,⟨Z1294,Z5296,Z1294,Z1294⟩,⟨(R Z2131 u97 97),Z5858,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2991,Z6908,Z2991,Z2991⟩⟩,⟨⟨Z695,(R (R Z4770 u72 72) u90 90),Z7730,Z695⟩,⟨Z1500,(R Z5392 u86 86),Z1500,Z1500⟩,⟨Z2350,Z6223,Z2350,Z2350⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7050,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4869 u72 72) u102 102),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1788,(R Z5571 u90 90),Z1788,Z1788⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6695,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3524,(R Z7183 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3586,Z7220,(R u65 Z28 65)⟩,⟨Z973,(R Z4892 u72 72),Z973,Z973⟩,⟨Z1828,Z5656,Z1828,Z1828⟩,⟨(R u49 Z2597 49),(R Z6735 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3758,Z7392,(R (R Z294 u72 72) u86 86)⟩,⟨Z1167,(R (R Z5194 u86 86) u90 90),Z1167,Z1167⟩,⟨Z2038,(R Z5799 u102 102),Z2038,Z2038⟩,⟨(R Z2801 u86 86),(R Z6848 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z525 15),Z4210,Z7629,(R u15 Z525 15)⟩,⟨Z1364,(R (R Z5333 u86 86) u90 90),Z1364,Z1364⟩,⟨Z2172,(R (R Z6011 u68 68) u108 108),Z2172,Z2172⟩,⟨Z3086,Z6968,Z3086,Z3086⟩⟩,⟨⟨Z721,(R (R Z4792 u72 72) u86 86),(R Z7808 u108 108),Z721⟩,⟨Z1520,(R Z5416 u86 86),Z1520,Z1520⟩,⟨Z2371,Z6459,Z2371,Z2371⟩,⟨Z3327,Z7106,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7240,Z88⟩,⟨Z990,(R Z5078 u86 86),Z990,Z990⟩,⟨Z1880,(R Z5722 u102 102),Z1880,Z1880⟩,⟨Z2669,(R Z6755 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z346 79),Z3797,Z7442,(R u79 Z346 79)⟩,⟨(R u24 Z1194 24),(R Z5222 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2054,Z5819,Z2054,Z2054⟩,⟨Z2897,(R (R Z6869 u68 68) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4470,Z7669,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1405,(R Z5362 u86 86),Z1405,Z1405⟩,⟨Z2243,Z6087,Z2243,Z2243⟩,⟨(R u63 Z3140 63),Z7002,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4811 u72 72),Z7829,(R u79 Z751 79)⟩,⟨(R u24 Z1617 24),Z5491,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3403,Z7143,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3688,Z7270,(R Z165 u12 12)⟩,⟨Z1063,Z5144,Z1063,Z1063⟩,⟨Z1928,(R Z5753 u102 102),Z1928,Z1928⟩,⟨Z2695,(R Z6785 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z420 1),Z3848,Z7581,(R u1 Z420 1)⟩,⟨Z1260,Z5267,Z1260,Z1260⟩,⟨Z2104,Z5839,Z2104,Z2104⟩,⟨Z2966,Z6892,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u72 72),Z7709,(R u79 Z659 79)⟩,⟨Z1447,(R Z5379 u86 86),Z1447,Z1447⟩,⟨Z2300,Z6163,Z2300,Z2300⟩,⟨(R u128 Z3219 128),(R Z7030 u108 108),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4855 u72 72),Z7852,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5540 u90 90),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u49 Z2518 49),Z6647,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,Z7167,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3725,Z7292,(R u65 Z239 65)⟩,⟨Z1084,Z5169,Z1084,Z1084⟩,⟨Z2007,Z5779,Z2007,Z2007⟩,⟨Z2756,(R Z6817 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R Z480 u12 12),Z3880,Z7609,(R Z480 u12 12)⟩,⟨Z1298,Z5308,Z1298,Z1298⟩,⟨Z2136,Z5863,Z2136,Z2136⟩,⟨Z3012,Z6914,Z3012,Z3012⟩⟩,⟨⟨Z703,(R (R Z4775 u72 72) u102 102),Z7776,Z703⟩,⟨Z1504,(R Z5399 u86 86),Z1504,Z1504⟩,⟨Z2355,Z6267,Z2355,Z2355⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7066,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z917,(R (R Z4873 u72 72) u102 102),Z917,Z917⟩,⟨Z1797,(R Z5584 u90 90),Z1797,Z1797⟩,⟨(R u49 Z2545 49),Z6711,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3550,Z7187,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34575 ok34575)
